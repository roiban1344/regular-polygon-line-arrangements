"""Check the claims of the papers that can be checked quickly, with the Python standard library only.

    python3 verify/run_all.py            # under a minute
    python3 verify/run_all.py --long     # also n = 420 and 840 (about 10 minutes)

Exits with status 0 if every check passes. Each line of output names the claim of CLAIMS.md it checks.
"""
from __future__ import annotations

import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import arrangement  # noqa: E402
import formulas  # noqa: E402

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
failures = 0


def check(claim: str, ok: bool, msg: str) -> None:
    global failures
    print(f"[{'ok' if ok else 'FAIL'}] {claim}: {msg}", flush=True)
    failures += not ok


def bfile(name: str) -> dict[int, int]:
    out = {}
    with open(os.path.join(ROOT, "data", "oeis", name)) as f:
        for line in f:
            if line.strip() and not line.startswith("#"):
                a, b = line.split()
                out[int(a)] = int(b)
    return out


def main() -> None:
    # every even n <= 120, and the moduli 168, 180, 210 of the formulas above 120
    ns = list(range(4, 121, 2)) + [168, 180, 210] + ([420, 840] if "--long" in sys.argv else [])

    # I.6 against OEIS
    for name, fn in (("b146212.txt", formulas.V), ("b344899.txt", formulas.E), ("b344857.txt", formulas.Fr)):
        b = bfile(name)
        known = [n for n in b if n >= 4 and n % 2 == 0]
        bad = [n for n in known if fn(n) != b[n]]
        check("I.6", not bad, f"{fn.__name__}(n) = A{name[1:-4]}(n) for even n in [{min(known)}, {max(known)}]"
              + (f"; mismatches {bad}" if bad else ""))

    # I.6, I.7: enumeration with exact concurrency tests, independent of the classification
    t = time.time()
    bad = []
    for n in ns:
        tn = time.time()
        T = arrangement.totals(arrangement.census(n), n)
        if n > 120:
            print(f"      n = {n}: V = {T['V']} ({time.time() - tn:.0f} s)", flush=True)
        want = {"V": formulas.V(n), "X": formulas.X(n), "E": formulas.E(n), "F": formulas.Fr(n)}
        for key, val in want.items():
            if T[key] != val:
                bad.append((n, key, T[key], val))
        for k in range(2, max(7, max(T["x"], default=2)) + 1):
            if T["x"].get(k, 0) != formulas.x(n, k):
                bad.append((n, f"x{k}", T["x"].get(k, 0), formulas.x(n, k)))
        if max(T["x"], default=2) > 7:
            bad.append((n, "more than 7 lines outside"))
    check("I.6", not bad, f"V, X, x_k, E, F agree with the enumeration (exact concurrency tests) for even n <= 120 and n in {ns[59:]} "
          f"({time.time() - t:.0f} s)" + (f"; mismatches {bad[:5]}" if bad else ""))

    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
