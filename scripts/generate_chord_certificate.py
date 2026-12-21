"""Generate small Lean certificates for Paper XI, using the existing verifier's constants.

The output lists are proof witnesses. Lean independently verifies every modular
value and their distinctness. The Python values themselves are not trusted.
"""
from math import gcd
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parents[1] / "lean/RootCyclotomic"
source = HERE.parents[1] / "verify/squared_chord_ratio_proof.py"
reference = runpy.run_path(str(source))
N, P, ROOT = (reference[name] for name in ("N", "P", "ROOT"))
values = [(2 - pow(ROOT, k, P) - pow(ROOT, -k, P)) % P for k in range(N)]
units = [u for u in range(N // 2) if gcd(u, N) == 1]


def row(u):
    """Compute the list checked by a separate kernel proof."""
    ks = [k for k in range(1, N // 2 + 1) if u * k % N not in (k, -k % N)]
    scales = [1] + [values[u * k % N] * pow(values[k], -1, P) % P for k in ks]
    lines = []
    for i in range(0, len(scales), 10):
        chunk = ", ".join(map(str, scales[i:i + 10]))
        lines.append("    " + chunk + ("," if i + 10 < len(scales) else ""))
    return f"""theorem check_{u} : ((1 : ZMod prime) :: (movingIndices {u}).map (scaling {u})).Nodup := by
  apply List.Nodup.of_map (fun z : ZMod prime => z.val)
  have h : List.map (fun z : ZMod prime => z.val) ((1 : ZMod prime) :: (movingIndices {u}).map (scaling {u})) = [
""" + "\n".join(lines) + """
  ] := by decide +kernel
  rw [h]
  decide +kernel
"""


def main():
    header = """import RootCyclotomic.ChordRatioCore

/-! Generated proof witnesses. Each equality and distinctness claim is checked by Lean. -/

namespace PaperXI.ChordRatio
set_option maxRecDepth 10000
set_option maxHeartbeats 0
"""
    for i in range(0, len(units), 6):
        filename = HERE / f"ChordRatioRows{i // 6}.lean"
        filename.write_text(header + "\n" + "\n".join(row(u) for u in units[i:i+6])
                            + "\nend PaperXI.ChordRatio\n")


if __name__ == "__main__":
    main()
