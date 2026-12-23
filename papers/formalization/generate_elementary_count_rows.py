"""Generate the compressed, exact interval-count certificate for Paper XV.

Each group has the same dimension, divisor and rational strict interval.
The list of original signed weights is represented by repetition counts;
the Lean checker sums it and checks the resulting compressed row.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path
from math import lcm
import csv

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "15-elementary-polygon-intersections/certificates"


def inputs(side):
    groups = defaultdict(lambda: defaultdict(Counter))
    with (DATA / f"{side}-contributions.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            key = (int(row["dimension"]), int(row["divisor"]),
                   F(row["lower"] or 0), F(row["upper"] or 0))
            groups[int(row["j"])][key][int(row["weight"])] += 1

    coefficients = defaultdict(dict)
    with (DATA / f"{side}-coefficients.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            name = row["quantity"]
            if name not in {f"b{j}/n" for j in range(3, 8)}:
                continue
            assert F(row["n_cubed"]) == 0
            j, d = int(name[1]), int(row["divisor"])
            coefficients[j][d] = tuple(F(row[k]) for k in ("constant", "n", "n_squared"))
    if side == "exterior":
        # The nine finite exterior planes are counted by the geometric
        # baseline, which is absent from the extras contribution CSV.
        for d, baseline in [(1, (F(13, 4), -2, F(3, 16))),
                            (4, (F(7, 4), 0, 0)), (6, (2, 0, 0))]:
            coefficients[3][d] = tuple(a-b for a, b in zip(
                coefficients[3].get(d, (0, 0, 0)), baseline))
    return groups, coefficients


def exact_int(x):
    x = F(x)
    assert x.denominator == 1
    return x.numerator


def lean_pattern(dim, divisor, a, b, weight):
    return f"⟨{dim}, {divisor}, {a}, {b}, {weight}⟩"


def generate():
    lines = [
        "-- Generated from the two Paper XV contribution and coefficient CSVs.",
        "import ElementaryCountCore", "",
        "namespace ElementaryCountCore", "",
        "set_option maxRecDepth 50000",
        "set_option maxHeartbeats 0", "",
    ]
    names = []
    total_patterns = total_weights = 0
    for side in ("interior", "exterior"):
        groups, coefficients = inputs(side)
        even = side == "exterior"
        for j in range(3, 8):
            name = f"{side}{j}"
            names.append(name)
            raw = groups[j]
            target = coefficients[j]
            P = lcm(2, *target, *(lcm(d, a.denominator, b.denominator)
                                   for _, d, a, b in raw))
            scale = 48 if even else 48*j
            group_rows, compressed, expected = [], [], []
            for (dim, d, a, b), weights in sorted(raw.items()):
                a, b = exact_int(a*P), exact_int(b*P)
                pattern = lean_pattern(dim, d, a, b, 0)
                repeated = " ++ ".join(f"List.replicate {count} ({weight})"
                                       for weight, count in sorted(weights.items()))
                group_rows.append(f"⟨{pattern}, {repeated}⟩")
                weight = sum(w*c for w, c in weights.items())
                compressed.append(lean_pattern(dim, d, a, b, weight))
                total_weights += sum(weights.values())
            total_patterns += len(compressed)
            for d, values in sorted(target.items()):
                values = tuple(exact_int(x*scale) for x in values)
                if any(values):
                    expected.append(f"⟨{d}, {values[0]}, {values[1]}, {values[2]}⟩")
            def definition(suffix, tp, rows):
                lines.extend([f"def {name}{suffix} : List {tp} :=",
                              "  [" + ",\n   ".join(rows) + "]", ""])
            definition("Groups", "WeightGroup", group_rows)
            definition("Rows", "Pattern", compressed)
            definition("Target", "Coefficient", expected)
            lines.extend([
                f"theorem {name}_compression :",
                f"    {name}Groups.map WeightGroup.compressed = {name}Rows := by decide +kernel",
                "",
            ])
            block = 60
            assert P % block == 0
            block_names = []
            for k in range(P // block):
                bname = f"{name}_block{k}"
                block_names.append(bname)
                lines.extend([
                    f"private theorem {bname} :",
                    f"    checkBlock {P} {block} {str(even).lower()} {name}Rows {name}Target {k} = true := by",
                    "  decide +kernel", "",
                ])
            lines.extend([
                f"theorem {name}_checked :",
                f"    checkCertificate {P} {str(even).lower()} {name}Rows {name}Target = true := by",
                f"  apply certificate_from_blocks (B := {block}) (by decide) (by decide) _ _ _",
                "  · decide +kernel",
                "  · decide +kernel",
                "  · intro k hk",
                f"    change k < {P//block} at hk",
                "    interval_cases k",
                *[f"    · exact {bname}" for bname in block_names], "",
                f"theorem {name}_count (n : ℤ)" + (" (heven : n%2=0)" if even else "") + " :",
                f"    patternSum {P} ({name}Groups.flatMap WeightGroup.expanded) n =",
                f"      targetSum {name}Target n := by",
                f"  rw [compression_sound,{name}_compression]",
                f"  exact certificate_sound (by decide : 0 < {P}) (by decide) _ _ _ {name}_checked n " +
                ("(fun _ => heven)" if even else "(by simp)"), "",
            ])
    lines.extend(f"#print axioms {name}_count" for name in names)
    lines.extend(["", "end ElementaryCountCore", ""])
    output = HERE / "ElementaryCountRows.lean"
    output.write_text("\n".join(lines), encoding="utf-8")
    print(f"{total_weights} signed weights compressed to {total_patterns} patterns in {output.name}")


if __name__ == "__main__":
    generate()
