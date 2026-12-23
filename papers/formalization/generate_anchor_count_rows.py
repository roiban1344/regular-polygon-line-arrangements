"""Generate the symbolic, no-residue-scan anchor coefficient certificate."""
from collections import Counter, defaultdict
from fractions import Fraction as F
import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "15-elementary-polygon-intersections/certificates"


def q(x):
    x = F(x)
    return f"({x.numerator}/{x.denominator} : ℚ)" if x.denominator != 1 else f"({x.numerator} : ℚ)"


def plus(xs):
    return " + ".join(xs) if xs else "0"


def main():
    lines, points = defaultdict(list), defaultdict(Counter)
    with (SOURCE/"anchor-contributions.csv").open() as source:
        for row in csv.DictReader(source):
            r,d,w = int(row["later_chords"]),int(row["divisor"]),int(row["weight"])
            assert d % 6 == 0
            if row["dimension"] == "1":
                assert d == 6
                lines[r].append((6*F(row["lower"]),6*F(row["upper"]),w))
            else:
                points[r][d//6] += w
    target = defaultdict(dict)
    final = {}
    with (SOURCE/"anchor-coefficients.csv").open() as source:
        for row in csv.DictReader(source):
            if row["quantity"] == "X/n":
                final[int(row["divisor"])] = tuple(F(row[x]) for x in ("constant","n","n_squared","n_cubed"))
                continue
            r = int(row["quantity"][1:-2])-2
            d = int(row["divisor"])
            if r == 1 and d in (1,4):
                continue  # the plane baseline
            assert d % 6 == 0
            c,l = F(row["constant"]),6*F(row["n"])
            if r == 1 and d == 6:
                c -= 2
            target[r][d//6] = (c,l)

    out = ["import ElementaryAnchorIntervals", "", "namespace ElementaryAnchorIntervals", "",
           "/-! Generated from anchor-contributions.csv. The finite checks reduce each",
           "weighted interval to its length, endpoint denominators and opposite phases. -/", "",
           "set_option maxRecDepth 20000", "set_option maxHeartbeats 6000000", ""]
    moment_inputs = []
    for r in range(1,7):
        rows = lines[r]
        ds = Counter()
        for a,b,w in rows:
            ds[a.denominator] += w
            ds[b.denominator] += w
        lens = sum(w*(b-a) for a,b,w in rows)
        out += [f"def rows{r} : List Interval := ["]
        out += [f"  ⟨{q(a)},{q(b)},{w}⟩" + ("," if i+1 < len(rows) else "")
                for i,(a,b,w) in enumerate(rows)]
        out += ["]", ""]
        out += [f"def reduced{r} : List Reduced := ["]
        out += [f"  ⟨{w},{q(b-a)},{a.denominator},{b.denominator},{q(a%1)},{q((-b)%1)}⟩"
                + ("," if i+1 < len(rows) else "") for i,(a,b,w) in enumerate(rows)]
        out += ["]", "", f"private theorem reduce{r} : rows{r}.map reduce = reduced{r} := by decide +kernel", ""]
        endpoint = plus([f"{q(w)}*indicator k {d}" for d,w in sorted(ds.items())])
        out += [f"theorem lines{r} (k : ℕ) : intervalSum rows{r} k =",
                f"    (k : ℚ)*{q(lens)} - ({endpoint})/2 := by",
                f"  rw [intervalSum_reduced,reduce{r}]",
                f"  simp only [reducedSum,reduced{r},List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,",
                "    phase_zero,phase_half]"]
        phases = sorted({x for a,b,_ in rows for x in (a%1,(-b)%1) if x > F(1,2)})
        for phase in phases:
            out.append(f"  rw [phase_complement k {q(phase)} {q(1-phase)} (by norm_num)]")
        out += ["  <;> ring", ""]
        point = plus([f"{q(w)}*indicator k {d}" for d,w in sorted(points[r].items())])
        moment_inputs.append(f"{q((-1)**r*(r+1))}*(intervalSum rows{r} k + ({point}))")
        expr = plus([f"({q(c)}+{q(l)}*(k : ℚ))*indicator k {d}" for d,(c,l) in sorted(target[r].items())])
        out += [f"theorem anchor_moment{r} (k : ℕ) :",
                f"    intervalSum rows{r} k + ({point}) = {expr} := by",
                f"  rw [lines{r}] <;> (try simp only [indicator_one]) <;> ring", ""]
        out += [f"#print axioms anchor_moment{r}", ""]
    final_at_six = plus(["("+plus([f"{q(c*6**i)}*(k : ℚ)^{i}" for i,c in enumerate(cs) if c])+
                         f")*indicator k {1 if d==1 else 2 if d==4 else d//6}"
                         for d,cs in sorted(final.items())])
    out += ["/-- The exterior formula at n=6k, obtained from the new moments. -/",
            "theorem exterior_at_six (k : ℕ) :",
            "    ((6*(k : ℚ))^3/12-5*(6*(k : ℚ))^2/8+17*(6*(k : ℚ))/12-1)",
            "    - 2*(3*(6*(k : ℚ))^2/16-2*(6*(k : ℚ))+13/4+(7/4)*indicator k 2+2)",
            "    + ("+plus(moment_inputs)+") =", "    "+final_at_six+" := by",
            "  rw [anchor_moment1 k,anchor_moment2 k,anchor_moment3 k,anchor_moment4 k,",
            "    anchor_moment5 k,anchor_moment6 k]", "  simp only [indicator_one] <;> ring", "",
            "theorem exterior_without_six (m : ℕ) :",
            "    ((2*(m : ℚ))^3/12-5*(2*(m : ℚ))^2/8+17*(2*(m : ℚ))/12-1)",
            "    - 2*(3*(2*(m : ℚ))^2/16-2*(2*(m : ℚ))+13/4+(7/4)*indicator m 2) =",
            "    (2*(m : ℚ))^3/12-(2*(m : ℚ))^2+65*(2*(m : ℚ))/12-15/2-(7/2)*indicator m 2 := by ring", "",
            "#print axioms exterior_at_six", "#print axioms exterior_without_six", "",
            "end ElementaryAnchorIntervals", ""]
    (HERE/"ElementaryAnchorRows.lean").write_text("\n".join(out))


if __name__ == "__main__":
    main()
