"""Generate the exact divisor-coefficient identities composing the moments."""
from collections import defaultdict
from fractions import Fraction as F
from math import lcm
import csv
from generate_elementary_count_rows import DATA, HERE, inputs, exact_int


def coefficient_rows(side, quantity):
    out = {}
    with (DATA / f"{side}-coefficients.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            if row["quantity"] == quantity:
                out[int(row["divisor"])] = tuple(F(row[k]) for k in
                    ("constant", "n", "n_squared", "n_cubed"))
    return out


def subtract(rows, extra):
    result = dict(rows)
    for d, c in extra.items():
        result[d] = tuple(a-b for a, b in zip(result.get(d,(0,)*4),c))
    return result


def lean_coef(d, c):
    return f"⟨{d}, {c[0]}, {c[1]}, {c[2]}⟩"


def generate():
    lines = ["-- Generated from the Paper XV moment and final coefficient CSVs.",
             "import ElementaryCountRows", "import ElementaryCountFinalCore",
             "", "namespace ElementaryCountCore", "",
             "set_option maxRecDepth 10000", ""]
    for side in ("interior", "exterior"):
        _, cs = inputs(side)
        even = side == "exterior"
        common = 48 if even else 48*lcm(*range(3,8))
        group = defaultdict(list)
        join_names, terms = [], []
        for j in range(3,8):
            name = f"{side}{j}"
            w = common//(48 if even else 48*j) * ((-1)**j*(j-1))
            scale = 48 if even else 48*j
            groups, _ = inputs(side)
            P = lcm(2,*cs[j],*(lcm(d,a.denominator,b.denominator)
                               for _,d,a,b in groups[j]))
            join_names.append(f"({name}Target.map (fun c => c.scale ({w})))")
            terms.append(f"({w})*patternSum {P} ({name}Groups.flatMap WeightGroup.expanded) n")
            for d, c in sorted(cs[j].items()):
                if any(c):
                    group[d].append(tuple(exact_int(x*scale*w) for x in c))
        if side == "interior":
            corr = subtract(coefficient_rows(side,"(I-delta_2)/n"),coefficient_rows(side,"b2/n"))
        else:
            # b2+/n - 2 G+/n, on even n.
            baseline = {1:(F(-15,2),F(65,12),-1,F(1,12)),
                        4:(F(-7,2),0,0,0),6:(-4,0,0,0)}
            corr = subtract(coefficient_rows(side,"X/n"),baseline)
        target = {}
        for d,c in sorted(corr.items()):
            assert c[3] == 0
            scaled=tuple(exact_int(x*common) for x in c[:3])
            if any(scaled):
                target[d]=scaled
        # The final CSV omits zero rows; the grouping proof retains them.
        for d in group:
            target.setdefault(d,(0,0,0))
        assert set(group)==set(target)
        for d, rows in group.items():
            assert tuple(map(sum,zip(*rows))) == target[d], (side,d,rows,target[d])
        lines.extend([
            f"def {side}Joined : List Coefficient :=", "  "+" ++\n  ".join(join_names),"",
            f"def {side}FinalGroups : List CoefficientGroup :=",
            "  ["+",\n   ".join(f"⟨{d}, ["+", ".join(lean_coef(d,c) for c in rows)+"]⟩"
                                 for d,rows in sorted(group.items()))+"]","",
            f"def {side}FinalCoefficients : List Coefficient :=",
            "  ["+",\n   ".join(lean_coef(d,c) for d,c in sorted(target.items()))+"]","",
            f"private theorem {side}_joined_perm :",
            f"    {side}Joined.Perm ({side}FinalGroups.flatMap CoefficientGroup.rows) := by",
            "  apply List.isPerm_iff.mp", "  decide +kernel", "",
            f"private theorem {side}_groups_merge :",
            f"    {side}FinalGroups.map CoefficientGroup.merged = {side}FinalCoefficients := by decide +kernel","",
            f"def {side}MomentCorrection (n : ℤ) : ℤ :=", "  "+" +\n  ".join(terms),"",
            f"theorem {side}_correction (n : ℤ)"+(" (heven : n%2=0)" if even else "")+" :",
            f"    {side}MomentCorrection n = targetSum {side}FinalCoefficients n := by",
            f"  have h := targetSum_perm {side}_joined_perm n",
            f"  have hgroups : {side}FinalGroups.all (fun g =>",
            "      g.rows.all (fun c => decide (c.divisor=g.divisor))) = true := by decide +kernel",
            "  rw [target_group_sound _ _ (fun g hg c hc =>",
            "    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hgroups g hg) c hc)),",
            f"    {side}_groups_merge] at h",
            f"  simp only [{side}Joined,targetSum_append,targetSum_scale] at h",
            "  rw ["+", ".join(f"← {side}{j}_count n"+(" heven" if even else "") for j in range(3,8))+"] at h",
            f"  unfold {side}MomentCorrection",
            "  linarith [h]", "",
        ])
    lines.extend(["#print axioms interior_correction","#print axioms exterior_correction","","end ElementaryCountCore",""])
    output=HERE/"ElementaryCountFinal.lean"
    output.write_text("\n".join(lines),encoding="utf-8")


if __name__=="__main__":
    generate()
