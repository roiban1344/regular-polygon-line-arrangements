"""Check the signed interval/point contributions against the coefficient tables.

Uses only the Python standard library and the exported CSV files. No catalogue
generation, polynomial fitting, geometry package or pickle input is required.
This checks the arithmetic aggregation, with the geometric completeness proof
and the generation of the signed contributions described in the paper.
"""
import argparse
import csv
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations
from math import ceil, floor, gcd, lcm
from pathlib import Path

ZERO = (F(0),)*4


def read(path):
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def add(a, b, w=1):
    return tuple(x+w*y for x,y in zip(a,b))


def read_coefficients(path):
    rows = defaultdict(dict)
    for row in read(path):
        rows[row["quantity"]][int(row["divisor"])] = tuple(
            F(row[key]) for key in ("constant","n","n_squared","n_cubed"))
    return rows



def affine_coordinates(row, dimension):
    """Recover a base point and rational free directions from an RREF row."""
    size = 2*int(row["j"])-1
    matrix = [[F(x) for x in eq.split(",")] for eq in row["rref"].split(";")]
    assert len(matrix) == size-dimension
    assert all(len(eq) == size+1 for eq in matrix)
    pivots = [next(i for i,a in enumerate(eq[:-1]) if a) for eq in matrix]
    assert pivots == sorted(set(pivots))
    assert all(eq[p] == (i == k) for i,eq in enumerate(matrix)
               for k,p in enumerate(pivots))
    free = [i for i in range(size) if i not in pivots]
    base = [F(0)]*size
    for p,eq in zip(pivots,matrix):
        base[p] = eq[-1]
    directions = []
    for i in free:
        v = [F(0)]*size
        v[i] = F(1)
        for p,eq in zip(pivots,matrix):
            v[p] = -eq[i]
        directions.append(v)
    return base,directions


def complete(base, directions):
    return [*base,1-sum(base)], [[*v,-sum(v)] for v in directions]


def bezout_coefficients(v):
    # Euclid with nonnegative remainders; signs are restored at the end.
    g, coeffs = 0, []
    for x in v:
        a,b,s,t,u,w = g,abs(x),1,0,0,1
        while b:
            q,r = divmod(a,b)
            a,b,s,t,u,w = b,r,u,w,s-q*u,t-q*w
        g = a
        coeffs = [s*c for c in coeffs]+[t if x>=0 else -t]
    assert g == 1 and sum(a*b for a,b in zip(coeffs,v)) == 1
    return coeffs


def line_parameters(base, direction):
    scale = lcm(*(x.denominator for x in direction))
    v = [int(scale*x) for x in direction]
    g = gcd(*v)
    v = [x//g for x in v]
    u = bezout_coefficients(v)
    shift = sum(a*b for a,b in zip(u,base))
    base = [a-shift*b for a,b in zip(base,v)]
    divisor = lcm(*(x.denominator for x in base))
    base, (v,) = complete(base,[v])
    assert all(b or a>0 for a,b in zip(base,v))
    lo = max(-F(a)/b for a,b in zip(base,v) if b>0)
    hi = min(-F(a)/b for a,b in zip(base,v) if b<0)
    assert lo < hi
    return divisor,lo,hi


def validate_contribution(row, side):
    dim, d = int(row["dimension"]),int(row["divisor"])
    lo,hi = (F(row[k]) if row[k] else F(0) for k in ("lower","upper"))
    base,dirs = affine_coordinates(row,dim)
    if dim == 0:
        assert all(a>0 for a in base) and sum(base)<1
        assert d == lcm(*(a.denominator for a in base))
    elif dim == 1:
        divisor,lower,upper = line_parameters(base,dirs[0])
        # Another Bezout vector can change the origin by a rational shift
        # which becomes integral precisely at the allowed dilations.
        assert divisor == d
        assert lower-lo == upper-hi and (d*(lower-lo)).denominator == 1
        lo,hi = lower,upper
    else:
        assert dim == 2 and side == "interior" and int(row["j"]) == 3 and d == 2
        base,dirs = complete(base,dirs)
        assert sum(base[::2]) == F(1,2) and all(sum(v[::2])==0 for v in dirs)
        assert any(all(tuple(v[2*i] for i in order) == tuple(v[1::2])
                       for v in [base,*dirs]) for order in permutations(range(3)))
    return dim,d,lo,hi



def check_catalogues(directory):
    counts = Counter()
    seen = set()
    for row in read(directory / "arc-catalogue.csv"):
        j,dim = int(row["j"]),int(row["dimension"])
        key = row["side"],j,row["rref"]
        assert key not in seen
        seen.add(key)
        affine_coordinates(row,dim)
        counts[row["side"],j,dim] += 1
    summary = {(row["side"],int(row["j"]),int(row["dimension"])):int(row["count"])
               for row in read(directory / "catalogue-counts.csv")}
    assert all(counts[key] == value for key,value in summary.items())
    assert all(key in summary for key in counts)
    assert not any(j==8 for side,j,dim in counts)
    # The pre-trimming catalogue is the input to the first extension step.
    raw = Counter()
    for row in read(directory / "raw-triples.csv"):
        affine_coordinates({**row,"j":"3"},int(row["dimension"]))
        raw[row["side"],int(row["dimension"])] += 1
    assert raw == {("interior",0):4716,("interior",1):306,("interior",2):6,
                   ("exterior",0):2313,("exterior",1):285,("exterior",2):15,
                   ("exterior",3):1}
    print(f"arc catalogues: {sum(counts.values())} retained and {sum(raw.values())} initial pieces")


def value_at_residue(rows, residue, columns=4):
    result = (F(0),)*columns
    for d, polynomial in rows.items():
        if residue%d == 0:
            result = add(result,polynomial)
    return result


def check_final(directory):
    interior = read_coefficients(directory / "interior-coefficients.csv")
    outside = read_coefficients(directory / "exterior-coefficients.csv")
    # Theorem 1 uses the odd-order polynomial and the divisor-2 correction.
    # The exported exterior coefficient table is normalized for even orders.
    outside_formula = dict(outside["X/n"])
    outside_formula[1] = (F(-21,24),F(34,24),F(-15,24),F(2,24))
    outside_formula[2] = (F(-53,8),F(4),F(-3,8),F(0))
    inside_formula = {}
    for row in read(directory / "interior-coefficients.csv"):
        if row["quantity"] == "I":
            inside_formula[int(row["divisor"])] = tuple(
                F(row[k]) for k in ("constant","n","n_squared","n_cubed","n_fourth"))
    for r in range(2520):
        # b2/n from choosing four vertices and removing the centre.
        total = (F(-1,4),F(11,24),F(-1,4),F(1,24))
        if r%2 == 0:
            total = add(total,(F(1,4),F(-1,8),F(0),F(0)))
        for j in range(3,8):
            total = add(total,value_at_residue(interior.get(f"b{j}/n",{}),r),(-1)**j*(j-1))
        assert (F(r%2==0),*total) == value_at_residue(inside_formula,r,5)
        if r%2 == 0:
            # b2+/n from choosing four vertices and removing parallel pairs.
            total = (F(-1),F(17,12),F(-5,8),F(1,12))
            for j in range(3,8):
                total = add(total,value_at_residue(outside.get(f"b{j}/n",{}),r),(-1)**j*(j-1))
            assert total == value_at_residue(outside["X/n"],r)
        else:
            # 2*C(n,4)/n - C((n-1)/2,2), since all nonvertex points are double.
            total = add((F(-1,2),F(11,12),F(-1,2),F(1,12)),
                        (F(3,8),F(-1,2),F(1,8),F(0)),-1)
        assert total == value_at_residue(outside_formula,r)
    print("I and X: alternating-subset coefficient identities on all residues of period 2520")


def check(directory, side):
    terms = defaultdict(Counter)
    for row in read(directory / f"{side}-contributions.csv"):
        j = int(row["j"])
        dim,d,lo,hi = validate_contribution(row,side)
        terms[j][dim,d,lo,hi] += int(row["weight"])

    expected = read_coefficients(directory / f"{side}-coefficients.csv")
    for j in range(3,8):
        coefs = expected.get(f"b{j}/n", {})
        period = lcm(2, *coefs, *(lcm(d,lo.denominator,hi.denominator)
                                for dim,d,lo,hi in terms[j]))
        for r in range(0, period,
                       1 if side == "interior" else 2):
            result = ZERO
            for (dim,d,lo,hi), w in terms[j].items():
                if r%d or not w:
                    continue
                if dim == 0:
                    p = (F(1),F(0),F(0),F(0))
                elif dim == 1:
                    p = (ceil(r*hi)-floor(r*lo)-1-r*(hi-lo),hi-lo,F(0),F(0))
                else:
                    p = (F(1),F(-3,4),F(1,8),F(0))
                result = add(result,p,w)
            result = add(ZERO,result,F(1,2*j if side == "interior" else 2))
            if side == "exterior" and j == 3:
                result = add(result,(F(13,4)+F(7,4)*(r%4==0)+2*(r%6==0),
                                     F(-2),F(3,16),F(0)))
            target = ZERO
            for d,p in coefs.items():
                if r%d == 0:
                    target = add(target,p)
            assert result == target, (side,j,r,result,target)
        print(f"{side} j={j}: coefficient identity on period {period}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?", default=Path(__file__).parent)
    args = parser.parse_args()
    check_catalogues(args.directory)
    for side in ("interior","exterior"):
        check(args.directory,side)
    check_final(args.directory)


if __name__ == "__main__":
    main()
