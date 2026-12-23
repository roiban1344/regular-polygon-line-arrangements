"""Deductive coefficient derivation of the Poonen–Rubinstein interior formula.

Input: either independently generated interior arc pieces via --cache, or
the historical classification from PR, Theorem 4, when no cache is supplied.
Larger configurations are constructed by exact intersections of flats.
Lattice counts use closed formulas for positive compositions and rational
intervals; the coefficients are never fitted to values of intersection counts.
"""
from __future__ import annotations

import argparse
import csv
import json
import pickle
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import ceil, comb, floor, gcd, lcm
from pathlib import Path

from cla.ehrhart import (flat_from_point_dirs, intersect, nonempty_open,
                         param, point_in_flat, rref, vertices)
from cla.jlists import image_flat, pullback

ROOT = Path(__file__).resolve().parents[1]


def permutations_of_triples(a, b):
    for A in set(permutations(a)):
        for B in set(permutations(b)):
            yield tuple(v for p in zip(A, B) for v in p)
            yield tuple(v for p in zip(B, A) for v in p)


def trivial_flats():
    """Gaps (u,x,v,y,w,z) with u+v+w=1/2 and (x,y,z) a permutation."""
    result = set()
    for p in permutations(range(3)):
        c = (F(0), F(0), F(1,2))
        d1 = (F(1), F(0), F(-1))
        d2 = (F(0), F(1), F(-1))
        vectors = [tuple(v for pair in zip(w, (w[i] for i in p)) for v in pair)
                   for w in (c,d1,d2)]
        result.add(flat_from_point_dirs(vectors[0][:-1],
                                        [v[:-1] for v in vectors[1:]],5))
    assert len(result) == 6
    return result


def infinite_families():
    """The four one-parameter families of PR Table 3, with t as parameter."""
    h, a, b = F(1,2), F(1,6), F(1,3)
    forms = [
        ((a,0),(0,1),(b,-2),(b,1),(0,1),(a,-1)),
        ((a,0),(h,-3),(0,1),(a,-1),(0,2),(a,1)),
        ((a,0),(a,-2),(0,2),(a,-2),(0,1),(h,1)),
        ((b,-4),(0,1),(b,1),(a,-2),(0,3),(a,1)),
    ]
    result = set()
    for f in forms:
        for v in permutations_of_triples(f[:3], f[3:]):
            c = [F(x) for x,d in v[:-1]]
            direction = [F(d) for x,d in v[:-1]]
            assert sum(F(x) for x,d in v) == 1
            assert sum(d for x,d in v) == 0
            result.add(flat_from_point_dirs(c,[direction],5))
    return result


def point_flat(g):
    d = len(g)
    return tuple(tuple(F(i==j) for j in range(d))+(F(x),)
                 for i,x in enumerate(g))


def sporadic_flats():
    with (ROOT / "data/pr-table4.json").open() as f:
        table = [tuple(map(F,row)) for row in json.load(f)]
    assert len(table)==65
    return {point_flat(v[:-1]) for row in table
            for v in permutations_of_triples(row[:3],row[3:])}


@lru_cache(maxsize=None)
def centre(j):
    d = 2*j-1
    # The first two chords must both be diameters.
    return rref([tuple(F(i <= k < i+j) for k in range(d))+(F(1,2),)
                 for i in (0,1)], d)


def contained(E, F2):
    """F2 contains E (including point flats), using the RREF pivots."""
    d = len(E[0])-1
    pivots = [next(i for i,a in enumerate(row[:d]) if a) for row in E]
    for row in F2:
        if any(sum(row[i]*E[k][j] for k,i in enumerate(pivots)) != row[j]
               for j in range(d+1)):
            return False
    return True


def is_centre(E,j):
    return contained(E,centre(j))


def pieces3():
    P = trivial_flats() | infinite_families() | sporadic_flats()
    result = {E for E in P if not is_centre(E,3) and nonempty_open(E,5)}
    return result


@lru_cache(maxsize=None)
def projection(j,indices):
    d = 2*j-1
    return [[int(a<=c<b) for c in range(d)] for a,b in zip(indices,indices[1:])]


def pair_projection(j):
    return projection(j,(0,1,j,j+1))


def point(E):
    return tuple(row[-1] for row in E)


def evaluate_map(g,M):
    return tuple(sum(x for x,a in zip(g,row) if a) for row in M)


def point_join(g,h,j):
    """Join two fixed configurations sharing the first pair; start endpoint 0."""
    def cumulative(gaps):
        p = [F(0)]
        for x in gaps:
            p.append(p[-1]+x)
        return p
    p,q = cumulative(g),cumulative(h)
    # Existing first j-1 chords are p_i, p_{j-1+i}.
    # q_i, q_{3+i} are the first two and the new chord.
    J = p[:j-1]+[q[2]]+p[j-1:]+[q[5]]
    return tuple(b-a for a,b in zip(J,J[1:]))


def image(E,j):
    M=pair_projection(j)
    if len(E)==2*j-1:
        return point_flat(evaluate_map(point(E),M))
    return image_flat(E,2*j-1,M)


def next_pieces(prev,j,triples):
    d=2*j-1
    # Remove the j-th chord or retain the first two and the j-th.
    old_map=projection(j,tuple(range(j-1))+tuple(range(j,2*j-1)))
    new_map=projection(j,(0,1,j-1,j,j+1,2*j-1))
    by_point, by_flat = defaultdict(list),defaultdict(list)
    for E in triples:
        I=image(E,3)
        (by_point if len(I)==3 else by_flat)[point(I) if len(I)==3 else I].append(E)
    old_rows={E:pullback(E,old_map,d) for E in prev if len(E)<d-2}
    new_rows={E:pullback(E,new_map,d) for E in triples}
    out=set()
    def add(E,T):
        if len(E)==d-2 and len(T)==5:
            g=point_join(point(E),point(T),j)
            if all(x>0 for x in g) and sum(g)<1:
                R=point_flat(g)
                if not is_centre(R,j):
                    out.add(R)
            return
        rows=old_rows[E] if E in old_rows else pullback(E,old_map,d)
        R=rref(rows+new_rows[T],d)
        if R is not None and R not in out and not is_centre(R,j) and nonempty_open(R,d):
            out.add(R)
    for E in prev:
        I=image(E,j-1)
        if len(I)==3:
            h=point(I)
            for T in by_point.get(h,()):
                add(E,T)
            for J,Ts in by_flat.items():
                if point_in_flat(h,J):
                    for T in Ts:
                        add(E,T)
        else:
            for h,Ts in by_point.items():
                if point_in_flat(h,I):
                    for T in Ts:
                        add(E,T)
            for J,Ts in by_flat.items():
                if intersect(I,J,3) is not None:
                    for T in Ts:
                        add(E,T)
    return out


def closure_noncentral(positive,j):
    d=2*j-1
    S=set(positive)
    frontier=list(S)
    while frontier:
        new=[]
        for A in frontier:
            for B in list(S):
                if A==B or len(A)==d or len(B)==d:
                    continue
                C=intersect(A,B,d)
                if C is None or C in S or is_centre(C,j) or not nonempty_open(C,d):
                    continue
                S.add(C)
                new.append(C)
        frontier=new
    return S


def mobius(pieces,d):
    positive=sorted((E for E in pieces if len(E)<d),key=len)
    coeff={}
    for E in positive:
        coeff[E] = 1-sum(w for W,w in coeff.items() if len(W)<len(E)
                         and contained(E,W))
    return {E:w for E,w in coeff.items() if w}


def extended_gcd(a,b):
    if b==0:
        return abs(a), 1 if a>=0 else -1,0
    g,x,y=extended_gcd(b,a%b)
    return g,y,x-(a//b)*y


def bezout(v):
    g=0
    coeff=[]
    for a in v:
        g,s,t=extended_gcd(g,a)
        coeff=[c*s for c in coeff]+[t]
    assert g==1
    return coeff


def line_data(E,d):
    P,D,_,_=param(E,d)
    assert len(D)==1
    den=lcm(*(x.denominator for x in D[0]))
    v=[int(den*x) for x in D[0]]
    g=gcd(*v)
    v=[a//g for a in v]
    c=bezout(v)
    shift=sum(a*b for a,b in zip(c,P))
    P=[a-shift*b for a,b in zip(P,v)]
    assert sum(a*b for a,b in zip(c,P))==0
    period=lcm(*(a.denominator for a in P))
    # Positive reduced coordinates and positive last coordinate.
    inequalities=list(zip(P,v))+[(1-sum(P),-sum(v))]
    lower,upper=[],[]
    for a,b in inequalities:
        if b>0: lower.append(-a/b)
        elif b<0: upper.append(-a/b)
        else: assert a>0
    lo,hi=max(lower),min(upper)
    assert lo<hi
    return period,lo,hi


def constant_polynomial(x):
    return (F(x),F(0),F(0),F(0))


def flat_polynomials(E,j):
    """Return its period and coefficient tuple per residue, by exact formulas."""
    d=2*j-1
    dim=d-len(E)
    if dim==0:
        p=lcm(*(x.denominator for x in point(E)))
        return p,{r:constant_polynomial(r==0) for r in range(p)}
    if dim==1:
        q,lo,hi=line_data(E,d)
        p=lcm(q,lo.denominator,hi.denominator)
        return p,{r:((F(ceil(r*hi)-floor(r*lo)-1)-r*(hi-lo),hi-lo,F(0),F(0))
                     if r%q==0 else constant_polynomial(0)) for r in range(p)}
    assert j==3 and dim==2 and E in trivial_flats(), (j,dim,E)
    # Three independent positive integers summing to n/2.
    return 2,{0:(F(1),F(-3,4),F(1,8),F(0)),1:constant_polynomial(0)}


def add_qp(a,b,weight=1):
    p,A=a
    q,B=b
    L=lcm(p,q)
    return L,{r:tuple(x+weight*y for x,y in zip(A[r%p],B[r%q]))
              for r in range(L)}


def zero_qp():
    return 1,{0:constant_polynomial(0)}


def certificate_row(E, j, weight, reason):
    """One signed lattice-count contribution, with its exact affine equations."""
    d = 2*j-1
    dim = d-len(E)
    if dim == 0:
        q, lo, hi = lcm(*(x.denominator for x in point(E))), "", ""
    elif dim == 1:
        q, lo, hi = line_data(E,d)
    else:
        assert dim == 2 and j == 3 and E in trivial_flats()
        q, lo, hi = 2, "", ""
    equations = ";".join(",".join(str(x) for x in row) for row in E)
    return (j, dim, weight, reason, q, lo, hi, equations)


def write_certificate(path, rows):
    with path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(("j", "dimension", "weight", "reason", "divisor",
                         "lower", "upper", "rref"))
        writer.writerows(sorted(rows, key=lambda row: (row[0],row[1],row[-1],row[3])))


def union_polynomials(pieces,j,audit=None):
    d=2*j-1
    L=closure_noncentral([E for E in pieces if len(E)<d],j)
    coeff=mobius(L,d)
    points={point(E) for E in L | pieces if len(E)==d}
    total=zero_qp()
    contributions=Counter()
    for E,w in coeff.items():
        contributions[(d-len(E),w)]+=1
        total=add_qp(total,flat_polynomials(E,j),w)
        if audit is not None:
            audit.append(certificate_row(E,j,w,"union"))
        C=intersect(E,centre(j),d)
        if C is not None and nonempty_open(C,d):
            total=add_qp(total,flat_polynomials(C,j),-w)
            if audit is not None:
                audit.append(certificate_row(C,j,-w,"centre"))
    den_terms=Counter()
    for pt in points:
        cp=1-sum(w for E,w in coeff.items() if point_in_flat(pt,E))
        if cp:
            den_terms[lcm(*(x.denominator for x in pt))]+=cp
            if audit is not None:
                audit.append(certificate_row(point_flat(pt),j,cp,"point"))
    for p,w in den_terms.items():
        if w:
            total=add_qp(total,(p,{r:constant_polynomial(r==0)
                                    for r in range(p)}),w)
    print(f"L{j}: Mobius flats {dict(sorted(contributions.items()))}; "
          f"point corrections {dict(sorted(den_terms.items()))}; period {total[0]}",flush=True)
    return total


def delta_coefficients(Q):
    """Convert periodic polynomial coefficients to divisor indicators.

    This is divisor-poset Möbius inversion of already-derived coefficients,
    not polynomial fitting from values of the counting function.
    """
    p,polys=Q
    assert all(polys[r]==polys[gcd(r,p)%p] for r in range(p))
    divisors=[d for d in range(1,p+1) if p%d==0]
    result={}
    for d in divisors:
        result[d]=tuple(x-sum(result[e][i] for e in result if d%e==0)
                        for i,x in enumerate(polys[d%p]))
    return {d:c for d,c in result.items() if any(c)}


def scale_qp(Q,w):
    return Q[0],{r:tuple(w*x for x in c) for r,c in Q[1].items()}


def assemble(L):
    # b_j / n = L_j/(2j) for j>=3.
    B={j:scale_qp(Q,F(1,2*j)) for j,Q in L.items()}
    # b_2/n = C(n,4)/n - delta_2 C(n/2,2)/n.
    B[2]=(2,{0:(F(0),F(1,3),F(-1,4),F(1,24)),
               1:(F(-1,4),F(11,24),F(-1,4),F(1,24))})
    # constant even: -1/4 +1/4=0; n coefficient 11/24-1/8=1/3.
    A={}
    for k in range(2,max(B)+1):
        Q=zero_qp()
        for j in B:
            if j>=k:
                Q=add_qp(Q,B[j],(-1)**(j-k)*comb(j,k))
        A[k]=Q
    I=zero_qp()
    E=zero_qp()
    for k,Q in A.items():
        I=add_qp(I,Q)
        E=add_qp(E,Q,k-1)
    return B,A,I,E


def formula_text(c):
    return " + ".join(f"({v})"+(" n" if i==1 else f" n^{i}" if i else "")
                      for i,v in enumerate(c) if v) or "0"


def report(name,Q):
    result=delta_coefficients(Q)
    print(name," = ", " + ".join(f"[{formula_text(c)}] delta_{d}"
                                for d,c in result.items()),flush=True)
    return result


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cache",type=Path)
    ap.add_argument("--output",type=Path)
    ap.add_argument("--certificate-output",type=Path)
    args=ap.parse_args()
    if args.cache and args.cache.exists():
        with args.cache.open("rb") as f: pieces=pickle.load(f)
    else:
        pieces={3:pieces3()}
        print(3,Counter(5-len(E) for E in pieces[3]),flush=True)
        for j in range(4,9):
            pieces[j]=next_pieces(pieces[j-1],j,pieces[3])
            print(j,Counter(2*j-1-len(E) for E in pieces[j]),flush=True)
            if not pieces[j]: break
        if args.cache:
            with args.cache.open("wb") as f:pickle.dump(pieces,f)
    assert not pieces[8], "unexpected 8-line noncentral configuration"
    audit = [] if args.certificate_output else None
    L={j:union_polynomials(E,j,audit) for j,E in pieces.items() if E}
    if args.certificate_output:
        write_certificate(args.certificate_output,audit)
    B,A,I,R=assemble(L)
    results={}
    for j,Q in sorted(B.items()):
        results[f"b{j}/n"]=report(f"b{j}/n",Q)
    for j,Q in sorted(A.items()):
        results[f"a{j}/n"]=report(f"a{j}/n",Q)
    results["(I-delta_2)/n"]=report("(I-delta_2)/n",I)
    results["sum(k-1)a_k/n"]=report("sum(k-1)a_k/n",R)

    # The coefficients are generated above. Add the centre and the Euler
    # term, then compare coefficient dictionaries with PR Theorems 1 and 2.
    def polynomial(entries):
        return tuple(F(v) for v in entries) + (F(0),)*(5-len(entries))

    def scale_by_n(rows):
        return {d:(F(0),*coeff) for d,coeff in rows.items()}

    def add_term(rows,d,coeff):
        rows[d]=tuple(x+y for x,y in zip(rows.get(d,polynomial([])),polynomial(coeff)))

    interior=scale_by_n(results["(I-delta_2)/n"])
    add_term(interior,2,[1])
    regions=scale_by_n(results["sum(k-1)a_k/n"])
    add_term(regions,1,[1,F(-3,2),F(1,2)])
    add_term(regions,2,[-1,F(1,2)])
    expected_I={1:polynomial([0,F(-1,4),F(11,24),F(-1,4),F(1,24)]),
                2:polynomial([1,F(-35,12),F(15,8),F(-5,24)]),
                6:polynomial([0,F(131,3),F(-15,2)])}
    expected_R={1:polynomial([1,F(-7,4),F(23,24),F(-1,4),F(1,24)]),
                2:polynomial([-1,F(-5,6),F(7,8),F(-5,48)]),
                6:polynomial([0,F(155,6),F(-53,12)])}
    for d,c in [(4,F(-3,2)),(12,42),(18,60),(24,35),(30,-38),
                (42,-82),(60,-330),(84,-144),(90,-96),(120,-144),(210,-96)]:
        expected_I[d]=polynomial([0,c])
    for d,c in [(4,F(-3,4)),(12,F(49,2)),(18,32),(24,19),(30,-36),
                (42,-50),(60,-190),(84,-78),(90,-48),(120,-78),(210,-48)]:
        expected_R[d]=polynomial([0,c])
    assert interior==expected_I,(interior,expected_I)
    assert regions==expected_R,(regions,expected_R)
    results["I"]=interior
    results["R"]=regions
    print("Identical to PR I(n) and R(n), coefficient by coefficient",flush=True)
    if args.output:
        with args.output.open("w",encoding="utf-8",newline="") as f:
            writer=csv.writer(f,lineterminator="\n")
            writer.writerow(("quantity","divisor","constant","n","n_squared","n_cubed","n_fourth"))
            for name,rows in results.items():
                for d,c in rows.items():writer.writerow((name,d,*c,*([0]*(5-len(c)))))


if __name__=="__main__":
    main()
