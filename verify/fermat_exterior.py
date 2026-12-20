"""Complete totally exterior classification via Fermat surface characters.

A valid normalized chord pair (0,x),(y,z) corresponds to the character
(y,x-y,z-x,-z) in (Q/Z)^4. Aoki-Shioda classify the nondecomposable
characters with fractional-part sum 2 in every conjugation (Terasoma 2018,
Theorem 1.2): three families and finitely many primitive characters of
denominator at most 180. This makes the exceptional catalogue exhaustive.

All larger configurations are reconstructed directly. Concurrency of two
parameterized chord pairs is a Laurent polynomial. Its norm to Q is an
ordinary polynomial after clearing monomials; the possible roots of unity
are exactly among its cyclotomic factors. No search bound is assumed.
"""
from __future__ import annotations

import argparse
import csv
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, gcd, lcm
from pathlib import Path

from flint import fmpz_poly, fmpq_poly
from arrangement import concurrent
import triangle_orbits as tri

ROOT = Path(__file__).resolve().parents[1]


@lru_cache(maxsize=None)
def cyclo(n):
    return fmpz_poly.cyclotomic(n)


ALL = tuple(sorted(tri.ALL_FAMILIES))


def angle(slope,offset):
    return F(slope), F(offset)%1


def add(*angles):
    return angle(sum(v[0] for v in angles), sum(v[1] for v in angles))


def line(a,b):
    return tuple(sorted((a,b)))


def exact_point_counts(n):
    """Count actual totally exterior points for one finite polygon."""
    modulus = fmpq_poly(cyclo(n))
    roots = [fmpq_poly([0]*i+[1]) % modulus for i in range(n)]
    counts = Counter()
    for d in range(3,n+1):
        if n % d:
            continue
        step = n//d
        for x,y,z in tri.exterior_seeds(d, reduce_x=False):
            x,y,z = x*step,y*step,z*step
            p,q = roots[x],roots[(y+z)%n]
            g,inv,_ = (p-q).xgcd(modulus)
            assert g == 1
            P = ((p*(roots[y]+roots[z])-q*(roots[0]+roots[x]))*inv) % modulus
            key = min(tuple(((P*w)%modulus).coeffs()) for w in roots)
            counts[key] += 1
    multiplicity = {4*comb(k,2):k for k in range(2,8)}
    result = Counter(multiplicity[v] for v in counts.values())
    return {k: n*v for k,v in sorted(result.items())}


def valid(p):
    x,y,z=p
    return len({0,x,y,z})==4 and (x-y-z)%1 != 0


def denominator(values):
    return lcm(*(F(v).denominator for v in values))


def character(x,y,z):
    return (y%1,(x-y)%1,(z-x)%1,(-z)%1)


def chord_triple(a):
    w,x,y,z=a
    return ((w+x)%1,w%1,(-z)%1)


def canonical_character(a):
    d=denominator(a)
    idx=tuple(int(d*t) for t in a)
    return d,min(tuple(sorted(u*i%d for i in idx)) for u in tri.units(d))


def normalized_characters(path):
    result={}
    with path.open(encoding="utf-8") as stream:
        for row in csv.DictReader(stream):
            d,a,b,c=(int(row[k]) for k in ("denominator","a1","a2","a3"))
            p=tuple(t%1 for t in tri.chord_coordinates((F(a,d),F(b,d),F(c,d)),1))
            assert valid(p)
            key=canonical_character(character(*p))
            assert key not in result
            result[key]=(d,a,b,c,int(row["orbit_size"]))
    assert len(result)==101 and max(d for d,_ in result)==180
    return result


def family_from_character(offset,direction):
    """All permutations of an affine character in normalized chord coordinates."""
    S=set()
    for p in permutations(range(4)):
        b=tuple(offset[i] for i in p)
        v=tuple(direction[i] for i in p)
        # The direction is linear; do not reduce its coordinates modulo 1.
        d=(v[0]+v[1],v[0],-v[3])
        S.add(tri.canonical_line(tuple(map(F,d)),chord_triple(b)))
    return S


def check_fermat_families():
    H=family_from_character((F(0),F(0),F(1,2),F(1,2)),(2,-1,-1,0))
    J=family_from_character((F(0),F(0),F(1,3),F(2,3)),(-3,1,1,1))
    K=family_from_character((F(0),F(0),F(1,4),F(3,4)),(4,-2,-1,-1))
    # The J family is unchanged under negation and a permutation (or by
    # reparameterizing with the negative of the character parameter).
    assert H == tri.FAMILY_A|tri.FAMILY_B
    assert J == tri.FAMILY_C
    assert K == tri.FAMILY_D
    print("The three Shioda-Aoki character families give precisely the 32 chord cosets")


def sporadic_pairs(keys):
    triples=set()
    for d,a in keys:
        for u in tri.units(d):
            b=tuple(F(u*i%d,d) for i in a)
            for p in set(permutations(b)):
                x,y,z=chord_triple(p)
                assert valid((x,y,z))
                assert not tri.in_family(d,tuple(int(d*t) for t in (x,y,z)),tri.family_test(d))
                triples.add((x,y,z))
    return triples


def at(f,t):
    return tuple((w*t+a)%1 for w,a in zip(*f))


def integer_solutions(v,c):
    """All t mod 1 satisfying v*t+c = 0 mod 1, or None for an identity."""
    if v==0:
        return None if c%1==0 else set()
    return {((F(k)-c)/v)%1 for k in range(abs(v))}


def overlap_times(F1,F2):
    """Parameters of F1 with its image in F2."""
    v,c=F1
    w,b=F2
    a=tri.bezout(w)
    rate=sum(k*s for k,s in zip(a,v))
    shift=sum(k*(p-q) for k,p,q in zip(a,c,b))
    result=None
    for p,q,s,t in zip(v,c,w,b):
        S=integer_solutions(p-s*rate,q-t-s*shift)
        if S is not None:
            result=S if result is None else result&S
    assert result is not None or F1==F2
    return result


def degeneration_times(f):
    v,c=f
    vel=(0,)+v
    off=(F(0),)+c
    result=set()
    for i,j in combinations(range(4),2):
        S=integer_solutions(vel[i]-vel[j],off[i]-off[j])
        assert S is not None
        result|=S
    S=integer_solutions(v[0]-v[1]-v[2],c[0]-c[1]-c[2])
    assert S is not None
    return result|S


def pair_coefficients(sporadics):
    exceptional=set()
    for f in ALL:
        exceptional.update(at(f,t) for t in degeneration_times(f))
    for F1,F2 in combinations(ALL,2):
        exceptional.update(at(F1,t) for t in overlap_times(F1,F2))
    corrections=defaultdict(int)
    for p in exceptional:
        n=denominator(p)
        num=0
        for test in tri.family_test(n):
            num+=tri.in_family(n,tuple(int(n*t) for t in p),[test])
        assert num>=1
        corrections[n]+=int(valid(p))-num
    print("Pair correction from overlapping and degenerate family points:",dict(sorted(corrections.items())))
    for d,ct in Counter(denominator(p) for p in sporadics).items():
        corrections[d]+=ct
    result={d:F(ct,8) for d,ct in corrections.items() if ct}
    leading=Counter()
    for f in ALL:
        leading[denominator(f[1])]+=F(1,8)
    assert leading=={2:3,3:1}
    return result


def lines(p):
    x,y,z=p
    return ((F(0),x),tuple(sorted((y,z))))


def canonical_lines(S):
    return min(tuple(sorted(tuple(sorted((t-q)%1 for t in L)) for L in S))
               for q in {t for L in S for t in L})


@lru_cache(maxsize=None)
def family_pairs(x):
    result=set()
    for v,c in ALL:
        for k in range(v[0]):
            t=(x-c[0]+k)/v[0]
            p=at((v,c),t)
            assert p[0]==x
            if valid(p):
                result.add(lines(p)[1])
    return result


def exact_concurrent(A,B,C):
    N=denominator(A+B+C)
    return concurrent(*(tuple(int(N*t) for t in L) for L in (A,B,C)),N)


def full_lines(pair,sporadic_by_x):
    (a,b),(c,d)=pair
    p=(F(0),(b-a)%1)
    q=tuple(sorted(((c-a)%1,(d-a)%1)))
    assert valid((p[1],*q))
    options=family_pairs(p[1]) | sporadic_by_x[p[1]]
    result={p,q}
    for L in options:
        if L not in result and exact_concurrent(p,q,L):
            result.add(L)
    assert 2<=len(result)<=5
    return canonical_lines(result)


def parameter_terms(A,B,C):
    terms=Counter()
    for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
        L=(A,B,C)
        a,b=add(*L[i])
        for s in L[j]:
            terms[add((a,b),s)]+=1
        for s in L[k]:
            terms[add((a,b),s)]-=1
    return tuple(sorted((s,c,k) for (s,c),k in terms.items() if k))


def parameter_polynomial(terms):
    """Return the integer exponent scale, coefficient field, and polynomial."""
    D=denominator(s for s,c,k in terms)
    N=denominator(c for s,c,k in terms)
    lo=min(s for s,c,k in terms)
    degree=int(D*(max(s for s,c,k in terms)-lo))
    coeffs=[[0]*N for _ in range(degree+1)]
    for s,c,k in terms:
        coeffs[int(D*(s-lo))][int(N*c)]+=k
    return D,N,coeffs


def product_in_field(A,B,N):
    out=[fmpz_poly() for _ in range(len(A)+len(B)-1)]
    phi=cyclo(N)
    for i,a in enumerate(A):
        if a:
            for j,b in enumerate(B):
                if b:
                    out[i+j]+=(a*b)%phi
    return [v%phi for v in out]


def totient_sieve(n):
    phi=list(range(n+1))
    for p in range(2,n+1):
        if phi[p]==p:
            for k in range(p,n+1,p):
                phi[k]-=phi[k]//p
    return phi


@lru_cache(maxsize=None)
def cyclotomic_divisors(norm_key):
    p=fmpz_poly(list(norm_key))
    if p.degree()<=0:
        return ()
    # If a primitive m-th root is a zero, phi(m) <= degree(p).
    # phi(m) >= sqrt(m/2) gives this explicit finite bound.
    bound=2*p.degree()**2
    phi=totient_sieve(bound)
    result=[]
    for m in range(1,bound+1):
        if phi[m]<=p.degree() and not p%cyclo(m):
            result.append(m)
    return tuple(result)


@lru_cache(maxsize=None)
def torsion_parameters(terms):
    """All candidate t in [0,1); norm can add spurious roots, checked later."""
    D,N,coeffs=parameter_polynomial(terms)
    conjugates=[]
    us=tri.units(N) if N>1 else [1]
    for u in us:
        pol=[]
        for v in coeffs:
            c=[0]*N
            for i,k in enumerate(v):
                c[u*i%N]+=k
            pol.append(fmpz_poly(c)%cyclo(N))
        conjugates.append(pol)
    assert any(conjugates[0]), "a third distinct line is generically concurrent"
    norm=[fmpz_poly([1])]
    for P in conjugates:
        norm=product_in_field(norm,P,N)
    assert all(p.degree()<=0 for p in norm)
    key=tuple(int(p[0]) for p in norm)
    result=set()
    for m in cyclotomic_divisors(key):
        if m==1:
            result.add(F(0))
        for u in tri.units(m):
            t=F(D*u,m)
            if t<1:
                result.add(t)
    return tuple(sorted(result))


def evaluate_angle(pair,t):
    return tuple(sorted((s*t+c)%1 for s,c in pair))


def family_multiseeds():
    """Pairs of three-line configurations from intersections of affine families."""
    result=set()
    count=0
    for v,c in ALL:
        A=line(angle(0,0),angle(v[0],c[0]))
        B=line(angle(v[1],c[1]),angle(v[2],c[2]))
        for w,d in ALL:
            for k in range(w[0]):
                s=F(v[0],w[0])
                b=F(c[0]-d[0]+k,w[0])
                C=line(angle(w[1]*s,w[1]*b+d[1]),
                                angle(w[2]*s,w[2]*b+d[2]))
                if C in (A,B):
                    continue
                terms=parameter_terms(A,B,C)
                for t in torsion_parameters(terms):
                    P,Q,R=(evaluate_angle(L,t) for L in (A,B,C))
                    if not valid((P[1],*Q)) or not valid((P[1],*R)) or Q==R:
                        continue
                    if exact_concurrent(P,Q,R):
                        result.add(canonical_lines((P,Q)))
                count+=1
    print(f"Checked {count} affine-pair branches by cyclotomic factors; "
          f"{len(result)} exceptional pair rotation classes")
    return result


def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]


def count_at_divisor(S,D,d,j):
    classes=Counter()
    step=D//d
    for a,b in S:
        i,jj=int(D*a),int(D*b)
        if (i-jj)%step==0:
            classes[i%step]+=1
    return sum(comb(k,j) for k in classes.values() if k>=j)


def exceptional_coefficients(full):
    B={j:defaultdict(int) for j in range(3,6)}
    for S in full:
        if len(S)<3:
            continue
        D=denominator(tuple(x for L in S for x in L))
        for j in range(3,6):
            div_co={}
            for d in divisors(D):
                div_co[d]=count_at_divisor(S,D,d,j)-sum(
                    value for e,value in div_co.items() if d%e==0)
                B[j][d]+=div_co[d]
    return B


def format_terms(c):
    return " ".join(f"{v:+}d{d}" for d,v in sorted(c.items()) if v)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--angles",type=Path,default=ROOT/"data/exceptional-triangle-orbits.csv")
    ap.add_argument("--catalogue",type=Path)
    ap.add_argument("--characters-output",type=Path)
    ap.add_argument("--coefficients",type=Path)
    args=ap.parse_args()
    check_fermat_families()
    keys=normalized_characters(args.angles)
    print("Exceptional character orbits:",dict(sorted(Counter(d for d,_ in keys).items())))
    if args.characters_output:
        with args.characters_output.open("w", encoding="utf-8", newline="") as f:
            writer=csv.writer(f,lineterminator="\n")
            writer.writerow(("denominator","b0","b1","b2","b3","orbit_size"))
            for d,b in sorted(keys):
                orbit={tuple(sorted(u*t%d for t in b)) for u in tri.units(d)}
                # The normalized triangle also identifies a character with
                # its negative; the Galois orbit itself already contains both.
                up_to_sign={min(a,tuple(sorted(-t%d for t in a))) for a in orbit}
                assert len(up_to_sign)==keys[(d,b)][-1]
                writer.writerow((d,*b,len(orbit)))
    sporadics=sporadic_pairs(keys)
    print(len(sporadics),"normalized ordered chord triples outside the families")
    B2=pair_coefficients(sporadics)
    print("B2/n = (3*d2+d3)*n +",format_terms({k:int(v) for k,v in B2.items()}))
    assert all(v.denominator==1 for v in B2.values())
    sporadic_by_x=defaultdict(set)
    for p in sporadics:
        x,y,z=p
        sporadic_by_x[x].add(tuple(sorted((y,z))))
    seeds={canonical_lines(lines(p)) for p in sporadics}
    seeds|=family_multiseeds()
    full=set()
    seen=set()
    for pair in sorted(seeds):
        if pair in seen:
            continue
        S=full_lines(pair,sporadic_by_x)
        full.add(S)
        seen.update(canonical_lines((A,B)) for A,B in combinations(S,2))
    print("Universal sets by multiplicity:",dict(sorted(Counter(map(len,full)).items())))
    B=exceptional_coefficients(full)
    B[2]=B2
    A={}
    for k in range(2,6):
        coeff=defaultdict(F)
        for j in range(k,6):
            for d,c in B[j].items():
                coeff[d]+=(-1)**(j-k)*comb(j,k)*c
        A[k]=coeff
        print(f"E{k}/n =", "(3*d2+d3)*n +" if k==2 else "",format_terms({d:int(v) for d,v in coeff.items()}))
        assert all(v.denominator==1 for v in coeff.values())
    total=defaultdict(F)
    for coeff in A.values():
        for d,c in coeff.items():
            total[d]+=c
    print("E/n = (3*d2+d3)*n +",format_terms({d:int(v) for d,v in total.items()}))
    for n in (6,12,15,30,60,78,120):
        actual=exact_point_counts(n)
        derived={k:n*(sum(c for d,c in A[k].items() if n%d==0)
                       +(n*(3*(n%2==0)+(n%3==0)) if k==2 else 0))
                 for k in A}
        assert {k:v for k,v in derived.items() if v}==actual,(n,actual,derived)
        print("Verified",n,actual)
    if args.catalogue:
        with args.catalogue.open("w",encoding="utf-8",newline="") as f:
            writer=csv.writer(f,lineterminator="\n")
            writer.writerow(("id","d","multiplicity","incident_lines"))
            for i,S in enumerate(sorted(S for S in full if len(S)>=3),1):
                D=denominator(tuple(t for L in S for t in L))
                linestr=" ".join(f"{int(D*a)}-{int(D*b)}" for a,b in S)
                writer.writerow((i,D,len(S),linestr))
    if args.coefficients:
        with args.coefficients.open("w",encoding="utf-8",newline="") as f:
            writer=csv.writer(f,lineterminator="\n")
            writer.writerow(("quantity","divisor","n_coefficient","constant"))
            for name,coeff in ([("B"+str(j),B[j]) for j in sorted(B)]
                               +[("E"+str(j),A[j]) for j in sorted(A)]
                               +[("E",total)]):
                for d in sorted(set(coeff)|({2,3} if name in ("B2","E2","E") else set())):
                    linear={2:3,3:1}.get(d,0) if name in ("B2","E2","E") else 0
                    if coeff.get(d,0) or linear:
                        writer.writerow((name,d,linear,coeff.get(d,0)))


if __name__=="__main__":
    main()
