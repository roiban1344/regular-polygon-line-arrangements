#!/usr/bin/env python3
"""One exact base sweep for all real multiquadratic coefficient fields.

The relevant universal field is Q(sqrt(2),sqrt(3),sqrt(5)), conductor 120.
The eight sign automorphisms determine all sixteen of its subfields.
Every divisor polygon is counted as a subconfiguration of the 120-gon.
"""
import argparse
import csv
import importlib.util
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path

source=Path(__file__).with_name("real_cyclotomic_intersections.py")
spec=importlib.util.spec_from_file_location("multi_cyclotomic",source)
real=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=real
spec.loader.exec_module(real)
sp=real.base.sp
N=120
RADICANDS=(1,2,3,6,5,10,15,30)


def span(gens):
    s={0}
    for a in gens:
        s|={a^b for b in s}
    return frozenset(s)


def annihilator(elements):
    return sum(1<<u for u in range(8) if all((u&v).bit_count()%2==0 for v in elements))


def field_label(elements):
    return ";".join(str(RADICANDS[v]) for v in elements if v) or "Q"


def subfields():
    groups={span(g) for k in range(4) for g in combinations(range(1,8),k)}
    assert len(groups)==16
    return [(field_label(sorted(g)),len(g),annihilator(g))
            for g in sorted(groups,key=lambda v:(len(v),sorted(v)))]


def sign_automorphisms():
    representatives={}
    kernel=[]
    for u in range(1,N):
        if gcd(u,N)!=1:
            continue
        mask=sum(1<<i for i,d in enumerate((8,12,5)) if sp.kronecker_symbol(d,u)==-1)
        representatives.setdefault(mask,u)
        if mask==0:
            kernel.append(u)
    assert len(representatives)==8 and len(kernel)==4
    return representatives,[u for u in real.generators(kernel,N) if u not in (1,N-1)]


def all_counts():
    fields=subfields()
    autom,kernel=sign_automorphisms()
    arithmetic=real.Arithmetic(N)
    divisors=[d for d in range(3,N+1) if N%d==0]
    polygons={d:N//d for d in divisors}
    totals=defaultdict(Counter)
    conductor_counts=Counter()

    @lru_cache(maxsize=250000)
    def parameter_field(b,c,d):
        if not arithmetic.fixed(0,b,c,d,kernel):
            return 0
        return 1+sum(1<<mask for mask,u in autom.items() if mask and
                     arithmetic.fixed(0,b,c,d,[u]))

    @lru_cache(maxsize=None)
    def eligible(fixed):
        return [label for label,degree,group in fields if group&fixed==group]

    @lru_cache(maxsize=None)
    def containing_polygons(divisor):
        return [d for d,step in polygons.items() if divisor%step==0]

    # Reversing the first chord and rotating its first endpoint back to 0
    # interchanges b and N-b. Their anchored incidence totals are identical.
    for b in range(1,N//2+1):
        weight=1 if 2*b==N else 2
        points=defaultdict(lambda:[0,None,N])
        others=[i for i in range(1,N) if i!=b]
        for c,d in combinations(others,2):
            if (c+d-b)%N==0:
                continue
            first=parameter_field(b,c,d)
            if not first:
                continue
            s_other=sorted(((N-c)%N,(b-c)%N))
            second=parameter_field((d-c)%N,*s_other)
            if not second:
                continue
            common=first&second
            assert common&1
            divisor=gcd(N,b,c,d)
            t=arithmetic.parameter_key(b,c,d)
            inside=(c<b)!=(d<b)
            for label in eligible(common):
                for n in containing_polygons(divisor):
                    entry=points[t,label,n]
                    if entry[0]:
                        assert entry[1]==inside
                    entry[0]+=1
                    entry[1]=inside
                    entry[2]=gcd(entry[2],divisor)
        for (t,label,n),(m,inside,divisor) in points.items():
            center=(2*b==N and t[0]==F(1,2) and not any(t[1:]))
            k=m+1
            totals[label,n][inside,k]+=weight
            conductor_counts[label,n,inside,k,0 if center else N//divisor]+=weight
        if b%10==0:
            print("anchor",b,"field cache",parameter_field.cache_info(),flush=True)
    result={}
    primitive={}
    for (label,n),counts in totals.items():
        for (inside,k),a in counts.items():
            assert n*a%(2*k)==0
            result[label,n,inside,k]=n*a//(2*k)
    for (label,n,inside,k,divisor),a in conductor_counts.items():
        assert n*a%(2*k)==0
        primitive[label,n,inside,k,divisor]=n*a//(2*k)
    return fields,divisors,result,primitive


def mobius_coefficients(fields,divisors,result):
    # The center is counted separately, and each remaining count divided by n
    # is a function of gcd(n,120). Möbius inversion gives exact coefficients.
    answer=[]
    for label,degree,_ in fields:
        coefficients=defaultdict(F)
        for n in divisors:
            for inside in (True,False):
                counts={k:v for (f,m,s,k),v in result.items()
                        if f==label and m==n and s==inside}
                if inside and n%2==0:
                    counts[n//2]-=1
                keys=set(counts)|{k for m,s,k in coefficients if s==inside and n%m==0}
                for k in keys:
                    value=F(counts.get(k,0),n)-sum(c for (m,s,j),c in coefficients.items()
                        if m!=n and n%m==0 and s==inside and j==k)
                    if value:
                        coefficients[n,inside,k]=value
        for (n,inside,k),value in sorted(coefficients.items()):
            answer.append([label,degree,n,int(inside),k,str(value)])
    return answer


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--primitive-output",type=Path,required=True)
    parser.add_argument("--coefficients",type=Path,required=True)
    args=parser.parse_args()
    fields,divisors,result,primitive=all_counts()
    # Cross-check each quadratic field against the already established theorem.
    for label,degree,group in fields:
        if degree>2:
            continue
        d=1 if degree==1 else int(label)
        for n in divisors:
            r2=int(n%2==0)
            expect_i=r2+2*n*(n%6==0)
            expect_x=3*n*(n%6==0)
            if d==2:
                expect_i+=n*(6*(n%8==0)+2*(n%24==0))
                expect_x+=n*(11*(n%8==0)+2*(n%24==0))
            if d==3:
                expect_i+=23*n*(n%12==0)
                expect_x+=46*n*(n%12==0)
            if d==5:
                expect_i+=n*((n%5==0)+15*(n%10==0)+4*(n%30==0))
                expect_x+=n*((n%5==0)+29*(n%10==0)+4*(n%30==0))
            if d==6:
                expect_i+=2*n*(n%24==0)
                expect_x+=2*n*(n%24==0)
            actual=Counter()
            for (f,m,inside,k),count in result.items():
                if f==label and m==n:
                    actual[inside]+=count
            assert actual[True]==expect_i and actual[False]==expect_x,(label,n,actual,expect_i,expect_x)
    # Independently check the prime-component composition theorem at every
    # divisor, including the non-quadratic subfields.
    for label,degree,_ in fields:
        radicands=set() if label=="Q" else set(map(int,label.split(";")))
        core=radicands.intersection({2,3,6})
        core_label=field_label(sorted(RADICANDS.index(d) for d in core))
        for n in divisors:
            expected=Counter()
            actual=Counter()
            for (f,m,inside,k),count in result.items():
                if m!=n:
                    continue
                if f==label:
                    actual[inside,k]+=count
                if f==core_label:
                    expected[inside,k]+=count
                if 5 in radicands and f=="5":
                    expected[inside,k]+=count
                if 5 in radicands and f=="Q":
                    expected[inside,k]-=count
            if 5 in radicands:
                correction=n*(4*(2 in core)*(n%40==0)+4*(3 in core)*(n%60==0)
                              +8*({2,3}<=core)*(n%120==0))
                expected[True,2]+=correction
                expected[False,2]+=correction
            assert actual==expected,(label,n,actual,expected)
    with args.output.open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(["field_radicands","polygon","inside","multiplicity","points"])
        writer.writerows([label,n,int(inside),k,value] for (label,n,inside,k),value in sorted(result.items()))
    with args.primitive_output.open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(["field_radicands","polygon","inside","multiplicity","minimal_polygon_0_for_center","points"])
        writer.writerows([label,n,int(inside),k,d,value] for (label,n,inside,k,d),value in sorted(primitive.items()))
    with args.coefficients.open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(["field_radicands","degree","divisor","inside","multiplicity","coefficient_n_delta_d"])
        writer.writerows(mobius_coefficients(fields,divisors,result))
    for label,degree,_ in fields:
        total=Counter()
        for (f,n,inside,k),v in result.items():
            if label==f and n==120:
                total[inside]+=v
        print(label,degree,total,flush=True)


if __name__=="__main__":
    main()
