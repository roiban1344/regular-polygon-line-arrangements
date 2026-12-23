#!/usr/bin/env python3
"""Prime-norm rational-radius coordinates: ideal vectors and Honda–Tate types.

The valuation calculation uses the unramified odd-to-p cyclotomic component
and the uniformizer 1-zeta_(p^a). No p-adic approximation is involved.
"""
import csv
import importlib.util
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb, gcd, lcm
from pathlib import Path

import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
source=Path(__file__).with_name('2026-12-20-rational-radius-coordinate-fields.py')
spec=importlib.util.spec_from_file_location('radius_coordinates',source)
rc=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=rc
spec.loader.exec_module(rc)


def prime_part(n,p):
    pp=1
    while n%p==0:
        pp*=p
        n//=p
    return pp,n


def terms(vector):
    return [(i,c) for i,c in enumerate(vector) if c]


@lru_cache(None)
def arithmetic(n):
    return rc.rad.REAL.Arithmetic(n)


class IdealValuations:
    def __init__(self,n,p):
        self.n=n
        self.p=p
        self.pp,self.m=prime_part(n,p)
        self.e=self.pp-self.pp//p if self.pp>1 else 1
        self.x=sp.Symbol('x')
        poly=sp.Poly(sp.cyclotomic_poly(self.m,self.x),self.x,modulus=p)
        self.factors=sorted((f.monic() for f,mult in poly.factor_list()[1]),key=lambda f:tuple(map(int,f.all_coeffs())))
        assert all(mult==1 for _,mult in poly.factor_list()[1])
        self.u=pow(self.m,-1,self.pp) if self.pp>1 else 0
        self.v=pow(self.pp,-1,self.m) if self.m>1 else 0
        self.frob_order=1 if self.m==1 else int(sp.n_order(p,self.m))
        assert len(self.factors)*self.e*self.frob_order==int(sp.totient(n))
        self.powers=[]
        for f in self.factors:
            rs=[sp.Poly(1,self.x,modulus=p)]
            X=sp.Poly(self.x,self.x,modulus=p)
            for _ in range(1,self.m):
                rs.append((rs[-1]*X).rem(f))
            self.powers.append(rs)

    def vector(self,sparse):
        """Absolute norm squared is p, so each local exponent is at most e."""
        betas=[]
        for j in range(self.e):
            values=Counter()
            for i,c in sparse:
                k=self.u*i%self.pp
                if k>=j:
                    values[self.v*i%self.m]+=c*(-1)**j*comb(k,j)
            betas.append({i:c%self.p for i,c in values.items() if c%self.p})
        result=[]
        for rs in self.powers:
            exponent=self.e
            for j,beta in enumerate(betas):
                value=sp.Poly(0,self.x,modulus=self.p)
                for i,c in beta.items():
                    value+=rs[i].mul_ground(c)
                if not value.is_zero:
                    exponent=j
                    break
            result.append(exponent)
        return tuple(result)

    @lru_cache(None)
    def permutation(self,u):
        """F_i's root maps to the root of F_j under the u-th power."""
        result=[]
        for rs in self.powers:
            found=[]
            for j,f in enumerate(self.factors):
                value=sp.Poly(0,self.x,modulus=self.p)
                for (k,),c in f.terms():
                    value+=rs[k*u%self.m].mul_ground(c)
                if value.is_zero:
                    found.append(j)
            assert len(found)==1
            result.append(found[0])
        assert len(set(result))==len(result)
        return tuple(result)

    def orbit_key(self,vector):
        return min(tuple(vector[j] for j in self.permutation(u))
                   for u in range(1,self.m+1) if gcd(u,self.m)==1)


def multiply(field,a,b):
    return field.evaluate([(i+j,x*y) for i,x in terms(a) for j,y in terms(b)])


def power(field,vector,k):
    result=(1,)+(0,)*(field.degree-1)
    while k:
        if k&1:
            result=multiply(field,result,vector)
        k>>=1
        if k:
            vector=multiply(field,vector,vector)
    return result


def representative(seeds):
    best=None
    for d,sparse in seeds:
        field=arithmetic(d)
        for vector in rc.rotations_in(field,sparse):
            degree=rc.conjugate_degree(field,terms(vector))
            score=(degree,d,sum(abs(c) for c in vector),vector)
            if best is None or score<best:
                best=score
    return best


def newton_slopes(polynomial,p):
    """Normalized Newton slopes of a monic integral p-Weil polynomial."""
    coeffs=list(reversed(sp.Poly(polynomial,sp.Symbol('x')).all_coeffs()))
    hull=[]
    for k,c in enumerate(coeffs):
        if not c:
            continue
        c=abs(int(c));v=0
        while c%p==0:
            c//=p;v+=1
        while len(hull)>=2:
            a,b=hull[-2],hull[-1]
            if F(v-b[1],k-b[0])>F(b[1]-a[1],b[0]-a[0]):
                break
            hull.pop()
        hull.append((k,v))
    slopes=Counter()
    for (i,v),(j,w) in zip(hull,hull[1:]):
        slopes[F(v-w,j-i)]+=j-i
    return dict(slopes)


def stabilized_type(d,vector,p):
    d2=lcm(2,d)
    field=arithmetic(d2)
    v=field.evaluate([(i*(d2//d),c) for i,c in terms(vector)])
    sparse=terms(v)
    orbit={r:j for j,r in enumerate(rc.rotations_in(field,sparse))}
    assert len(orbit)==d2
    units=[u for u in range(1,d2) if gcd(u,d2)==1]
    images={u:field.evaluate([(u*i,c) for i,c in sparse]) for u in units}
    H={u for u,image in images.items() if image==v}
    Hstable={u for u,image in images.items() if image in orbit}
    exponent=lcm(*(d2//gcd(d2,orbit[images[u]]) for u in Hstable))
    vstar=power(field,v,exponent)
    assert Hstable=={u for u in units if field.evaluate([(u*i,c) for i,c in terms(vstar)])==vstar}
    # Newton slopes from exact local valuations in L (normalized by ramification).
    local=IdealValuations(d2,p)
    valuation=local.vector(sparse)
    slopes=Counter(F(x,local.e) for x in valuation)
    local_order=local.frob_order*local.e
    powers_p={pow(p,j,local.m) for j in range(local.frob_order)}
    decomposition={u for u in units if u%local.m in powers_p}
    assert len(decomposition)==local_order
    assert set(slopes)=={1-x for x in slopes}

    def honda(subgroup):
        intersection=len(decomposition&subgroup)
        assert local_order%intersection==0 and len(units)%len(subgroup)==0
        local_degree=local_order//intersection
        degree=len(units)//len(subgroup)
        index=lcm(*( (s*local_degree).denominator for s in slopes),2 if d2-1 in subgroup else 1)
        assert degree*index%2==0
        # Every slope occurs e*f times among all conjugates in the big field.
        assert all(count*local_order%len(subgroup)==0 for count in slopes.values())
        distribution={s:count*local_order//len(subgroup) for s,count in slopes.items()}
        assert sum(distribution.values())==degree
        return degree,local_degree,index,degree*index//2,distribution

    current=honda(H)
    stable=honda(Hstable)
    assert current[3]%stable[3]==0
    # Within the root-of-unity twist class, find the least r such that a twist
    # of alpha^r lies in the stabilized field. The twisting root must belong
    # to L itself since both alpha^r and the target lie in L.
    minimal_r=None
    for r in range(1,exponent+1):
        rotations=[k for k in range(d2) if all(
            (r*orbit[images[u]]+(u-1)*k)%d2==0 for u in Hstable
        )]
        if rotations:
            minimal_r=r
            base_power=power(field,v,r)
            beta=field.evaluate([(i+rotations[0],c) for i,c in terms(base_power)])
            assert Hstable=={u for u in units if field.evaluate([(u*i,c) for i,c in terms(beta)])==beta}
            break
    assert minimal_r is not None
    return exponent,rc.polynomial(d2,vstar),current,stable,valuation,d2,minimal_r,rc.polynomial(d2,beta)


def main():
    pairs=rc.rad.read_pairs()
    D=lcm(*(d for d,b,c,e,q in pairs))
    master=arithmetic(D)
    locals={p:IdealValuations(D,p) for p in (2,3,5,7)}
    groups=defaultdict(list)
    # Verify the ideal/rotation correspondence directly in Q(zeta_840).
    ideals_to_rotations={}
    rotations_to_ideals={}
    for d,b,c,e,q in pairs:
        den,coordinate=rc.coordinate(arithmetic(d),b,c,e)
        norm=den*den*q
        if norm.denominator!=1 or not sp.isprime(int(norm)):
            continue
        p=int(norm)
        sparse=terms(coordinate)
        embedded=[(i*(D//d),c) for i,c in sparse]
        vec=locals[p].vector(embedded)
        per=locals[p].permutation((-1)%locals[p].m)
        assert all(vec[i]+vec[j]==locals[p].e for i,j in enumerate(per))
        rotation=min(rc.rotations_in(master,embedded))
        assert ideals_to_rotations.setdefault((p,vec),rotation)==rotation
        assert rotations_to_ideals.setdefault((p,rotation),vec)==vec
        groups[p,locals[p].orbit_key(vec)].append((q,d,sparse,vec))
    records=[]
    for (p,vkey),seeds in sorted(groups.items()):
        degree,d,weight,vector=representative([(d,sparse) for q,d,sparse,v in seeds])
        exponent,pstar,current,stable,valuation,d2,minimal_r,twisted_poly=stabilized_type(d,vector,p)
        poly=rc.polynomial(d,vector)
        assert current[0]==degree
        assert newton_slopes(poly,p)==current[4]
        rings=sorted({q for q,d,sparse,v in seeds})
        dset=sorted({d for q,d,sparse,v in seeds})
        classes=len({v for q,d,sparse,v in seeds})
        row=(p,classes,';'.join(map(str,rings)),';'.join(map(str,dset)),d,degree,
             ' '.join(f'{i}:{c}' for i,c in terms(vector)),poly,
             ';'.join(f'{s}:{m*current[2]}' for s,m in sorted(current[4].items())),
             current[2],current[3],exponent,stable[0],stable[2],stable[3],current[3]//stable[3],pstar,
             minimal_r,twisted_poly)
        records.append(row)
        print(row)
    output=ROOT/'data/weil-coordinate-geometric-types.csv'
    with output.open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(('prime','rotation_classes','radii_squared','primitive_polygons','representative_polygon',
                         'frobenius_degree','coordinate_power_basis','frobenius_minpoly','newton_slopes_multiplicity',
                         'division_index','dimension','stabilizing_extension','stable_center_degree','stable_division_index',
                         'geometric_simple_dimension','geometric_multiplicity','stabilized_minpoly',
                         'minimum_twisted_extension','minimum_twisted_minpoly'))
        writer.writerows(records)
    print(len(records),'geometric types;',len(ideals_to_rotations),'rotation classes at prime norms.')


if __name__=='__main__':
    main()
