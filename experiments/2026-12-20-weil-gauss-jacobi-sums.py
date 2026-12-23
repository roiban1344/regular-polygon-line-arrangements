#!/usr/bin/env python3
"""Identify the prime-norm intersection coordinates with finite-field sums.

For an intersection representative alpha over F_p, compare the exact
cyclotomic values of Gauss and Jacobi sums over F_(p^r) with all
root-of-unity multiples of the conjugates of alpha^r.
"""
import csv
import importlib.util
import sys
from collections import Counter
from dataclasses import dataclass
from itertools import product
from math import gcd, lcm
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
source=Path(__file__).with_name('2026-12-20-weil-coordinate-types.py')
spec=importlib.util.spec_from_file_location('weil_types',source)
wt=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=wt
spec.loader.exec_module(wt)


@dataclass
class FiniteField:
    p: int
    r: int
    modulus: tuple
    generator: int

    @property
    def q(self):
        return self.p**self.r

    def digits(self,x):
        result=[]
        for _ in range(self.r):
            result.append(x%self.p)
            x//=self.p
        return result

    def encode(self,values):
        return sum((x%self.p)*self.p**i for i,x in enumerate(values))

    def add(self,x,y):
        return self.encode([a+b for a,b in zip(self.digits(x),self.digits(y))])

    def neg(self,x):
        return self.encode([-a for a in self.digits(x)])

    def multiply(self,x,y):
        p,r=self.p,self.r
        v=[0]*(2*r-1)
        for i,a in enumerate(self.digits(x)):
            for j,b in enumerate(self.digits(y)):
                v[i+j]=(v[i+j]+a*b)%p
        for k in range(2*r-2,r-1,-1):
            a=v[k]
            for j,b in enumerate(self.modulus):
                v[k-r+j]=(v[k-r+j]-a*b)%p
        return self.encode(v[:r])

    def power(self,x,k):
        result=1
        while k:
            if k&1:
                result=self.multiply(result,x)
            k>>=1
            if k:
                x=self.multiply(x,x)
        return result

    def trace(self,x):
        result=0
        for _ in range(self.r):
            result=self.add(result,x)
            x=self.power(x,self.p)
        assert result<self.p
        return result

    def powers(self):
        values=[1]
        for _ in range(1,self.q-1):
            values.append(self.multiply(values[-1],self.generator))
        assert len(set(values))==self.q-1 and 0 not in values
        assert self.multiply(values[-1],self.generator)==1
        return values


def make_field(p,r):
    q=p**r
    for coeff in product(range(p),repeat=r):
        if coeff[0]==0:
            continue
        for g in range(1,q):
            F=FiniteField(p,r,tuple(coeff)+(1,),g)
            values={1}
            x=g
            while x and x not in values:
                values.add(x)
                x=F.multiply(x,g)
            if x==1 and len(values)==q-1:
                return F
    raise AssertionError('finite field not found')


def target_orbit(d,vector,r,M):
    assert M%d==0
    field=wt.arithmetic(M)
    embedded=field.evaluate([(i*(M//d),x) for i,x in enumerate(vector) if x])
    powered=wt.power(field,embedded,r)
    orbit={}
    sparse=wt.terms(powered)
    for u in range(1,M):
        if gcd(u,M)!=1:
            continue
        for shift in range(M):
            target=field.evaluate([(i*u+shift,x) for i,x in sparse])
            orbit.setdefault(target,(u,shift))
    return field,orbit


def evaluate_sum(field,exponents):
    return field.evaluate(list(Counter(exponents).items()))


def search_sum(row,r,gauss=True,jacobi=True):
    p=int(row['prime']);d=int(row['representative_polygon'])
    target=Counter({int(i):int(c) for i,c in (term.split(':') for term in row['coordinate_power_basis'].split())})
    vector=tuple(target[i] for i in range(wt.arithmetic(d).degree))
    F=make_field(p,r)
    q=F.q
    if q==2:
        return []
    M=lcm(2,d,p*(q-1))
    field,orbit=target_orbit(d,vector,r,M)
    powers=F.powers()
    log={x:j for j,x in enumerate(powers)}
    wanted={}
    for a in range(1,q-1):
        if gauss:
            gauss_value=evaluate_sum(field,[(M//(q-1))*a*j+(M//p)*F.trace(x) for j,x in enumerate(powers)])
            if gauss_value in orbit:
                order=(q-1)//gcd(a,q-1)
                score=(order,a)
                if 'Gauss' not in wanted or score<wanted['Gauss'][0]:
                    wanted['Gauss']=(score,a,0,orbit[gauss_value])
        if jacobi:
            for b in range(a,q-1):
                if (a+b)%(q-1)==0:
                    continue
                value=evaluate_sum(field,[(M//(q-1))*(a*j+b*log[F.add(1,F.neg(x))])
                                           for j,x in enumerate(powers) if x!=1])
                if value in orbit:
                    order=(q-1)//gcd(q-1,a,b)
                    score=(order,a,b)
                    if 'Jacobi' not in wanted or score<wanted['Jacobi'][0]:
                        wanted['Jacobi']=(score,a,b,orbit[value])
    result=[]
    for kind,(_,a,b,(u,shift)) in wanted.items():
        result.append((p,d,r,q,kind,F.modulus,F.generator,a,b,M,u,shift))
    return result


if __name__=='__main__':
    rows=list(csv.DictReader((ROOT/'data/weil-coordinate-geometric-types.csv').open()))
    # Search each type in increasing finite-field size. The search can be
    # restricted to low degrees, which is enough for the examples below.
    with (ROOT/'data/weil-coordinate-character-sums.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(('prime','representative_polygon','extension_degree','field_size','sum_type','field_modulus_low_to_high',
                      'multiplicative_generator_encoding','character_a','character_b','ambient_root_order','target_automorphism','root_of_unity_shift'))
        for row in rows:
            p=int(row['prime']); max_r={2:4,3:4,5:2,7:1}[p]
            matches={}
            for r in range(1,max_r+1):
                for match in search_sum(row,r,gauss='Gauss' not in matches,jacobi='Jacobi' not in matches):
                    if match[4] not in matches:
                        matches[match[4]]=match
                        out.writerow((*match[:5],';'.join(map(str,match[5])),*match[6:]))
                        print(match,flush=True)
                        f.flush()
                if len(matches)==2:
                    break
            print('type',p,row['representative_polygon'],'matches',list(matches),flush=True)
