"""Exact norms and dependence of semiregular Picard defects on local generators."""
import csv
from collections import Counter
from math import gcd
from pathlib import Path
import runpy
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
FORMULA = runpy.run_path(str(ROOT/'experiments'/'2026-12-20-composite-fermat-picard.py'))


def split_norm_types(f):
    x = sp.Symbol('x')
    phi = sp.Poly(sp.cyclotomic_poly(f,x),x,domain=sp.ZZ)
    roots = [sp.Poly(x**a,x,domain=sp.ZZ).rem(phi) for a in range(f)]
    types = Counter()
    for i in range(f):
        for j in range(f):
            for k in range(f):
                if sorted((0,i)) == sorted((j,k)):
                    continue
                norm = abs(int(phi.resultant(roots[0]+roots[i]-roots[j]-roots[k])))
                assert norm
                split = tuple((int(p),e) for p,e in sp.factorint(norm).items() if p%f==1)
                if split:
                    types[split] += 1
    return types


if __name__=='__main__':
    with (ROOT/'data'/'semiregular-defect-norms.csv').open('w',newline='') as file:
        writer=csv.writer(file)
        writer.writerow(('frobenius_order','split_prime_factors','ordered_triples'))
        for f in range(3,16,2):
            types=split_norm_types(f)
            for factors,count in sorted(types.items()):
                writer.writerow((f,';'.join(f'{p}^{e}' for p,e in factors),count))
    n=31*61
    for p, expected in [(317,11649151),(6827,11627551)]:
        assert sp.isprime(p)
        group=tuple(pow(p,i,n) for i in range(15))
        assert len(set(group))==15 and pow(p,15,n)==1
        assert all(gcd(u-1,n)==1 for u in group if u!=1)
        result=FORMULA['semiregular_formula'](n,group)
        assert result==expected
        print(n,p,result)
