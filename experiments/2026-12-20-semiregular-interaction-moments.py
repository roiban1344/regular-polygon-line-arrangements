"""Orthogonal interaction contributions to the variance of the Picard defect."""
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
import csv
import runpy

ROOT=Path(__file__).resolve().parents[1]
LOCAL=runpy.run_path(str(ROOT/'experiments'/'2026-12-20-semiregular-local-interactions.py'))


def moments(f, primes, catalogue):
    units=LOCAL['units'](f)
    m=len(units)
    data=[]
    for relation,size,weight,split,profiles in catalogue:
        values={l:{u:l**min(1,profiles.get(l,{}).get(u,0)) for u in units} for l in primes}
        means={l:Fraction(sum(values[l].values()),m) for l in primes}
        data.append((Fraction(weight*size,m),values,means))
    mean=3*m*sum(c*(prod(mu.values())-1) for c,_,mu in data)
    result=[]
    for k in range(2,len(primes)+1):
        for subset in combinations(primes,k):
            active=[(c*prod(mu[l] for l in primes if l not in subset),
                     {l:{u:v[u]-mu[l] for u in units} for l,v in values.items() if l in subset})
                    for c,values,mu in data if all(len(set(values[l].values()))>1 for l in subset)]
            variance=Fraction(0)
            for c,a in active:
                for d,b in active:
                    for t in units:
                        correlations=[sum(a[l][u]*b[l][t*u%f] for u in units)/m for l in subset]
                        variance+=c*d*prod(correlations)
            result.append((subset,9*m*variance))
    return mean,result


if __name__=='__main__':
    out=ROOT/'data'/'semiregular-interaction-moments.csv'
    with out.open('w',newline='') as file:
        writer=csv.writer(file)
        writer.writerow(('order','degree','interaction_primes','variance_contribution','mean_defect'))
        for f,primes in [(15,(31,61,181)),(23,(47,139,277)),(25,(101,151,401))]:
            cat=LOCAL['catalogue'](f)
            mean,contributions=moments(f,primes,cat)
            distribution=LOCAL['squarefree_distribution'](f,primes,cat)
            base=3*sum((l-1)*len(LOCAL['relation_set'](f,l)) for l in primes)
            total=sum(row[2] for row in distribution)
            check_mean=Fraction(sum((3*extra+base)*count for _,extra,count,_ in distribution),total)
            check_variance=sum((3*extra+base-check_mean)**2*count for _,extra,count,_ in distribution)/total
            assert check_mean==mean and check_variance==sum(v for _,v in contributions)
            print(f,'mean',mean,'variance',check_variance,'contributions',contributions)
            for subset,variance in contributions:
                writer.writerow((f,prod(primes),';'.join(map(str,subset)),str(variance),str(mean)))
