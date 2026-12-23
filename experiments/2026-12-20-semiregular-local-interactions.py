"""Arithmetic interactions of normalized four-root relations for odd Frobenius order.

Quotient unordered pair-sum equalities by torsion rotation, exchanging the
pairs, and Galois action. Compute exact resultant norms and split-prime local
valuation profiles. The latter describe all semiregular Picard defects at
this order, including arbitrary prime powers and several split primes.
"""

import argparse
import csv
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, prod
from pathlib import Path

from flint import fmpz, fmpz_poly

ROOT = Path(__file__).resolve().parents[1]


@lru_cache(maxsize=None)
def units(f):
    return tuple(u for u in range(1,f) if gcd(u,f)==1)


def normalize(f,i,j,k):
    """All ordered normalized triples for the same translated pair of pairs."""
    triples=set()
    A,B=(0,i),(j,k)
    for left,right in ((A,B),(B,A)):
        for a,b in (left,left[::-1]):
            x,y,z=(b-a)%f,(right[0]-a)%f,(right[1]-a)%f
            triples.add((x,y,z))
            triples.add((x,z,y))
    return min(triples),len(triples)


@lru_cache(maxsize=None)
def primitive_root(f,l):
    factors=[int(q) for q,e in fmpz(f).factor()]
    for base in range(2,l):
        root=pow(base,(l-1)//f,l)
        if all(pow(root,f//q,l)!=1 for q in factors):
            return min(pow(root,u,l) for u in units(f))
    raise AssertionError((f,l))


def hensel_root(f,l,exponent):
    root=primitive_root(f,l)
    modulus=l
    for _ in range(1,exponent):
        next_modulus=modulus*l
        residue=(pow(root,f,next_modulus)-1)%next_modulus
        assert residue%modulus==0
        correction=(-residue//modulus)*pow(f*pow(root,f-1,l),-1,l)%l
        root+=modulus*correction
        modulus=next_modulus
    assert pow(root,f,modulus)==1
    return root


def local_profile(f,relation,l,exponent):
    # One extra Hensel digit certifies valuations up to the norm exponent.
    modulus=l**(exponent+1)
    root=hensel_root(f,l,exponent+1)
    powers=[pow(root,i,modulus) for i in range(f)]
    i,j,k=relation
    profile={}
    for u in units(f):
        value=(1+powers[u*i%f]-powers[u*j%f]-powers[u*k%f])%modulus
        assert value!=0
        valuation=0
        while value%l==0:
            valuation+=1
            value//=l
        if valuation:
            profile[u]=valuation
    assert sum(profile.values())==exponent, (f,relation,l,exponent,profile)
    return profile


def catalogue(f):
    remaining=set()
    for i in range(f):
        for j,k in combinations_with_replacement(range(f),2):
            # If the two unordered pairs share a vertex, cancellation leaves
            # a difference of distinct roots, which has no split prime factor.
            if j in (0,i) or k in (0,i):
                continue
            relation,_=normalize(f,i,j,k)
            if relation==(i,j,k):
                remaining.add(relation)
    phi=fmpz_poly.cyclotomic(f)
    result=[]
    covered=0
    while remaining:
        relation=min(remaining)
        i,j,k=relation
        orbit={normalize(f,i*u%f,j*u%f,k*u%f)[0] for u in units(f)}
        assert orbit<=remaining
        remaining-=orbit
        weight=normalize(f,*relation)[1]
        assert all(normalize(f,*r)[1]==weight for r in orbit)
        covered+=len(orbit)*weight
        polynomial=fmpz_poly([0]*f)
        polynomial[0]+=1
        polynomial[i]+=1
        polynomial[j]-=1
        polynomial[k]-=1
        norm=abs(phi.resultant(polynomial))
        assert norm
        factors=norm.factor()
        assert prod(p**e for p,e in factors)==norm
        split=tuple((int(l),int(e)) for l,e in factors if l%f==1)
        if split:
            assert all(fmpz(l).is_prime() for l,e in split)
            profiles={l:local_profile(f,relation,l,e) for l,e in split}
            stabilizer={u for u in units(f) if normalize(f,i*u%f,j*u%f,k*u%f)[0]==relation}
            assert len(stabilizer)*len(orbit)==len(units(f))
            assert all(all(profile.get(u,0)==profile.get(u*v%f,0)
                           for v in stabilizer for u in units(f)) for profile in profiles.values())
            result.append((relation,len(orbit),weight,split,profiles))
    assert covered==(f-1)*((f-1)+(f-2)**2)
    return result


def graph_has_cycle(catalog):
    edges={edge for _,_,_,split,_ in catalog for edge in combinations([l for l,e in split],2)}
    parent={p:p for edge in edges for p in edge}

    def find(p):
        while parent[p]!=p:
            p=parent[p]
        return p

    for a,b in edges:
        if find(a)==find(b):
            return True
        parent[find(a)]=find(b)
    return False


def relation_set(f,l,orientation=1):
    root=pow(primitive_root(f,l),orientation,l)
    powers=[pow(root,i,l) for i in range(f)]
    inverse={x:i for i,x in enumerate(powers)}
    result=set()
    for i in range(f):
        for j in range(f):
            k=inverse.get((1+powers[i]-powers[j])%l)
            if k is not None and sorted((0,i))!=sorted((j,k)):
                result.add((i,j,k))
    return result


def orbit_defect(f,catalog,local):
    """Defect divided by 3. local maps prime to (exponent,root orientation)."""
    defect=0
    for _,size,weight,split,profiles in catalog:
        active=[(l,*local[l],profiles[l]) for l,e in split if l in local]
        if not active:
            continue
        total=sum(prod(l**min(a,profile.get(u*v%f,0)) for l,a,v,profile in active)-1
                  for u in units(f))
        stabilizer=len(units(f))//size
        assert total%stabilizer==0
        defect+=weight*(total//stabilizer)
    return defect


def squarefree_distribution(f,primes,catalog):
    """All relative Frobenius orientations, with the first orientation fixed."""
    profiles=[{u:relation_set(f,l,u) for u in units(f)} for l in primes]
    subsets=[t for r in range(2,len(primes)+1) for t in combinations(range(len(primes)),r)]
    counts=Counter()
    witness={}
    for rest in product(units(f),repeat=len(primes)-1):
        orientations=(1,)+rest
        local_sets=[profile[u] for profile,u in zip(profiles,orientations)]
        pattern=tuple(len(set.intersection(*(local_sets[i] for i in sub))) for sub in subsets)
        extra=sum(prod(primes[i]-1 for i in sub)*c for sub,c in zip(subsets,pattern))
        base=sum((l-1)*len(profile[1]) for l,profile in zip(primes,profiles))
        local={l:(1,u) for l,u in zip(primes,orientations)}
        assert base+extra==orbit_defect(f,catalog,local)
        counts[pattern,extra]+=1
        witness[pattern,extra]=orientations
    return [(pattern,extra,count,witness[pattern,extra]) for (pattern,extra),count in sorted(counts.items())]


def serialize_profiles(profiles):
    return ';'.join(f'{l}:'+','.join(f'{u}={v}' for u,v in sorted(profile.items()))
                    for l,profile in profiles.items())


def main(limit):
    existing=Counter()
    with (ROOT/'data'/'semiregular-defect-norms.csv').open() as file:
        for row in csv.DictReader(file):
            factors=tuple(tuple(map(int,p.split('^'))) for p in row['split_prime_factors'].split(';'))
            existing[int(row['frobenius_order']),factors]=int(row['ordered_triples'])
    examples={15:(31,61,181),23:(47,139,277),25:(101,151,401)}
    with (ROOT/'data'/'semiregular-relation-orbits.csv').open('w',newline='') as orbit_file, \
         (ROOT/'data'/'semiregular-interaction-summary.csv').open('w',newline='') as summary_file, \
         (ROOT/'data'/'semiregular-interaction-distributions.csv').open('w',newline='') as dist_file:
        orbit_writer=csv.writer(orbit_file)
        summary_writer=csv.writer(summary_file)
        dist_writer=csv.writer(dist_file)
        orbit_writer.writerow(('order','representative','galois_orbit_size','ordered_triples_per_class','split_norm_factors','local_valuation_profiles'))
        summary_writer.writerow(('order','exceptional_galois_orbits','max_split_prime_count','interaction_graph_cycle','max_local_valuation','witness_relation','witness_primes'))
        dist_writer.writerow(('order','degree','primes','pair_and_triple_intersections','extra_defect_over_local_sum','relative_orientation_count','orientation_witness'))
        previous_max=0
        for f in range(3,limit+1,2):
            cat=catalogue(f)
            if f<=15:
                observed=Counter()
                for _,size,weight,split,_ in cat:
                    observed[split]+=size*weight
                assert observed==Counter({split:c for (order,split),c in existing.items() if order==f})
            for relation,size,weight,split,profiles in cat:
                orbit_writer.writerow((f,' '.join(map(str,relation)),size,weight,
                                       ';'.join(f'{l}^{e}' for l,e in split),serialize_profiles(profiles)))
            witness=max(cat,key=lambda r:len(r[3]),default=None)
            maximum=0 if witness is None else len(witness[3])
            maxval=max((v for *_,profiles in cat for profile in profiles.values() for v in profile.values()),default=0)
            summary_writer.writerow((f,len(cat),maximum,int(graph_has_cycle(cat)),maxval,
                                     '' if witness is None else ' '.join(map(str,witness[0])),
                                     '' if witness is None else ';'.join(str(l) for l,e in witness[3])))
            if maximum>previous_max:
                print('New record',f,maximum,witness[:4],flush=True)
                previous_max=maximum
            if f in examples:
                primes=examples[f]
                for pattern,extra,count,orientations in squarefree_distribution(f,primes,cat):
                    dist_writer.writerow((f,prod(primes),';'.join(map(str,primes)),';'.join(map(str,pattern)),
                                          3*extra,count,';'.join(map(str,orientations))))
            orbit_file.flush()
            summary_file.flush()
            dist_file.flush()


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--limit',type=int,default=101)
    main(parser.parse_args().limit)
