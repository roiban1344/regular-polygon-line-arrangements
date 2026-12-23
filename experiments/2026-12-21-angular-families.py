"""Exact affine arc enumeration from the 118 reflection-stable rotation families.

All angle lifting is integer arithmetic. Feasibility is tested with rational
intervals or rational vertices, without the old floating LP filter.
"""
import argparse
import csv
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm
from pathlib import Path
import pickle
import runpy

from cla.classify import families, canon_family
from cla.ehrhart import flat_from_point_dirs, nonempty_open, param
from cla.pieces import LO, HI, _canon_flat

ROOT = Path(__file__).resolve().parents[1]


def exterior_gaps(x, scale):
    # Return four times the five normalized arc numerators; denominator 4*scale.
    x1,x2,x3,x4,x5,x6 = x
    a = -2*(x1+x4)
    e = 2*(x2+x3)
    c = 2*(x6-x5)
    b = x2-x3-(a+c)//2
    d = x4-x1-(c+e)//2
    return (a,b,c,d,e)


def interior_gaps(x, scale):
    x1,x2,x3,x4,x5,x6 = x
    return (2*(x2+x3),2*(x5+x6)-4*scale,2*(x1+x3),
            2*(x4+x6)-4*scale,2*(x1+x2))


# Exterior bounds are the row minima/maxima of the six linear arc expressions.
EXTERIOR = (exterior_gaps, tuple(LO), tuple(HI), 0)
INTERIOR = (interior_gaps, (-1,-1,-1,0,0,0), (1,1,1,2,2,2), 4)


def lifts(residue, lo, hi, scale):
    period = 2*scale
    return tuple(residue+k*period for k in range((lo-residue)//period+1,
                 (hi-1-residue)//period+1))


def feasible_affine(p, directions, denominator):
    if not directions:
        return min(p)>0 and sum(p)<denominator
    if len(directions)==1:
        v = directions[0]
        lower,upper = [],[]
        for a,b in zip((*p,denominator-sum(p)),(*v,-sum(v))):
            if b>0:
                lower.append(F(-a,b))
            elif b<0:
                upper.append(F(-a,b))
            elif a<=0:
                return False
        return max(lower)<min(upper)
    point = tuple(F(a,denominator) for a in p)
    E = flat_from_point_dirs(point,directions,5)
    return nonempty_open(E,5)


def add_flat(target,p,directions,denominator):
    if feasible_affine(p,directions,denominator):
        point = tuple(F(a,denominator) for a in p)
        target.add(_canon_flat(point,directions))


def fixed_candidates(forms, configs, targets):
    scale = lcm(2,*(c.denominator for _,c in forms))
    half = scale//2
    choices = [{(half+int(c*scale))%(2*scale),(half-int(c*scale))%(2*scale)}
               for _,c in forms]
    # First choose the signs, then the unique permutations of the multiset.
    residues = {tuple(sorted(values)) for values in product(*choices)}
    for config,target in zip(configs,targets):
        convert,low,high,total = config
        slots = [{r:lifts(r,lo*scale,hi*scale,scale) for row in residues for r in row}
                 for lo,hi in zip(low,high)]
        for row in residues:
            for order in set(permutations(row)):
                values = [slot[r] for slot,r in zip(slots,order)]
                if not all(values):
                    continue
                last = set(values[5])
                for first in product(*values[:5]):
                    x6 = total*scale-sum(first)
                    if x6 not in last:
                        continue
                    p = convert((*first,x6),scale)
                    if min(p)>0 and sum(p)<4*scale:
                        target.add(((),tuple(F(a,4*scale) for a in p)))


def parameter_keys(forms,scale):
    fs = [(b,int(c*scale)) for b,c in forms]
    half=scale//2
    keys=set()
    for order in set(permutations(fs)):
        for signs in product((1,-1),repeat=6):
            first={}
            constants,coefficients=[],[]
            for i,((b,c),sign) in enumerate(zip(order,signs)):
                if b is None:
                    constants.append((half+sign*c)%(2*scale))
                    coefficients.append(None)
                elif b not in first:
                    first[b]=(len(first),sign,c)
                    constants.append(0)
                    coefficients.append((first[b][0],1))
                else:
                    j,s0,c0=first[b]
                    sg=sign*s0
                    constants.append((half-sg*half+sign*(c-c0))%(2*scale))
                    coefficients.append((j,sg))
            keys.add((tuple(constants),tuple(coefficients)))
    return keys


def param_candidates(forms,configs,targets):
    scale=lcm(2,*(c.denominator for _,c in forms))
    keys=parameter_keys(forms,scale)
    for config,target in zip(configs,targets):
        convert,low,high,total=config
        for constants,coefficients in keys:
            first={}
            choices=[]
            for i,coef in enumerate(coefficients):
                if coef is None:
                    choices.append(lifts(constants[i],low[i]*scale,high[i]*scale,scale))
                else:
                    b,sg=coef
                    if b not in first:
                        first[b]=i
                        choices.append((0,))
                    else:
                        j=first[b]
                        lo=(low[i]-max(sg*low[j],sg*high[j]))*scale
                        hi=(high[i]-min(sg*low[j],sg*high[j]))*scale
                        choices.append(lifts(constants[i],lo,hi,scale))
            if not all(choices):
                continue
            vs=[tuple(coef[1] if coef is not None and coef[0]==b else 0
                      for coef in coefficients) for b in range(len(first))]
            sums=list(map(sum,vs))
            pivot=next((i for i,s in enumerate(sums) if s),None)
            if pivot is not None:
                common=abs(sums[pivot]);sign=1 if sums[pivot]>0 else -1
                directions=[tuple(common*a-sign*sums[i]*pv for a,pv in zip(v,vs[pivot]))
                            for i,v in enumerate(vs) if i!=pivot]
            else:
                common=1
                directions=vs
            gaps_dirs=[convert(v,0) for v in directions]
            for x in product(*choices):
                difference=sum(x)-total*scale
                if pivot is None:
                    if difference:
                        continue
                    point=x
                else:
                    point=tuple(common*a-sign*difference*pv for a,pv in zip(x,vs[pivot]))
                denom=4*scale*common
                p=convert(point,scale*common)
                add_flat(target,p,gaps_dirs,denom)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extensions", action="store_true",
                        help="Recompute exterior four- through eight-chord families")
    parser.add_argument("--derive", type=Path,
                        help="Generate both multi-chord catalogues from the angle families")
    parser.add_argument("--compare", action="store_true",
                        help="Compare with the historical candidate catalogues")
    args = parser.parse_args()
    generator=runpy.run_path(str(ROOT/"experiments/2026-12-21-rotation-blocks.py"))
    blocks=generator["construct_blocks"]()
    relations=[(str(i),shape) for i,shape in enumerate(sorted(blocks))]
    unique={canon_family(forms):forms for _,forms in families(relations)}
    configs=(INTERIOR,EXTERIOR)
    targets=(set(),set())
    for i,forms in enumerate(unique.values()):
        if all(b is None for b,_ in forms):
            fixed_candidates(forms,configs,targets)
        else:
            param_candidates(forms,configs,targets)
        if i%20==0:
            print('Families processed:',i+1,'arc flats:',*(len(x) for x in targets),flush=True)
    inner,outer=targets
    print('Interior:',Counter(len(d) for d,p in inner),flush=True)
    print('Exterior:',Counter(len(d) for d,p in outer),flush=True)
    if args.derive:
        derive_catalogues(inner,outer,args.derive)
    if args.derive and not args.compare:
        return
    # Old exterior tables include parameter-pinned points and fixed-family points.
    with (ROOT/'data/pieces3.pkl').open('rb') as f:
        old_flats,old_points=pickle.load(f)
    old=set(old_flats)|{((),p) for p in old_points}
    assert outer==old, (len(outer-old),len(old-outer))
    print('Exterior: exact equality with the previous arc catalogue.',flush=True)
    # For the interior, compare containment in the previously proposed trivial,
    # one-parameter, and sporadic families (whose geometry is proved in note 1).
    direct=runpy.run_path(str(ROOT/'experiments/2026-12-20-pr-direct.py'))
    candidates=direct['trivial_flats']() | direct['infinite_families']() | direct['sporadic_flats']()
    # Integer-valued equations permit fast exact point/line containment tests.
    by_dimension=defaultdict_list(candidates)
    counts=Counter()
    for dirs,p in inner:
        E=flat_from_point_dirs(p,dirs,5)
        if E in candidates:
            counts[len(dirs)]+=1
            continue
        assert any(contains_flat(W,p,dirs) for dim,Ws in by_dimension.items()
                   if dim>len(dirs) for W in Ws),(dirs,p)
        counts[len(dirs)]+=1
    print('Interior: every exact arc family is contained in the prior candidate families.',counts,flush=True)
    exact_inner={flat_from_point_dirs(p,dirs,5) for dirs,p in inner}
    reverse=defaultdict_list(exact_inner)
    missing=Counter()
    for E in candidates-exact_inner:
        if not nonempty_open(E,5):
            continue
        p,dirs,_,_=param(E,5)
        assert any(contains_flat(W,p,dirs) for dim,Ws in reverse.items()
                   if dim>len(dirs) for W in Ws), E
        missing[len(dirs)]+=1
    print('Interior: reverse containment also holds.',dict(missing),flush=True)
    if args.extensions:
        check_extensions(outer)


def derive_catalogues(inner,outer,output):
    """Reconstruct both catalogues without ingesting the prior classification."""
    output.mkdir(parents=True,exist_ok=True)
    direct=runpy.run_path(str(ROOT/'experiments/2026-12-20-pr-direct.py'))
    # Drop pieces contained in larger pieces and all wholly central pieces.
    all_inner={flat_from_point_dirs(p,dirs,5):(p,dirs) for dirs,p in inner}
    all_outer = {flat_from_point_dirs(p,dirs,5) for dirs,p in outer}
    # Retain the pre-trimming triples in a portable exact representation as well.
    with (output/'raw-triples.csv').open('w',encoding='utf-8',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(('side','id','dimension','rref'))
        for side, flats in (('interior',all_inner),('exterior',all_outer)):
            for i,E in enumerate(sorted(flats),1):
                writer.writerow((side,i,5-len(E),';'.join(','.join(map(str,row)) for row in E)))
    higher=defaultdict_list(all_inner)
    triples=set()
    for E,(p,dirs) in all_inner.items():
        if direct['is_centre'](E,3):
            continue
        if not any(contains_flat(W,p,dirs) for dim,Ws in higher.items()
                   if dim>len(dirs) for W in Ws):
            triples.add(E)
    inside={3:triples}
    print('Derived interior triples:',Counter(5-len(E) for E in triples),flush=True)
    for j in range(4,9):
        inside[j]=direct['next_pieces'](inside[j-1],j,triples)
        print('Derived interior',j,Counter(2*j-1-len(E) for E in inside[j]),flush=True)
    assert not inside[8]
    with (output/'interior.pkl').open('wb') as f:
        pickle.dump(inside,f)
    from cla.jlists import next_pieces
    triples=list(all_outer)
    outside={3:triples}
    for j in range(4,9):
        outside[j]=next_pieces(outside[j-1],j,triples)
        print('Derived exterior',j,Counter(2*j-1-len(E) for E in outside[j]),flush=True)
    assert not outside[8]
    with (output/'exterior.pkl').open('wb') as f:
        pickle.dump(outside,f)


def check_extensions(outer):
    from cla.jlists import next_pieces
    with (ROOT/'data/jpieces.pkl').open('rb') as f:
        catalogue = pickle.load(f)
    triples = list({flat_from_point_dirs(p,dirs,5) for dirs,p in outer})
    assert set(triples)==set(catalogue[3])
    previous = triples
    for j in range(4,9):
        current = next_pieces(previous,j,triples)
        assert set(current)==set(catalogue[j]), j
        print(f'Exterior {j}-chord extensions: exact equality ({len(current)} arc pieces).',flush=True)
        previous = current


def defaultdict_list(candidates):
    result={}
    for E in candidates:
        dim=5-len(E)
        if dim==0:
            continue
        rows=[]
        for row in E:
            scale=lcm(*(a.denominator for a in row))
            rows.append(tuple(int(a*scale) for a in row))
        result.setdefault(dim,[]).append(rows)
    return result


def contains_flat(rows,p,dirs):
    # All directional derivatives and the base point must satisfy the equations.
    for row in rows:
        if sum(a*b for a,b in zip(row[:-1],p) if a)!=row[-1]:
            return False
        if any(sum(a*b for a,b in zip(row[:-1],v) if a)!=0 for v in dirs):
            return False
    return True

if __name__=='__main__':
    main()
