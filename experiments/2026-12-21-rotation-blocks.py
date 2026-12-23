"""Minimal closing chains of at most twelve equal unit steps.

Construction from the rotation-substitution lemma, averaging regular polygons,
and the geometric hexagon compression proof. No classification table is an input.
The optional legacy comparison runs the earlier small hexagon check and compares
with the previously used catalogue.
"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product

from cla.relations import R, canon, minimal_relations, subtract


def hexagon_certificate():
    # Formal sums in two adjacent directions. The relation for the other
    # directions follows by the equilateral triangle construction.
    directions = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
    def resultant(steps):
        return tuple(sum(p[i] for p in steps) for i in (0,1))
    groups = defaultdict(list)
    for length in (2,3,4):
        for steps in combinations_with_replacement(directions,length):
            target = resultant(steps)
            partials = {resultant(subset) for j in range(1,length)
                        for subset in combinations(steps,j)}
            if target != (0,0) and (0,0) not in partials:
                groups[length,target].append(partials)
    # A common proper resultant of all five groups gives a shorter closing
    # chain, one translated copy in each direction of the regular pentagon.
    targets = {target for length,target in groups if length == 2}
    checked = 0
    for lengths in ((2,2,2,2,2),(2,2,2,2,3),(2,2,2,2,4),(2,2,2,3,3)):
        for target in targets:
            for choices in product(*(groups[length,target] for length in lengths)):
                assert set.intersection(*choices), (lengths,target,choices)
                checked += 1
    assert checked == 72
    print(f'Hexagon: {checked} grouped choices; each has a common proper resultant.')


def construct_blocks():
    # For largest prime p, singleton slice => regular p-gon with some unit
    # steps replaced by paths from smaller-prime closing chains. A replacement
    # of weight w consumes w-2 of the remaining total weight.
    blocks = {canon(R(2)),canon(R(3))}
    for p in (5,7,11):
        budget = 12-p
        smaller = sorted(block for block in blocks if 3 <= len(block) <= budget+2)
        new = {canon(R(p))}
        for count in range(1,min(p-1,budget)+1):
            for replacements in combinations_with_replacement(smaller,count):
                if sum(len(block)-2 for block in replacements) <= budget:
                    new.update(subtract(R(p),replacements))
        blocks.update(new)
        print(f'Largest prime {p}: {len(new)} closing-chain shapes')
    return blocks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-legacy", action="store_true")
    args = parser.parse_args()
    shapes = construct_blocks()
    print('Total by weight:',dict(sorted(Counter(map(len,shapes)).items())))
    if args.compare_legacy:
        hexagon_certificate()
        comparison = set().union(*minimal_relations().values())
        assert shapes == comparison
        print(f'All {len(shapes)} shapes coincide with the previous finite catalogue.')
    # Inverse-stable decomposition follows from the two-shift power lemma in
    # the note. Now the existing arc-family generator has independently
    # justified inputs; it merely enumerates rational linear conditions.
    from cla.classify import families, canon_family
    distinct = {canon_family(forms) for _,forms in families((str(i), shape) for i,shape in enumerate(sorted(shapes)))}
    dimensions = Counter(len(key[1]) for key in distinct)
    assert dimensions == {0:89,1:24,2:4,3:1}
    print('Symmetric angular families:',dict(sorted(dimensions.items())))

if __name__ == '__main__':
    main()
