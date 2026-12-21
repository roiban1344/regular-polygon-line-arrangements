"""Exact consequences of the root-orbit and regular-polytope catalogues.

The mixed unit-normalized B3 root configuration is independently enumerated
in Q(sqrt(2)); the other checks use the existing exact orbit records.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations, product
from math import comb
from pathlib import Path
import csv
import runpy

ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / 'data'
HERE = Path(__file__).resolve().parent
F = Fraction


def sign(a, b, radicand):
    if not a:
        return (b > 0) - (b < 0)
    if not b or (a > 0) == (b > 0):
        return (a > 0) - (a < 0)
    c = a*a - radicand*b*b
    result = (c > 0) - (c < 0)
    return result if a > 0 else -result


@dataclass(frozen=True)
class Q2:
    a: F = F(0)
    b: F = F(0)

    def __add__(self, other):
        return Q2(self.a+other.a, self.b+other.b)

    def __neg__(self):
        return Q2(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return Q2(self.a*other.a+2*self.b*other.b,
                  self.a*other.b+self.b*other.a)

    def __truediv__(self, other):
        numerator = self * Q2(other.a, -other.b)
        norm = other.a*other.a-2*other.b*other.b
        return Q2(numerator.a/norm, numerator.b/norm)

    def __bool__(self):
        return bool(self.a or self.b)


ZERO, ONE, TWO = Q2(), Q2(F(1)), Q2(F(2))
SQRT2 = Q2(b=F(1))


def vector_add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def vector_sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def scale(x, t):
    return tuple(a*t for a in x)


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), ZERO)


def cross(x, y):
    return tuple(x[i]*y[j]-x[j]*y[i] for i, j in [(1, 2), (2, 0), (0, 1)])


def intersect(a, b, c, d):
    v, w, diff = vector_sub(b, a), vector_sub(d, c), vector_sub(c, a)
    n = cross(v, w)
    if not any(n) or dot(diff, n):
        return None
    k = next(i for i, x in enumerate(n) if x)
    t = cross(diff, w)[k] / n[k]
    s = cross(diff, v)[k] / n[k]
    point = vector_add(a, scale(v, t))
    assert point == vector_add(c, scale(w, s))
    return point


def normalized_b3():
    # Use common squared radius 2 to avoid denominators in the vertex list.
    vertices = []
    for i in range(3):
        for s in (ONE, -ONE):
            vertices.append(tuple(s*SQRT2 if i == j else ZERO for j in range(3)))
    for i, j in combinations(range(3), 2):
        for s, t in product((ONE, -ONE), repeat=2):
            vertices.append(tuple(s if k == i else t if k == j else ZERO for k in range(3)))
    assert len(set(vertices)) == 18 and all(dot(v, v) == TWO for v in vertices)
    incidents = defaultdict(set)
    pair_count = 0
    for i, j, k, l in combinations(range(18), 4):
        for first, second in [((i, j), (k, l)), ((i, k), (j, l)), ((i, l), (j, k))]:
            p = intersect(*(vertices[x] for x in (*first, *second)))
            if p is not None:
                incidents[p].update((first, second))
                pair_count += 1
    # Recover every incident line independently using the second spherical endpoint.
    labels = {v: i for i, v in enumerate(vertices)}
    counts = Counter()
    for p, lines in incidents.items():
        q = dot(p, p)
        assert q != TWO and p not in labels
        recovered = set()
        for i, a in enumerate(vertices):
            direction = vector_sub(a, p)
            b = vector_add(p, scale(direction, (q-TWO)/dot(direction, direction)))
            if b in labels and b != a:
                recovered.add(tuple(sorted((i, labels[b]))))
        assert recovered == lines
        normalized = q/TWO
        counts[(normalized.a, normalized.b, len(lines))] += 1
    assert pair_count == sum(comb(len(lines), 2) for lines in incidents.values())
    return counts, len(incidents), pair_count


def read(name):
    with (DATA/name).open() as stream:
        return list(csv.DictReader(stream))


def radius(row):
    return F(row['squared_radius_a']), F(row['squared_radius_b'])


def compare_q5(x, y):
    return sign(x[0]-y[0], x[1]-y[1], 5)


def location(row):
    if 'location' in row:
        return {'face': 'boundary'}.get(row['location'], row['location'])
    # Sphere-inside points may be on a face of a dodecahedron. There is a
    # single face-interior orbit: 60 double points at the inner golden radius.
    if row['inside_sphere'] == '0':
        return 'outside'
    if row['solid'] == 'dodecahedron' and radius(row) == (F(11, 3), F(-4, 3)):
        return 'boundary'
    return 'interior'


def aggregate():
    rows = read('coxeter-intersection-orbits.csv') + read('120-cell-intersection-orbits.csv') + read('rational-4-polytope-intersection-orbits.csv')
    by_solid = defaultdict(list)
    for row in rows:
        by_solid[row['solid']].append(row)
        assert bool(int(row['inside_sphere'])) == (compare_q5(radius(row), (F(1), F(0))) < 0)
    spectra = {name: {radius(r) for r in records} for name, records in by_solid.items()}
    h4 = spectra['600-cell']
    h3 = {radius(r) for r in read('h3-root-intersection-orbits.csv')}
    ade = {(F(x), F(0)) for x in ('0', '1/4', '1/3', '1/2', '3', '7')}
    assert len(h4) == 43 and h3 <= h4 and ade <= h4
    assert spectra['600-cell'] <= spectra['120-cell'] and spectra['24-cell'] <= spectra['120-cell']
    exceptions = {q for name in ('120-cell', 'dodecahedron', 'icosahedron') for q in spectra[name]
                  if q[1] or not 0 <= q[0] < 1}
    assert len(exceptions) == 428
    assert max(exceptions, key=cmp_to_key(compare_q5)) == (F(88), F(39))
    summary = []
    for name in ('icosahedron', 'dodecahedron', '24-cell', '600-cell', '120-cell'):
        records = by_solid[name]
        noncentral = [r for r in records if any(radius(r))]
        entry = [name, len(spectra[name])]
        for where in ('interior', 'boundary', 'outside'):
            for field in ('line_multiplicity', 'diagonal_multiplicity'):
                entry.append(max((int(r[field]) for r in noncentral
                                  if location(r)==where and int(r[field])>=2), default=0))
        largest = max(spectra[name], key=cmp_to_key(compare_q5))
        largest_diag = max((radius(r) for r in records if int(r['diagonal_multiplicity'])>=2), key=cmp_to_key(compare_q5))
        entry.extend((*largest, *largest_diag))
        summary.append(entry)
    assert max(row[2] for row in summary) == 35
    assert max(row[6] for row in summary) == 33
    assert max(row[7] for row in summary) == 29
    assert max(row[4] for row in summary) == 10
    assert max(((F(row[10]), F(row[11])) for row in summary), key=cmp_to_key(compare_q5)) == (F(88), F(39))
    cells120 = by_solid['120-cell']
    assert any(location(r) == 'interior' and radius(r) == (F(1,2), F(0))
               and int(r['line_multiplicity']) == 35 for r in cells120)
    assert any(location(r) == 'outside' and radius(r) == (F(3,2), F(1,2))
               and int(r['line_multiplicity']) == 33 and int(r['diagonal_multiplicity']) == 29
               for r in cells120)
    assert any(radius(r) == (F(88), F(39)) and int(r['diagonal_multiplicity']) >= 2
               for r in cells120)
    # Boundary strata for every exceptional solid: add the interior counts
    # of each proper face of dimension >= 2, including polygonal faces.
    expected = {
        'icosahedron': Counter(), 'dodecahedron': Counter({2: 12*5}),
        '24-cell': Counter({3: 24}), '600-cell': Counter(),
        '120-cell': Counter({2: 120*90+720*5, 3:120*60, 5:120*12, 10:120}),
    }
    for name, counts in expected.items():
        actual = Counter()
        for r in by_solid[name]:
            if location(r) == 'boundary':
                actual[int(r['line_multiplicity'])] += int(r['orbit_size'])
                assert r['line_multiplicity'] == r['diagonal_multiplicity']
        assert counts == actual, (name, counts, actual)
    print('H4 radius set: 43; H3 and all normalized ADE radii included')
    print('Regular-polytope exceptional squared radii outside Q intersect [0,1): 428')
    print('Maximum regular-polytope squared radius: 88 + 39 sqrt(5)')
    print('Noncentral interior max 35; exterior max 33 (diagonal: 29)')
    print('Boundary distributions agree for all five exceptional solids')
    sides = Counter('inside' if compare_q5(q,(F(1),F(0)))<0 else 'outside' for q in exceptions)
    assert sides == Counter({'inside': 200, 'outside': 228})
    print('Exceptional radii by side of sphere:', sides)
    headers = ['solid','distinct_radii','interior_max','interior_diagonal_max','boundary_max','boundary_diagonal_max','exterior_max','exterior_diagonal_max','max_radius_squared_a','max_radius_squared_b','max_diag_radius_squared_a','max_diag_radius_squared_b']
    exceptional_rows = [(a,b, ';'.join(name for name in ('icosahedron','dodecahedron','120-cell') if (a,b) in spectra[name]))
                        for a,b in sorted(exceptions, key=cmp_to_key(compare_q5))]
    return headers, summary, h4, exceptional_rows


def icosahedron_example():
    """The twelve pentagons explain the 20 triple points and their conjugates."""
    g = runpy.run_path(str(ROOT/'verify/platonic_diagonal_intersections.py'))
    Q, zero, phi = g['field'], g['ZERO'], g['PHI']
    dot, sub, add, scale, cross = (g[k] for k in ('dot','sub','add','scale','cross'))
    vertices = g['vertices']()['icosahedron']
    R = dot(vertices[0],vertices[0])
    edges = {ij for ij in combinations(range(12),2) if dot(vertices[ij[0]],vertices[ij[1]]) == phi}
    faces = [face for face in combinations(range(12),3) if all(ij in edges for ij in combinations(face,2))]
    assert len(edges)==30 and len(faces)==20
    assert all(any(ij in edges for ij in combinations(quad,2)) for quad in combinations(range(12),4))
    pentagons = {frozenset(j for j,b in enumerate(vertices) if dot(a,b)==phi) for a in vertices}
    assert len(pentagons)==12 and all(len(face)==5 for face in pentagons)
    i,j = min(edges)
    planes = defaultdict(set)
    for k,c in enumerate(vertices):
        if k in (i,j): continue
        normal = cross(sub(vertices[j],vertices[i]),sub(c,vertices[i]))
        first = next(x for x in normal if x)
        planes[tuple(x/first for x in normal)].add(k)
    assert sorted(map(len,planes.values()))==[1,1,2,3,3]
    for group in planes.values():
        if len(group)==3: assert frozenset(group|{i,j}) in pentagons
        if len(group)==2: assert all(scale(vertices[x],Q(-1)) in [vertices[k] for k in group] for x in (i,j))
    labels = {v:i for i,v in enumerate(vertices)}

    def secants(p):
        result = set()
        q = dot(p,p)
        for i,a in enumerate(vertices):
            ray = sub(a,p)
            b = add(p,scale(ray,(q-R)/dot(ray,ray)))
            if b in labels and b != a:
                result.add(tuple(sorted((i,labels[b]))))
        return sorted(result)

    def conjugate(p):
        return tuple(phi*p[i].conjugate() for i in (0,2,1))

    assert set(map(conjugate,vertices))==set(vertices)
    inside, outside = set(), set()
    for f in faces:
        p = scale(add(add(vertices[f[0]],vertices[f[1]]),vertices[f[2]]),phi/(R+Q(2)*phi))
        p_out = conjugate(p)
        assert dot(p,p)/R == g['Quadratic'](F(3),F(-6,5))
        assert dot(p_out,p_out)/R == g['Quadratic'](F(3),F(6,5))
        chords = secants(p)
        conjugate_chords = secants(p_out)
        assert len(chords)==len(conjugate_chords)==3
        assert not any(chord in edges for chord in chords) and all(chord in edges for chord in conjugate_chords)
        inside.add(p)
        outside.add(p_out)
    assert len(inside)==len(outside)==20
    # Explicit centers and lines for the geometry figure.
    p = min(inside,key=lambda pt:tuple((v.a,v.b) for v in pt))
    pairs = [(p,secants(p)),(conjugate(p),secants(conjugate(p)))]
    print('Icosahedron: 12 pentagons, 20 interior and 20 exterior triple points; the latter use edges')
    return vertices, edges, pairs


def coxeter_24cell():
    """Check the two rational 12-gon lifts inside the 24-cell."""
    roots = [(F(0), F(1), F(-1), F(0)), (F(0), F(0), F(1), F(-1)),
             (F(0), F(0), F(0), F(1)), (F(1,2), F(-1,2), F(-1,2), F(-1,2))]
    vertices = {tuple(F(s) if k == i else F(t) if k == j else F(0) for k in range(4))
                for i,j in combinations(range(4),2) for s,t in product((-1,1), repeat=2)}

    def coxeter(v):
        for root in roots:
            coefficient = 2*sum(a*b for a,b in zip(v,root))/sum(a*a for a in root)
            v = vector_sub(v, scale(root, coefficient))
        return v

    def meet(a,b,c,d):
        v,w,z = vector_sub(b,a), vector_sub(d,c), vector_sub(c,a)
        for i,j in combinations(range(4),2):
            det = v[i]*w[j]-v[j]*w[i]
            if det:
                t = (z[i]*w[j]-z[j]*w[i])/det
                s = (z[i]*v[j]-z[j]*v[i])/det
                point = vector_add(a,scale(v,t))
                return point if point == vector_add(c,scale(w,s)) else None
        return None

    unseen = set(vertices)
    sizes = []
    while unseen:
        start = min(unseen)
        orbit = [start]
        for _ in range(11):
            orbit.append(coxeter(orbit[-1]))
        assert len(set(orbit)) == 12 and coxeter(orbit[-1]) == start
        assert set(orbit) <= unseen
        unseen.difference_update(orbit)
        incidence = defaultdict(set)
        for i,j,k,l in combinations(range(12),4):
            for first,second in [((i,j),(k,l)), ((i,k),(j,l)), ((i,l),(j,k))]:
                p = meet(*(orbit[index] for index in (*first,*second)))
                if p is not None:
                    incidence[p].update((first,second))
        counts = Counter((sum(a*a for a in p)<2,len(lines)) for p,lines in incidence.items())
        assert counts == Counter({(True,2):24,(True,6):1,(False,2):36}), counts
        sizes.append(len(orbit))
    assert sizes == [12,12]
    print('24-cell: two 12-vertex Coxeter orbits; each has 25 segment and 36 exterior intersections')


def extremal_120_slices():
    """Decompose the extremal 120-cell intersections into central sections."""
    model = runpy.run_path(str(ROOT/'verify/120_cell_intersections.py'))
    cox = model['coxeter']
    Q, zero = model['Q'], model['ZERO']
    dot, add, sub, scale = (model[k] for k in ('dot', 'add', 'sub', 'scale'))
    simples = cox.h4_simples()
    vertex = cox.fundamental_ray(simples, 0)
    vertices = model['point_orbit'](vertex, simples)
    radius = dot(vertex, vertex)
    assert len(vertices) == 600 and all(dot(v,v) == radius for v in vertices)
    edge_dot = cox.maximum(dot(vertex,v) for v in vertices if v != vertex)

    def hexagon(vertices):
        # In a circle the relation <a,b>/R^2=1/2 is rotation by +/-60 degrees.
        first = next(iter(vertices))
        component, frontier = {first}, [first]
        while frontier:
            a = frontier.pop()
            for b in vertices-component:
                if dot(a,b) == radius/Q(2):
                    component.add(b)
                    frontier.append(b)
        assert len(component) == 6
        return component

    expected = {
        35: (1, {('decagon',2,2):12, ('two hexagons',2,2):4}),
        183: (0, {('square',1,1):15, ('two hexagons',2,2):10}),
        422: (1, {('decagon',2,2):12, ('two hexagons',2,1):4}),
    }
    rows = []
    for row in read('120-cell-intersection-orbits.csv'):
        orbit = int(row['orbit_id'])
        if orbit not in expected:
            continue
        point = tuple(type(zero)(*map(F,entry.split(','))) for entry in row['representative'].split(';'))
        norm = dot(point,point)
        q = F(row['squared_radius_a']), F(row['squared_radius_b'])
        assert norm/radius == type(zero)(*q)
        sections = defaultdict(set)
        for a in vertices:
            projected = sub(scale(a,norm),scale(point,dot(point,a)))
            first = next((z for z in projected if z),None)
            key = tuple(z/first for z in projected) if first else None
            sections[key].add(a)
        axial = sections.pop(None,set())
        assert len(axial) in (0,2)
        axis_lines = len(axial)//2
        if axial:
            a,b = axial
            assert dot(a,b) == -radius and dot(a,b) != edge_dot
        counts = Counter()
        for section in sections.values():
            # Recover the nonaxial secants directly in the section.
            lines = set()
            for a in section:
                direction = sub(a,point)
                b = add(point,scale(direction,(norm-radius)/dot(direction,direction)))
                if b != a and b in section:
                    lines.add(frozenset((a,b)))
            if not lines:
                continue
            diagonal_lines = sum(dot(*line) != edge_dot for line in lines)
            section |= axial
            closest = cox.maximum(dot(a,b) for a,b in combinations(section,2))
            regular = all(sum(dot(a,b) == closest for b in section if a != b) == 2 for a in section)
            if regular:
                kind = {4:'square',10:'decagon'}[len(section)]
            else:
                assert len(section) == 12
                first_hexagon = hexagon(section)
                second_hexagon = hexagon(section-first_hexagon)
                assert first_hexagon | second_hexagon == section
                assert any(dot(a,b) == radius/Q(4) for a in first_hexagon for b in second_hexagon)
                assert all(len(line & first_hexagon) == 1 for line in lines)
                kind = 'two hexagons'
            counts[kind,len(lines),diagonal_lines] += 1
        assert (axis_lines,counts) == (expected[orbit][0],Counter(expected[orbit][1]))
        assert axis_lines+sum(m*k for (_,m,_),k in counts.items()) == int(row['line_multiplicity'])
        assert axis_lines+sum(d*k for (_,_,d),k in counts.items()) == int(row['diagonal_multiplicity'])
        for (kind,m,d),count in sorted(counts.items()):
            rows.append((orbit,*q,axis_lines,kind,count,m,d))
        print(f'120-cell orbit {orbit}: axis {axis_lines}, central sections {dict(counts)}')
    assert {r[0] for r in rows} == set(expected)
    return rows


def polygon_multiplicities():
    """Compare ordinary and field-restricted polygons with the lifts."""
    ordinary = Counter()
    for row in read('polygon-12-30-mixed-density.csv'):
        n,units,inside,m,points = map(int,row.values())
        if n not in (12,30):
            continue
        # Each density class is Galois-invariant, so its inside proportion is exact.
        ordinary[n,1,m] += F(points*inside,units)
        ordinary[n,0,m] += F(points*(units-inside),units)
    formula = runpy.run_path(str(ROOT/'verify/all_polygon_counts.py'))
    for n in (12,30):
        assert all(v.denominator == 1 for (p,i,m),v in ordinary.items() if p == n)
        assert sum(v for (p,i,m),v in ordinary.items() if p == n and i) == formula['I_PR'](n)
        assert all(ordinary[n,0,m] == formula['x_k'](n,m) for m in range(2,8))
    restricted = { (int(r['polygon']),r['coefficient_field'],int(r['inside']),int(r['multiplicity'])):int(r['points'])
                   for r in read('cyclotomic-parameter-counts.csv') if int(r['polygon']) in (12,30) }
    cases = [(12,'Q',25,36,2),(30,'Q',61,90,2),(30,'Q(sqrt(5))',661,1110,3)]
    for n,K,I,X,max_noncentral in cases:
        counts = {(i,m):v for (p,k,i,m),v in restricted.items() if (p,k) == (n,K)}
        assert sum(v for (i,m),v in counts.items() if i) == I
        assert sum(v for (i,m),v in counts.items() if not i) == X
        assert counts[1,n//2] == 1
        assert max(m for (i,m),v in counts.items() if (i,m) != (1,n//2)) == max_noncentral
    assert ordinary[12,1,4] == ordinary[12,0,4] == 12
    assert ordinary[30,1,7] == ordinary[30,0,7] == 30
    assert restricted[30,'Q(sqrt(5))',1,3] == restricted[30,'Q(sqrt(5))',0,3] == 60
    print('Polygon-lift comparison: ordinary 12-gon has 301/588 points (max noncentral 4);'
          ' ordinary 30-gon has 16801/34830 (max 7); coefficient-field lifts have max 2 or 3')


def check_csv(path, header, rows, write):
    if write:
        with path.open('w', newline='') as stream:
            writer = csv.writer(stream, lineterminator='\n')
            writer.writerow(header)
            writer.writerows(rows)
    else:
        with path.open() as stream:
            saved = list(csv.reader(stream))
        assert saved == [header, *[list(map(str, row)) for row in rows]], path


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate the paper certificate tables')
    args = parser.parse_args()
    counts, points, pairs = normalized_b3()
    b3_radii = {(a,b) for a,b,m in counts}
    print(f'Normalized B3: {points} points, {pairs} intersecting line pairs, {len(b3_radii)} radii')
    print('B3 normalized radial extremes:', min(b3_radii,key=cmp_to_key(lambda x,y:sign(x[0]-y[0],x[1]-y[1],2))), max(b3_radii,key=cmp_to_key(lambda x,y:sign(x[0]-y[0],x[1]-y[1],2))))
    print('B3 multiplicity totals:', sorted(Counter({m:sum(v for (a,b,k),v in counts.items() if k==m) for _,_,m in counts}).items()))
    check_csv(HERE/'normalized-b3-radii.csv', ['radius_squared_a','radius_squared_b_sqrt2','multiplicity','points'], [(*k,v) for k,v in sorted(counts.items())], args.write)
    headers, rows, h4, exceptions = aggregate()
    common = {a for a,b in b3_radii if not b} & {a for a,b in h4 if not b}
    print('Common rational radii of normalized B3 and H4:', sorted(common))
    print('Union of the two exact radius sets:', len(b3_radii)+len(h4)-len(common))
    check_csv(HERE/'regular-scope-summary.csv',headers,rows,args.write)
    check_csv(HERE/'regular-exceptional-radii.csv', ['radius_squared_a','radius_squared_b_sqrt5','solids'], exceptions,args.write)
    roots = {(a,b,2 if b else 0) for a,b in b3_radii}|{(a,b,5 if b else 0) for a,b in h4}
    assert len(roots)==53
    check_csv(HERE/'normalized-root-radii.csv', ['radius_squared_a','radius_squared_b','radicand'], sorted(roots), args.write)
    icosahedron_example()
    coxeter_24cell()
    sections = extremal_120_slices()
    check_csv(HERE/'120-cell-extremal-sections.csv',
              ['orbit_id','radius_squared_a','radius_squared_b_sqrt5','axis_lines','section',
               'number_of_sections','nonaxial_lines_per_section','nonaxial_diagonals_per_section'],
              sections,args.write)
    polygon_multiplicities()


if __name__ == '__main__':
    main()
