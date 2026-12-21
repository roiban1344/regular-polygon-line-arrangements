#!/usr/bin/env python3
"""Coxeter chamber representatives of intersections of spherical vertex joins.

The 600-cell calculation uses only rank <= 3 parabolic root subsystems.
Local chord pairs are reduced by the action of the subsystem's reflection
group; stabilizer orders then give global multiplicities of point orbits.
"""
import argparse
import csv
import importlib.util
import sys
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path

source = Path(__file__).with_name("platonic_diagonal_intersections.py")
spec = importlib.util.spec_from_file_location("platonic_field", source)
geometry = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = geometry
spec.loader.exec_module(geometry)

Q, ZERO, ONE, PHI = geometry.field, geometry.ZERO, geometry.ONE, geometry.PHI
vector, scale, dot, add, sub = (
    geometry.vector, geometry.scale, geometry.dot, geometry.add, geometry.sub
)


def coordinate_key(p):
    return tuple((x.a, x.b) for x in p)


def parity(p):
    return sum(p[i] > p[j] for i, j in combinations(range(len(p)), 2)) % 2


def h4_roots():
    roots = {
        vector(sign * 2 if i == j else 0 for i in range(4))
        for j in range(4) for sign in (-1, 1)
    }
    roots.update(vector(v) for v in product((-1, 1), repeat=4))
    for perm in permutations(range(4)):
        if parity(perm):
            continue
        for signs in product((-1, 1), repeat=3):
            v = vector((0, signs[0], signs[1] * PHI, signs[2] * (PHI - 1)))
            roots.add(tuple(v[i] for i in perm))
    assert len(roots) == 120 and all(dot(root, root) == Q(4) for root in roots)
    return sorted(roots, key=coordinate_key)


def h4_simples():
    return [
        vector((2, 0, 0, 0)),
        vector((-PHI, -1, PHI - 1, 0)),
        vector((0, PHI, ONE - PHI, -1)),
        vector((0, 0, 0, 2)),
    ]


def h3_simples():
    # A 5-3 chain in the root system obtained by setting the first coordinate
    # to zero in the H4 coordinate model.
    roots = [r[1:] for r in h4_roots() if not r[0]]
    a = vector((2, 0, 0))
    for b in roots:
        if dot(a, b) != -2 * PHI:
            continue
        for c in roots:
            if not dot(a, c) and dot(b, c) == Q(-2):
                return [a, b, c]
    raise AssertionError("No H3 simple roots")


@lru_cache(maxsize=None)
def reflection_factor(root):
    return Q(2) / dot(root,root)


def reflect(point, root):
    return sub(point, scale(root, dot(point, root)*reflection_factor(root)))


def maximum(values):
    iterator = iter(values)
    answer = next(iterator)
    for value in iterator:
        if (value-answer).sign() > 0:
            answer = value
    return answer


def invariant(vertices, simples):
    points = set(vertices)
    return all(reflect(v, a) in points for v in vertices for a in simples)


def root_subsystem(simples):
    roots = set(simples)
    queue = deque(simples)
    while queue:
        root = queue.popleft()
        for a in simples:
            image = reflect(root, a)
            if image not in roots:
                roots.add(image)
                queue.append(image)
    return sorted(roots, key=coordinate_key)


def chamber(point, simples):
    """The unique representative in the closed fundamental chamber."""
    while True:
        for a in simples:
            if dot(point, a).sign() < 0:
                point = reflect(point, a)
                break
        else:
            return point


def stabilizer_order(indices, labels):
    if not indices:
        return 1
    runs = []
    current = []
    for i in indices:
        if current and i != current[-1] + 1:
            runs.append(current)
            current = []
        current.append(i)
    runs.append(current)
    result = 1
    for run in runs:
        length = len(run)
        if length == 1:
            result *= 2
        elif length == 2:
            result *= 2 * labels[run[0]]
        elif length == 3:
            local_labels = tuple(sorted(labels[i] for i in run[:-1]))
            result *= {(3,3):24, (3,4):48, (3,5):120}[local_labels]
        elif length == 4:
            result *= {(5,3,3):14400, (3,3,4):384, (3,4,3):1152}[labels]
        else:
            raise AssertionError(run)
    return result


def group_permutations(vertices, simples, expected_order):
    index = {v: i for i, v in enumerate(vertices)}
    generators = [
        tuple(index[reflect(v, a)] for v in vertices)
        for a in simples
    ]
    identity = tuple(range(len(vertices)))
    group = {identity}
    queue = deque([identity])
    while queue:
        g = queue.popleft()
        for s in generators:
            image = tuple(s[i] for i in g)
            if image not in group:
                group.add(image)
                queue.append(image)
    assert len(group) == expected_order
    return group


def chord_action(g, chord):
    a, b = chord
    return tuple(sorted((g[a], g[b])))


def chord_orbits(chords, group):
    remaining = set(chords)
    while remaining:
        chord = min(remaining)
        orbit = {chord_action(g, chord) for g in group}
        assert orbit <= remaining
        remaining.difference_update(orbit)
        yield chord, len(orbit)


@lru_cache(maxsize=None)
def solve_pattern(radius, ab, cd, ac, ad, bc, bd):
    """Solve two chord lines using only the six scalar products."""
    vv, ww = 2 * (radius - ab), 2 * (radius - cd)
    vw = bd - bc - ad + ac
    vd, wd = bc - ac - ab + radius, cd - radius - ad + ac
    dd = 2 * (radius - ac)
    determinant = vv * ww - vw * vw
    if not determinant:
        return None
    if determinant * dd != ww * vd * vd + vv * wd * wd - 2 * vw * vd * wd:
        return None
    t = (ww * vd - vw * wd) / determinant
    s = (vw * vd - vv * wd) / determinant
    interior = 0 < t.sign() and 0 < (ONE - t).sign()
    assert interior == (0 < s.sign() and 0 < (ONE - s).sign())
    va, wa = ab - radius, ad - ac
    rank = 2 if determinant * radius == ww * va * va + vv * wa * wa - 2 * vw * va * wa else 3
    return t, s, interior, rank


def local_pairs(vertices, simples, group_order):
    """Ordered chord pair orbits under the given group, weighted exactly."""
    group = group_permutations(vertices, simples, group_order)
    radius = dot(vertices[0], vertices[0])
    gram = [[dot(a, b) for b in vertices] for a in vertices]
    chords = list(combinations(range(len(vertices)), 2))
    points = set()
    counts = Counter()
    tested = 0
    for (a, b), orbit_size in chord_orbits(chords, group):
        stabilizer = [g for g in group if chord_action(g, (a, b)) == (a, b)]
        assert orbit_size * len(stabilizer) == group_order
        disjoint = [c for c in chords if a not in c and b not in c]
        for (c, d), second_size in chord_orbits(disjoint, stabilizer):
            tested += 1
            result = solve_pattern(radius, gram[a][b], gram[c][d], gram[a][c],
                                   gram[a][d], gram[b][c], gram[b][d])
            if result is None:
                continue
            t, s, interior, rank = result
            point = add(vertices[a], scale(sub(vertices[b], vertices[a]), t))
            assert point == add(vertices[c], scale(sub(vertices[d], vertices[c]), s))
            points.add(point)
            counts[rank, interior] += orbit_size * second_size
    assert all(n % 2 == 0 for n in counts.values())
    return points, Counter({k: n // 2 for k, n in counts.items()}), tested


def incident_chords(point, vertices, edge_dot):
    """The other intersection of a vertex line with the circumsphere."""
    radius = dot(vertices[0], vertices[0])
    q = dot(point, point)
    assert q != radius
    vertex_set = set(vertices)
    chords = Counter()
    for a in vertices:
        direction = sub(a, point)
        b = add(point, scale(direction, (q - radius) / dot(direction, direction)))
        if b in vertex_set and b != a:
            chords[dot(a, b)] += 1
    assert all(n % 2 == 0 for n in chords.values())
    chords = Counter({k: n // 2 for k, n in chords.items()})
    return sum(chords.values()), sum(chords.values()) - chords[edge_dot], chords


def serialize(p):
    return ";".join(f"{x.a},{x.b}" for x in p)


def determinant3(rows):
    a, b, c = rows
    return dot(a, geometry.cross(b, c))


def fundamental_ray(simples, omitted):
    rows = [a for i, a in enumerate(simples) if i != omitted]
    normal = tuple((-1)**i * determinant3([r[:i] + r[i+1:] for r in rows])
                   for i in range(4))
    return scale(normal, Q(2) / dot(normal, simples[omitted]))


def root_planes(roots):
    """All sets of roots in planes spanned by two independent roots."""
    gram = [[dot(a,b) for b in roots] for a in roots]
    result = set()
    for a,b in combinations(range(len(roots)),2):
        ab = gram[a][b]
        determinant = Q(16) - ab * ab
        if not determinant:
            continue
        plane = frozenset(c for c in range(len(roots))
                          if Q(4) * determinant ==
                          4 * gram[a][c] * gram[a][c] + 4 * gram[b][c] * gram[b][c]
                          - 2 * ab * gram[a][c] * gram[b][c])
        result.add(plane)
    return result


def orthogonal_roots(plane, vertices):
    a = plane[0]
    b = next(b for b in plane[1:] if dot(a,b)*dot(a,b) != Q(16))
    return [v for v in vertices if not dot(a,v) and not dot(b,v)]


def plane_orbits(planes, group):
    remaining = set(planes)
    while remaining:
        plane = min(remaining, key=lambda p: tuple(sorted(p)))
        orbit = {frozenset(g[i] for i in plane) for g in group}
        assert orbit <= remaining
        remaining.difference_update(orbit)
        yield plane, len(orbit)


def ray_chords(roots, ray):
    """Non-diameter chords meeting the positive ray, grouped by parameter."""
    result = defaultdict(Counter)
    w = dot(ray,ray)
    for a,b in combinations(roots,2):
        ab = dot(a,b)
        if ab == Q(-4):
            continue
        d = sub(b,a)
        dd, wd = dot(d,d), dot(ray,d)
        determinant = w * dd - wd * wd
        if not determinant:
            continue
        t = (dd * dot(a,ray) - wd * dot(a,d)) / determinant
        if t.sign() > 0:
            result[t][ab] += 1
    return result


def h4_ray_catalogue(vertices, simples, edge_dot):
    """Independent classification from the orthogonal duality of root planes."""
    # Verify the duality for every standard rank-two parabolic subsystem.
    for ids in combinations(range(4),2):
        roots = root_subsystem([simples[i] for i in ids])
        assert len(orthogonal_roots(roots, vertices)) == len(roots)

    rank_two = set()
    plane_types = [((0,1),10), ((1,2),6), ((0,2),4)]
    for ids, order in plane_types:
        sub = [simples[i] for i in ids]
        roots = root_subsystem(sub)
        points, _, _ = local_pairs(roots, sub, order)
        for p in points:
            representative = chamber(p, simples)
            if sum(not dot(representative,a) for a in simples) == 2:
                rank_two.add(representative)

    rays = {}
    ray_rows = []
    types = ("A3", "A2+A1", "I2(5)+A1", "H3")
    for omitted, name, order in zip(range(4), types, (24,12,20,120)):
        ray = fundamental_ray(simples, omitted)
        sub = [a for i,a in enumerate(simples) if i != omitted]
        roots = root_subsystem(sub)
        planes = root_planes(roots)
        group = group_permutations(roots, sub, order)
        counts = defaultdict(Counter)
        for ids, size in plane_orbits(planes, group):
            plane = [roots[i] for i in sorted(ids)]
            dual = orthogonal_roots(plane, vertices)
            assert len(dual) == len(plane)
            assert all(not dot(ray,a) for a in plane)
            parameters = ray_chords(dual, ray)
            for t,c in parameters.items():
                for ab,n in c.items():
                    counts[t][ab] += size*n
            ray_rows.append([omitted+1, name, len(dual), size, serialize(ray),
                             sum(not dot(ray,v) for v in dual),
                             ";".join(f"{t.a},{t.b}:{sum(c.values())}" for t,c in
                                      sorted(parameters.items(), key=lambda item: (item[0].a,item[0].b)))])
        on_root_axis = any(dot(v, ray)*dot(v, ray) == 4*dot(ray,ray) for v in vertices)
        points = set()
        for t, chord_types in counts.items():
            p = scale(ray,t)
            if p in vertices:
                continue
            if on_root_axis:
                chord_types[Q(-4)] = 1
            if sum(chord_types.values()) < 2:
                continue
            expected, _, actual = incident_chords(p, vertices, edge_dot)
            assert actual == chord_types and expected >= 2
            points.add(p)
        print("ray", omitted+1, name, "planes", len(planes), "intersection orbits", len(points), flush=True)
        rays.update({p: omitted+1 for p in points})
    print("H4 independent rank-two orbits", len(rank_two), "rank-three orbits", len(rays), flush=True)
    return rank_two | set(rays) | {vector((0,0,0,0))}, ray_rows


def describe(name, points, vertices, simples, labels, group_order, edge_dot):
    known = []
    radius = dot(vertices[0], vertices[0])
    for p in sorted(points, key=coordinate_key):
        fixed = tuple(i for i, a in enumerate(simples) if not dot(p, a))
        order = stabilizer_order(fixed, labels)
        assert group_order % order == 0
        size = group_order // order
        line_count, diagonal_count, chord_types = incident_chords(p, vertices, edge_dot)
        assert line_count >= 2
        q = dot(p, p) / radius
        interior = (q - ONE).sign() < 0
        row = dict(solid=name, representative=serialize(p),
                   stabilizer_nodes=";".join(str(i+1) for i in fixed),
                   stabilizer_order=order, orbit_size=size,
                   rotation_orbits=1 if fixed else 2,
                   inside_sphere=int(interior), squared_radius_a=str(q.a), squared_radius_b=str(q.b),
                   line_multiplicity=line_count, diagonal_multiplicity=diagonal_count,
                   chord_types=";".join(f"{x.a},{x.b}:{n}" for x,n in
                                        sorted(chord_types.items(), key=lambda row: (row[0].a,row[0].b))))
        known.append((p, row))
    return known


def add_conjugate_orbits(name, known, vertices, simples):
    def conjugate(point):
        coordinates = [x.conjugate() for x in point]
        coordinates[-2], coordinates[-1] = coordinates[-1], coordinates[-2]
        return scale(coordinates, PHI) if name == "icosahedron" else tuple(coordinates)

    assert {conjugate(v) for v in vertices} == set(vertices)
    index = {p: row for p, row in known}
    for i, (_, row) in enumerate(known, start=1):
        row["orbit_id"] = i
    radius = dot(vertices[0],vertices[0])
    for p,row in known:
        image = chamber(conjugate(p), simples)
        other = index[image]
        assert other["orbit_size"] == row["orbit_size"]
        assert other["line_multiplicity"] == row["line_multiplicity"]
        assert dot(image,image)/radius == (dot(p,p)/radius).conjugate()
        row["conjugate_orbit_id"] = other["orbit_id"]
        row["sphere_type"] = ("mixed" if row["inside_sphere"] != other["inside_sphere"]
                              else "both_inside" if row["inside_sphere"] else "both_outside")
    assert all(known[r["conjugate_orbit_id"]-1][1]["conjugate_orbit_id"] == r["orbit_id"] for _,r in known)


def h4_catalogue():
    vertices = h4_roots()
    simples = h4_simples()
    assert root_subsystem(simples) == vertices
    assert invariant(vertices, simples)
    # The four maximal standard parabolic subsystems, plus rank-two
    # representatives for the independently weighted chord-pair count.
    subtypes = [
        ("H3", (0,1,2), 120, 30, 60),
        ("A3", (1,2,3), 24, 12, 300),
        ("A2+A1", (0,2,3), 12, 8, 600),
        ("I2(5)+A1", (0,1,3), 20, 12, 360),
        ("I2(5)", (0,1), 10, 10, 72),
        ("A2", (1,2), 6, 6, 200),
        ("A1+A1", (0,2), 4, 4, 450),
    ]
    points = set()
    verification = Counter()
    local_rows = []
    for name, ids, order, root_count, copies in subtypes:
        local_simples = [simples[i] for i in ids]
        roots = root_subsystem(local_simples)
        assert len(roots) == root_count
        local_points, counts, tested = local_pairs(roots, local_simples, order)
        points.update(chamber(p, simples) for p in local_points)
        for (rank, interior), count in counts.items():
            if rank == len(ids):
                verification[interior] += copies * count
            local_rows.append([name, root_count, order, copies, tested, rank, int(interior), count])
        print(name, "root pairs tested", tested, "pair counts", counts, flush=True)
    edge_dot = maximum(dot(vertices[0], v) for v in vertices if v != vertices[0])
    assert all(sum(dot(v,w)==edge_dot for w in vertices)==12 for v in vertices)
    known = describe("600-cell", points, vertices, simples, (5,3,3), 14400, edge_dot)
    independent, ray_rows = h4_ray_catalogue(vertices, simples, edge_dot)
    assert independent == points
    add_conjugate_orbits("600-cell", known, vertices, simples)
    observed = Counter()
    for _, row in known:
        k = row["line_multiplicity"]
        observed[bool(row["inside_sphere"])] += row["orbit_size"] * k * (k-1) // 2
    print("600-cell global pair check", verification, observed, flush=True)
    assert observed == verification
    return known, local_rows, ray_rows


def platonic_catalogue(name):
    vertices = geometry.vertices()[name]
    simples = h3_simples()
    if not invariant(vertices, simples):
        simples = [(x,z,y) for x,y,z in simples]
    assert invariant(vertices, simples)
    local, pair_counts, tested = local_pairs(vertices, simples, 120)
    points = {chamber(p, simples) for p in local}
    edge_dot = maximum(dot(vertices[0], v) for v in vertices if v != vertices[0])
    assert all(sum(dot(v,w)==edge_dot for w in vertices)==(5 if name=="icosahedron" else 3)
               for v in vertices)
    known = describe(name, points, vertices, simples, (5,3), 120, edge_dot)
    add_conjugate_orbits(name, known, vertices, simples)
    observed = Counter()
    for _, row in known:
        k = row["line_multiplicity"]
        observed[bool(row["inside_sphere"])] += row["orbit_size"] * k * (k-1) // 2
    assert observed == Counter({inside: sum(n for (rank, t), n in pair_counts.items() if t == inside)
                                for inside in (True,False)})
    print(name, "pair orbits tested", tested, "chamber orbits", len(known), "pairs", observed, flush=True)
    return known


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--local-output", type=Path, required=True)
    parser.add_argument("--ray-output", type=Path, required=True)
    options = parser.parse_args()
    known = platonic_catalogue("icosahedron") + platonic_catalogue("dodecahedron")
    h4, local, ray_rows = h4_catalogue()
    known += h4
    with options.output.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(known[0][1]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(row for p, row in known)
    with options.local_output.open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["type", "roots", "group_order", "subspace_count", "pair_orbits_tested",
                         "endpoint_span_rank", "inside_sphere", "chord_pair_count"])
        writer.writerows(local)
    with options.ray_output.open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["omitted_node", "stabilizer_type", "dual_polygon_vertices", "planes_in_orbit",
                         "ray_vector", "roots_orthogonal_to_ray", "parameters_and_line_counts"])
        writer.writerows(ray_rows)
    for name in ("icosahedron", "dodecahedron", "600-cell"):
        counts = Counter()
        for _, row in known:
            if row["solid"] == name:
                counts[row["inside_sphere"], row["line_multiplicity"]] += row["orbit_size"]
        print(name, "orbit-weighted counts", sorted(counts.items()), flush=True)


if __name__ == "__main__":
    main()
