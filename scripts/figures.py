"""Figures for the papers.

    python3 scripts/figures.py            # needs numpy and matplotlib; writes figures/*.pdf and figures/*.png

Vertices are v_i = exp(2 pi i i / n); the line L(i, j) passes through v_i and v_j.
Multiple points are found numerically. This is reliable for the small n drawn here (n <= 30),
and the counts are compared with the closed formulas of Paper I before drawing.
"""
from __future__ import annotations

import csv
import math
import os
from collections import defaultdict
from itertools import combinations

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from count_table import row

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "figures")
COLORS = {2: "#9a9a9a", 3: "#2a6fdb", 4: "#e07b00", 5: "#2e9e44", 6: "#c0392b", 7: "#7b2cbf"}


def vertex(i, n, step=1):
    t = 2 * math.pi * step * i / n
    return math.cos(t), math.sin(t)


def multiple_points(n, step=1):
    """{(x, y): set of lines} for all intersection points that are not vertices.
    With step = a, vertex i is drawn at angle 2 pi a i / n (the star polygon {n/a})."""
    lines = list(combinations(range(n), 2))
    P = {l: np.array(vertex(l[0], n, step)) for l in lines}
    Q = {l: np.array(vertex(l[1], n, step)) for l in lines}
    pts = defaultdict(set)
    for l1, l2 in combinations(lines, 2):
        if len(set(l1) | set(l2)) < 4:
            continue
        p, r = P[l1], Q[l1] - P[l1]
        q, s = P[l2], Q[l2] - P[l2]
        den = r[0] * s[1] - r[1] * s[0]
        if abs(den) < 1e-12:
            continue
        t = ((q[0] - p[0]) * s[1] - (q[1] - p[1]) * s[0]) / den
        x = p + t * r
        key = (round(x[0], 8), round(x[1], 8))
        pts[key] |= {l1, l2}
    return pts


def counts(pts):
    c = defaultdict(lambda: [0, 0])
    for (x, y), S in pts.items():
        c[len(S)][int(x * x + y * y > 1)] += 1
    return {k: tuple(v) for k, v in sorted(c.items())}


def setup(ax, R):
    ax.set_xlim(-R, R)
    ax.set_ylim(-R, R)
    ax.set_aspect("equal")
    ax.axis("off")


def draw_lines(ax, n, R, step=1, lw=0.35, color="#c8c8c8", only=None):
    for i, j in (only or combinations(range(n), 2)):
        (x1, y1), (x2, y2) = vertex(i, n, step), vertex(j, n, step)
        dx, dy = x2 - x1, y2 - y1
        L = math.hypot(dx, dy)
        dx, dy = dx / L, dy / L
        ax.plot([x1 - 3 * R * dx, x1 + 3 * R * dx], [y1 - 3 * R * dy, y1 + 3 * R * dy], color=color, lw=lw, zorder=1)


def draw_circle(ax, n, step=1):
    t = np.linspace(0, 2 * np.pi, 400)
    ax.plot(np.cos(t), np.sin(t), color="#555555", lw=0.6, zorder=2)
    for i in range(n):
        x, y = vertex(i, n, step)
        ax.plot(x, y, "o", color="black", ms=2.2, zorder=4)


def save(fig, name):
    for ext in ("pdf", "png"):
        fig.savefig(os.path.join(OUT, f"{name}.{ext}"), dpi=200, bbox_inches="tight")
    plt.close(fig)
    print("wrote", name)


def fig_arrangement(n, R, name, kmin=2, size=1.0):
    pts = multiple_points(n)
    c = counts(pts)
    expected = row(n)
    assert sum(v[0] for v in c.values()) == expected["I"]
    assert all(c.get(k, (0, 0))[1] == expected[f"x{k}"] for k in range(2, 8))
    assert sum(v[1] for v in c.values()) == expected["X"]
    fig, ax = plt.subplots(figsize=(6, 6))
    setup(ax, R)
    draw_lines(ax, n, R)
    draw_circle(ax, n)
    for k in sorted({len(S) for S in pts.values() if len(S) >= kmin}):
        xy = np.array([p for p, S in pts.items() if len(S) == k and max(abs(p[0]), abs(p[1])) < R])
        if len(xy):
            ax.plot(xy[:, 0], xy[:, 1], "o", color=COLORS.get(k, "black"), ms=size * (1.6 + 0.9 * min(k - 2, 5)), zorder=3 + k,
                    label=f"{k} lines", ls="none")
    ax.legend(loc="lower right", fontsize=8, framealpha=1, markerscale=1.5 / size).set_zorder(100)
    save(fig, name)
    return counts(pts)


def fig_galois(n, a, name):
    """A point where three or more lines meet, before and after relabelling the vertices by i -> a i."""
    pts = multiple_points(n)
    cands = [(S, p) for p, S in pts.items() if len(S) >= 3 and p[0] ** 2 + p[1] ** 2 < 1]
    pts_a = multiple_points(n, step=a)
    inv = {frozenset(S): p for p, S in pts_a.items()}
    S, p = next((S, p) for S, p in sorted(cands, key=lambda c: (-len(c[0]), c[1]))
                if (q := inv.get(frozenset(S))) and q[0] ** 2 + q[1] ** 2 > 1 and max(map(abs, q)) < 3)
    q = inv[frozenset(S)]
    fig, axs = plt.subplots(1, 2, figsize=(10, 5))
    for ax, step, pt, title in ((axs[0], 1, p, f"regular {n}-gon"), (axs[1], a, q, f"star polygon {{{n}/{a}}}")):
        R = max(1.25, 1.15 * max(map(abs, pt)))
        setup(ax, R)
        draw_lines(ax, n, R, step=step, lw=0.25, color="#e2e2e2")
        draw_lines(ax, n, R, step=step, lw=0.9, color=COLORS[len(S)], only=sorted(S))
        draw_circle(ax, n, step)
        for i in range(n):
            x, y = vertex(i, n, step)
            ax.annotate(str(i), (1.1 * x, 1.1 * y), ha="center", va="center", fontsize=6)
        ax.plot(*pt, "o", color="black", ms=5, zorder=10)
        ax.set_title(title, fontsize=10)
    save(fig, name)
    return sorted(S)


def canon(S, d):
    """Class of a 4-point set of Z/d under rotations and reflections."""
    best = None
    for s in (1, -1):
        for r in range(d):
            T = tuple(sorted((s * x + r) % d for x in S))
            best = T if best is None or T < best else best
    return best


def galois_orbit(S, d):
    return {canon([u * x for x in S], d) for u in range(1, d) if math.gcd(u, d) == 1}


def sporadic_types():
    """The 30 sporadic totally interior types (arcs as fractions of the circle)."""
    path = os.path.join(OUT, "..", "data", "galois-types.csv")
    out = []
    with open(path, encoding="utf-8") as stream:
        for record in csv.DictReader(stream):
            if record["kind"] != "sporadic":
                continue
            d = int(record["d"])
            arcs = tuple(int(record[f"g{i}"]) for i in range(1, 5))
            S = [0, arcs[0], sum(arcs[:2]), sum(arcs[:3])]
            orbit = len(galois_orbit(S, d))
            assert orbit == int(record["orbit_size"])
            out.append((d, arcs, S, orbit))
    return out


def totally_crossing(S, d):
    a, c, b, e = S  # cyclic order; the chords are (a, b) and (c, e)
    for u in range(1, d):
        if math.gcd(u, d) != 1:
            continue
        x = sorted([(u * a) % d, (u * b) % d])
        inside = lambda y: x[0] < y < x[1]
        if inside((u * c) % d) == inside((u * e) % d):
            return False
    return True


def fig_types(name):
    types = sporadic_types()
    assert len(types) == 30 and all(totally_crossing(S, d) for d, _, S, _ in types)
    assert sum(o == 1 for *_, o in types) == 10 and sum(o == 2 for *_, o in types) == 20
    fig, axs = plt.subplots(5, 6, figsize=(12, 10.5))
    for ax, (d, arcs, S, orb) in zip(axs.flat, types):
        setup(ax, 1.25)
        t = np.linspace(0, 2 * np.pi, 300)
        ax.plot(np.cos(t), np.sin(t), color="#555555", lw=0.6)
        for i in range(d):
            ax.plot(*vertex(i, d), "o", color="#bbbbbb", ms=1.5)
        col = "#2a6fdb" if orb == 1 else "#c0392b"
        for i, j in ((S[0], S[2]), (S[1], S[3])):
            (x1, y1), (x2, y2) = vertex(i, d), vertex(j, d)
            ax.plot([x1, x2], [y1, y2], color=col, lw=1.4)
        for i in S:
            ax.plot(*vertex(i, d), "o", color="black", ms=3)
        ax.set_title(f"d={d}  ({', '.join(map(str, arcs))})", fontsize=8)
    fig.text(0.5, 0.06, "Blue: orbit size 1;  red: orbit size 2 (quadratic character modulo 5)",
             ha="center", fontsize=9)
    save(fig, name)


def fig_bose(name):
    d, S = 15, [1, 2, 4, 8]
    fig, ax = plt.subplots(figsize=(5, 5))
    setup(ax, 1.5)
    t = np.linspace(0, 2 * np.pi, 300)
    ax.plot(np.cos(t), np.sin(t), color="#555555", lw=0.6)
    for i in range(d):
        x, y = vertex(i, d)
        ax.plot(x, y, "o", color="#999999" if i not in S else "black", ms=2 if i not in S else 5)
        ax.annotate(str(i), (0.9 * x, 0.9 * y), ha="center", va="center", fontsize=7)
    for (i, j), col in (((1, 4), "#2a6fdb"), ((2, 8), "#c0392b")):
        (x1, y1), (x2, y2) = vertex(i, d), vertex(j, d)
        ax.plot([x1, x2], [y1, y2], color=col, lw=1.6)
    for idx, i in enumerate(S):  # x -> 2x, drawn as counterclockwise arcs outside the circle
        j = (2 * i) % d
        t0, t1 = 2 * math.pi * i / d, 2 * math.pi * j / d
        if t1 <= t0:
            t1 += 2 * math.pi
        r = 1.12 + 0.07 * idx
        ts = np.linspace(t0, t1, 100)
        ax.plot(r * np.cos(ts[:-8]), r * np.sin(ts[:-8]), color="#2e9e44", lw=1.0)
        ax.annotate("", xy=(r * math.cos(t1), r * math.sin(t1)), xytext=(r * math.cos(ts[-9]), r * math.sin(ts[-9])),
                    arrowprops=dict(arrowstyle="->", color="#2e9e44", lw=1.0))
    ax.set_title("{1, 2, 4, 8} ⊂ Z/15 and the Frobenius x ↦ 2x", fontsize=9)
    save(fig, name)


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    c11 = fig_arrangement(11, 2.4, "arrangement-11")
    c12 = fig_arrangement(12, 2.4, "arrangement-12")
    c30 = fig_arrangement(30, 1.9, "arrangement-30", kmin=3, size=0.55)
    print("n=11 (interior, exterior) by multiplicity:", c11)
    print("n=12 (interior, exterior) by multiplicity:", c12)
    print("n=30 (interior, exterior) by multiplicity:", c30)
    print("galois n=18, a=5:", fig_galois(18, 5, "galois-18"))
    fig_types("totally-interior-types")
    fig_bose("bose-15")
