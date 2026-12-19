"""Reproduce the explanatory figures (numpy and matplotlib)."""

from pathlib import Path
import sys
import math

import figures as base
import matplotlib.pyplot as plt
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verify"))
from arrangement import concurrent, crosses
from count_table import row

BLUE, ORANGE, GREEN = "#176b9b", "#bd5b22", "#237a69"


def intersection(lines, n):
    a, b = (np.array(base.vertex(i, n)) for i in lines[0])
    c, d = (np.array(base.vertex(i, n)) for i in lines[1])
    t, _ = np.linalg.solve(np.column_stack((b - a, c - d)), c - a)
    return a + t * (b - a)


def draw_example(ax, n, lines, names=None):
    # Establish concurrency using the same cyclotomic criterion as the verifier.
    assert (sum(lines[0]) - sum(lines[1])) % n != 0
    assert all(concurrent(lines[0], lines[1], line, n) for line in lines[2:])
    assert not crosses(lines[0], lines[1])
    point = intersection(lines, n)
    endpoints = {i for line in lines for i in line}
    t = np.linspace(0, 2 * np.pi, 500)
    ax.plot(np.cos(t), np.sin(t), color="#87939a", lw=0.9)
    for i in range(n):
        x, y = base.vertex(i, n)
        ax.plot(x, y, "o", ms=3 if i in endpoints else 2,
                color="#21313c" if i in endpoints else "#c7cdd0")
        if i in endpoints:
            ax.text(1.12*x, 1.12*y, names[i] if names else str(i),
                    ha="center", va="center", fontsize=9)
    for index, (i, j) in enumerate(lines):
        a, b = np.array(base.vertex(i, n)), np.array(base.vertex(j, n))
        color = (BLUE, ORANGE, GREEN)[index % 3] if len(lines) == 3 else BLUE
        far = a if np.linalg.norm(a - point) > np.linalg.norm(b - point) else b
        ax.plot([point[0], far[0]], [point[1], far[1]], color=color, lw=1.1, alpha=.7)
        ax.plot([a[0], b[0]], [a[1], b[1]], color=color, lw=2)
    ax.plot(*point, "o", color="#17252c", ms=6, zorder=10)
    ax.annotate("$P$", point, xytext=(7, 7), textcoords="offset points", fontsize=12)
    ax.set_xlim(min(-1.28, point[0]-.22), max(1.28, point[0]+.22))
    ax.set_ylim(min(-1.27, point[1]-.22), max(1.27, point[1]+.22))
    ax.set_aspect("equal")
    ax.axis("off")
    return point


def geometry_to_lattice():
    fig, (ax, grid) = plt.subplots(1, 2, figsize=(10.5, 4.4),
                                   gridspec_kw={"width_ratios": [1.2, 1]})
    lines = [(0, 9), (1, 7), (2, 5)]
    labels = {0: "$a_1$", 1: "$a_2$", 2: "$a_3$", 5: "$b_3$", 7: "$b_2$", 9: "$b_1$"}
    draw_example(ax, 12, lines, labels)
    for i, j, length in [(0, 1, 1), (1, 2, 1), (2, 5, 3), (5, 7, 2), (7, 9, 2), (9, 12, 3)]:
        theta = math.pi * (i+j) / 12
        ax.text(1.31*math.cos(theta), 1.31*math.sin(theta), str(length),
                color="#64747a", fontsize=10, ha="center", va="center")
    ax.set_xlim(-1.48, max(ax.get_xlim()[1], 1.48))
    ax.set_ylim(min(ax.get_ylim()[0], -1.48), max(ax.get_ylim()[1], 1.48))
    ax.set_title("Three nested chords · n = 12", loc="left", fontsize=12, pad=10)
    ax.text(.5, -.02, "$g=(1,1,3,2,2,3)$", transform=ax.transAxes,
            ha="center", fontsize=12)

    # G1=G2=u, G4=G5=w, G3=v, u+v+w=1/2. In integer coordinates i+j+k=n/2.
    grid.fill([0, 6, 0], [0, 0, 6], color="#e8f1f4", alpha=.9)
    grid.plot([0, 6, 0, 0], [0, 0, 6, 0], "--", color="#89969f")
    grid.plot([0, 3], [0, 3], color=ORANGE, lw=1.4, ls=":")
    for u in range(1, 6):
        for w in range(1, 6-u):
            grid.scatter(u, w, color=ORANGE if u == w else BLUE,
                         marker="x" if u == w else "o", s=45, zorder=3)
    grid.scatter(1, 2, s=140, facecolors="none", edgecolors=GREEN, lw=2, zorder=4)
    grid.annotate("$g_3=3$", (1, 2), xytext=(.35, 4.7), color=GREEN,
                  arrowprops=dict(arrowstyle="->", color=GREEN), fontsize=10)
    grid.text(3.5, 3.75, "$g_1+g_5=6$", rotation=-45, color="#64747a", fontsize=10)
    grid.text(2.8, 2.55, "$g_1=g_5$", color=ORANGE, fontsize=9)
    grid.set(xlim=(-.2, 6.3), ylim=(-.2, 6.3), xlabel="$g_1=g_2$", ylabel="$g_5=g_4$",
             xticks=range(7), yticks=range(7), aspect="equal")
    grid.spines[["top", "right"]].set_visible(False)
    grid.set_title("One polytope · integer coordinates", loc="left", fontsize=12, pad=10)
    grid.text(.5, -.22, "8 concurrent lists   × 2 parallel lists", transform=grid.transAxes,
              ha="center", fontsize=10)
    fig.subplots_adjust(wspace=.28, bottom=.18, top=.88)
    base.save(fig, "geometry-to-lattice")


def seven_lines():
    lines = [(1, 16), (0, 20), (23, 29), (25, 28), (2, 12), (3, 9), (4, 7)]
    fig, ax = plt.subplots(figsize=(6, 4.2))
    draw_example(ax, 30, lines)
    ax.set_title("Seven lines through an exterior point · n = 30", loc="left", fontsize=12)
    base.save(fig, "seven-lines")


def arithmetic_counts():
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(10.5, 3.8))
    ns = list(range(20, 41))
    rows = [row(n) for n in ns]
    for par, color, label in [(1, BLUE, "odd n"), (0, ORANGE, "even n")]:
        ax.plot([r["n"] for r in rows if r["n"] % 2 == par],
                [r["V"] for r in rows if r["n"] % 2 == par], "o-",
                color=color, lw=1.5, ms=4, label=label)
    for n, shift in [(29, (-35, 25)), (30, (8, -28))]:
        ax.annotate(f'{n}: {row(n)["V"]:,}', (n, row(n)["V"]), xytext=shift,
                    textcoords="offset points", fontsize=9,
                    arrowprops=dict(arrowstyle="-", color="#64747a"))
    ax.set(xlabel="$n$", ylabel="$V(n)$", title="All finite intersection points", xticks=range(20, 41, 4))
    ax.legend(frameon=False)
    even = [row(n) for n in range(4, 121, 2)]
    bx.bar([r["n"] for r in even], [r["x6"]/r["n"] for r in even], width=3.5, color=GREEN, label="$x_6/n$")
    bx.bar([r["n"] for r in even], [r["x7"]/r["n"] for r in even], width=3.5,
           color=BLUE, bottom=[r["x6"]/r["n"] for r in even], label="$x_7/n$")
    bx.set(xlabel="$n$", ylabel="Points per vertex", title="Exterior points of multiplicity 6 and 7",
           xticks=[30, 60, 90, 120], yticks=range(6))
    bx.legend(frameon=False)
    for a in (ax, bx):
        a.spines[["top", "right"]].set_visible(False)
        a.grid(axis="y", color="#e5e8ea", lw=.7)
        a.set_axisbelow(True)
    fig.tight_layout(pad=1.5)
    base.save(fig, "arithmetic-counts")


if __name__ == "__main__":
    plt.rcParams.update({"font.family": "DejaVu Sans", "axes.titleweight": "normal",
                         "axes.labelcolor": "#26343d", "text.color": "#26343d",
                         "axes.edgecolor": "#89969f"})
    geometry_to_lattice()
    seven_lines()
    arithmetic_counts()
