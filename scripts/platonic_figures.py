"""Illustrations for Paper III (NumPy and Matplotlib)."""
import math
from itertools import combinations
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT = Path(__file__).resolve().parents[1] / "figures"
BLUE = "#176b9b"
GOLD = "#b67b18"


def save(fig, name):
    for ext in ("pdf", "png"):
        fig.savefig(OUT / f"{name}.{ext}", dpi=210, bbox_inches="tight")
    plt.close(fig)


def icosahedron_to_chords():
    # Unit icosahedron vertices: adjacent vertices have dot product 1/sqrt(5).
    phi = (1 + math.sqrt(5)) / 2
    points = np.array([(0, a, b * phi) for a in (-1, 1) for b in (-1, 1)] +
                      [(a, b * phi, 0) for a in (-1, 1) for b in (-1, 1)] +
                      [(a * phi, 0, b) for a in (-1, 1) for b in (-1, 1)], dtype=float)
    points /= np.linalg.norm(points[0])
    p = points[3]
    q = next(v for v in points if np.isclose(p @ v, 1/math.sqrt(5)))
    assert np.isclose(p @ q, 1/math.sqrt(5))
    # Orthographic view near the midpoint of the selected edge.
    view = p + q + .22 * np.cross(p, q) + .13 * (p - q)
    view /= np.linalg.norm(view)
    horizontal = p - q - ((p - q) @ view) * view
    horizontal /= np.linalg.norm(horizontal)
    vertical = np.cross(view, horizontal)
    xy = np.column_stack((points @ horizontal, points @ vertical))
    depth = points @ view
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(10.8, 4.4), facecolor="white")
    edges = [(i, j) for i, j in combinations(range(len(points)), 2)
             if np.isclose(points[i] @ points[j], 1/math.sqrt(5))]
    for i, j in sorted(edges, key=lambda e: depth[e[0]] + depth[e[1]]):
        far = depth[i] + depth[j] < 0
        ax.plot(*xy[[i, j]].T, lw=.9 if far else 1.3,
                color="#d3dce0" if far else "#879da9", ls="--" if far else "-")
    index_p = np.flatnonzero(np.all(points == p, axis=1))[0]
    index_q = np.flatnonzero(np.all(points == q, axis=1))[0]
    for i in sorted(range(len(points)), key=lambda i: depth[i]):
        color = "#b9c5ca" if depth[i] < 0 else "#6b828d"
        ax.scatter(*xy[i], s=23, color=color, zorder=3)
    ax.plot(*xy[[index_p, index_q]].T, lw=2.5, color="#40535d", zorder=4)
    for index, label, color, shift in ((index_p, "$p$", BLUE, (10,10)),
                                        (index_q, "$q$", GOLD, (-17,10))):
        ax.scatter(*xy[index], s=95, color=color, zorder=5)
        ax.annotate(label, xy[index], xytext=shift, textcoords="offset points",
                    color=color, fontsize=13, zorder=6)
    ax.set(xlim=(-1.13, 1.13), ylim=(-1.13, 1.13), aspect="equal")
    ax.axis("off")
    ax.set_title("Adjacent vertices of an icosahedron", fontsize=12, pad=5)
    ax.text(.5, -.04, r"$p\cdot q=1/\sqrt{5}$", transform=ax.transAxes,
            ha="center", fontsize=12)
    n = 60
    v = np.exp(2j*np.pi*np.arange(n)/n)
    t = np.linspace(0, 2*np.pi, 500)
    bx.plot(np.cos(t), np.sin(t), color="#82919a", lw=.8)
    bx.scatter(v.real, v.imag, color="#bec8cd", s=5)
    lines = [(0, 12), (2, 22), (3, 33), (4, 44), (6, 54)]
    for a, b in lines:
        bx.plot([v[a].real, v[b].real], [v[a].imag, v[b].imag],
                color=BLUE, lw=1.6)
        bx.scatter([v[a].real, v[b].real], [v[a].imag, v[b].imag],
                   color="#263944", s=14, zorder=4)
        for k in (a, b):
            # Two clusters of endpoints are close on the circle; move labels outward.
            offset = 1.16 if k not in (2, 4) else 1.31
            bx.text(offset*v[k].real, offset*v[k].imag, str(k),
                    ha="center", va="center", fontsize=8)
    a, b, c, d = (v[i] for line in lines[:2] for i in line)
    P = ((a+b-c-d)/(a*b-c*d)).conjugate()
    assert np.isclose(abs(P)**2, (5+math.sqrt(5))/10)
    bx.scatter(P.real, P.imag, color=GOLD, s=65, zorder=6)
    bx.annotate("$P$", (P.real, P.imag), xytext=(-20, 16),
                textcoords="offset points", color=GOLD, fontsize=14,
                arrowprops={"arrowstyle": "-", "color": GOLD})
    bx.set_title("Five roots-of-unity chords", fontsize=12, pad=5)
    bx.set_xlim(-1.23, 1.43)
    bx.set_ylim(-1.35, 1.22)
    bx.set_aspect("equal")
    bx.set_axis_off()
    bx.text(.5, -.04, r"$|P|^2=(1+p\cdot q)/2=(5+\sqrt{5})/10$",
            transform=bx.transAxes, ha="center", fontsize=12)
    fig.subplots_adjust(wspace=.04, bottom=.16, top=.9)
    save(fig, "icosahedron-chords")


def ranks_three_four():
    fig, axes = plt.subplots(1, 2, figsize=(10.4, 4.8))
    sets = (
        (36, ((0, 9, 18), (1, 13, 25), (3, 15, 33)), 3),
        (120, ((0, 30, 40, 90), (5, 35, 65, 95), (12, 36, 84, 108)), 4),
    )
    colors = (BLUE, "#268b72", "#bd5b22")
    for ax, (n, spectra, rank) in zip(axes, sets):
        t = np.linspace(0, 2*np.pi, 300)
        ax.plot(np.cos(t), np.sin(t), color="#899aa3", lw=1)
        for k, (indices, color) in enumerate(zip(spectra, colors)):
            vertices = np.exp(2j*np.pi*np.array(indices)/n)
            ax.scatter(vertices.real, vertices.imag, s=31, color=color,
                       label=f"Spectrum {k+1}", zorder=5)
            for index, z in zip(indices, vertices):
                # Put labels at different radii to handle nearby spectral points.
                scale = 1.12 + .075*k
                ax.text(scale*z.real, scale*z.imag, str(index),
                        ha="center", va="center", color=color, fontsize=9)
        ax.set(xlim=(-1.37, 1.37), ylim=(-1.37, 1.37), aspect="equal")
        ax.axis("off")
        ax.set_title(f"Rank {rank} · indices modulo {n}", fontsize=12)
        ax.legend(loc="lower center", frameon=False, ncol=3, fontsize=8,
                  bbox_to_anchor=(.5, -.08))
    fig.tight_layout()
    save(fig, "moment-spectra")


if __name__ == "__main__":
    icosahedron_to_chords()
    ranks_three_four()
