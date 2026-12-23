"""A signed direction partition, its interior chords and one exterior choice."""
from pathlib import Path
import runpy

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


ROOT = Path(__file__).resolve().parents[1]
M = runpy.run_path(str(ROOT / "experiments/2026-12-22-elementary-sparse-coefficients.py"))
BLUE, ORANGE, INK = "#2166ac", "#bf5b17", "#34414e"


def position(angle):
    return np.array([np.cos(np.pi*float(angle)), np.sin(np.pi*float(angle))])


def circle(ax):
    t = np.linspace(0, 2*np.pi, 400)
    ax.plot(np.cos(t), np.sin(t), color="#c3cbd1", lw=1.1)
    ax.set(aspect="equal", xlim=(-1.24, 1.24), ylim=(-1.24, 1.24))
    ax.axis("off")


def auxiliary(ax, residues, A, B, a):
    circle(ax)
    width = float(sum(a))
    for start, stop, color in ((-width, width, BLUE), (width, 2-width, ORANGE)):
        t = np.pi*np.linspace(start, stop, 200)
        ax.plot(1.035*np.cos(t), 1.035*np.sin(t), lw=3, color=color, alpha=.30)
    reflected = []
    for group, color, label in ((A, BLUE, "A"), (B, ORANGE, "B")):
        chosen = group[0]
        for i in group:
            p = position(residues[i])
            if i == chosen:
                ax.scatter(*p, s=38, facecolor="white", edgecolor=color, lw=1.5, zorder=4)
                q = position(-residues[i])
                reflected.append(q)
                ax.plot([p[0], q[0]], [p[1], q[1]], color=color, lw=.8, linestyle="dotted")
                ax.scatter(*q, marker="*", color=color, s=106, zorder=5)
                ax.text(*(1.16*q), f"${label}^*$", color=color, ha="center", va="center", fontsize=12)
            else:
                ax.scatter(*p, color=color, s=30, zorder=5)
                ax.text(*(1.14*p), f"${label}$", color=color, ha="center", va="center", fontsize=12)
    p, q = reflected
    ax.plot([p[0], q[0]], [p[1], q[1]], color=INK, lw=1.4, zorder=3)
    ax.set_title("Reflect one from each triple", fontsize=11)


def chords(ax, arcs, exterior):
    circle(ax)
    angle = 2*np.pi*np.r_[0, np.cumsum([float(g) for g in arcs[:-1]])]
    points = np.column_stack((np.cos(angle), np.sin(angle)))
    matching = [(0, 5), (1, 4), (2, 3)] if exterior else [(0, 3), (1, 4), (2, 5)]
    (i, j), (k, l), _ = matching
    p, q, r, s = points[[i, j, k, l]]
    cut = p + np.linalg.solve(np.column_stack((q-p, r-s)), r-p)[0]*(q-p)
    colors = (BLUE, ORANGE, INK)
    for (i, j), color in zip(matching, colors):
        p, q = points[[i, j]]
        ax.plot([p[0], q[0]], [p[1], q[1]], lw=1.8, color=color)
        if exterior:
            near = min((p, q), key=lambda v: np.linalg.norm(v-cut))
            ax.plot([near[0], cut[0]], [near[1], cut[1]], lw=1.4, color=color, ls="--")
        assert abs(np.linalg.det(np.stack((q-p, cut-p)))) < 1e-9
    ax.scatter(points[:, 0], points[:, 1], color=INK, s=20, zorder=4)
    ax.scatter(*cut, color=INK, s=32, zorder=5)
    ax.text(cut[0]+.06, cut[1]-.09, "$P$", fontsize=12)
    if exterior:
        ax.set(xlim=(min(-1.24, cut[0]-.16), max(1.24, cut[0]+.18)),
               ylim=(min(-1.24, cut[1]-.20), max(1.24, cut[1]+.16)))
    ax.set_title("Exterior: 9 choices" if exterior else "Interior: 36 orders", fontsize=11)


def main(output=None):
    angles = min(M["angle_families_210"]())
    residues = next(r for r in sorted(M["signed_residues"](angles)) if M["interior_partition"](r))
    A, B, a, b = M["interior_partition"](residues)
    inner = next(M["interior_arcs"](a, b))
    outer = next(M["exterior_arcs"](residues, A, B))
    fig, axes = plt.subplots(1, 3, figsize=(10.0, 3.45))
    fig.subplots_adjust(left=.03, right=.97, bottom=.13, top=.90, wspace=.15)
    auxiliary(axes[0], residues, A, B, a)
    chords(axes[1], inner, False)
    chords(axes[2], outer, True)
    fig.text(.5, .055, r"One signed partition of a 210-gon direction relation. The exterior choices form $3\times3$.",
             fontsize=11, color=INK, ha="center")
    path = Path(output) if output is not None else ROOT / "papers/15-elementary-polygon-intersections/figures/elementary-three-chord-sorting"
    fig.savefig(path.with_suffix(".pdf"), bbox_inches="tight")
    fig.savefig(path.with_suffix(".png"), dpi=180, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    main()
