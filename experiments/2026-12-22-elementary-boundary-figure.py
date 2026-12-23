"""Draw a pair of exterior families meeting at a tangent configuration."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main(output=None):
    base = np.array([1, 2, 0, 4, 5, 12]) / 24
    left = np.array([-1, -2, 4, 0, -1, 0])
    right = np.array([1, -2, 4, -4, 1, 0])
    t = 1 / 72
    cases = ((base + t * left, r"$\theta=3/4$"),
             (base, "Tangent limit"),
             (base + t * right, r"$\theta=1/4$"))
    fig, axes = plt.subplots(1, 3, figsize=(10, 3.65))
    fig.subplots_adjust(left=.02, right=.98, bottom=.11, top=.90, wspace=.09)
    blue, gray = "#2166ac", "#737d85"
    angles = np.linspace(0, 2 * np.pi, 360)
    for ax, (arcs, title) in zip(axes, cases):
        u = 2 * np.pi * np.r_[0, np.cumsum(arcs[:-1])]
        points = np.column_stack((np.cos(u), np.sin(u)))
        a, b, c, f, e, d = points
        mat = np.column_stack((d - a, b - e))
        q = a + np.linalg.solve(mat, b - a)[0] * (d - a)
        ax.plot(np.cos(angles), np.sin(angles), color="#b9c1c8", lw=1.1)
        for p, r in ((a, d), (b, e)):
            ax.plot([q[0], r[0]], [q[1], r[1]], color=gray, lw=1.5)
        if arcs[2] == 0:
            # The limit of the short secant is the tangent at C=F.
            v = np.array([-c[1], c[0]])
            s = c + .45 * v
            ax.plot([q[0], s[0]], [q[1], s[1]], color=blue, lw=2.2)
            ax.text(c[0] + .05, c[1] + .17, r"$C=F$", ha="center", color=blue)
            ax.scatter(*c, color=blue, s=21, zorder=5)
        else:
            assert abs(np.linalg.det(np.stack((f - c, q - c)))) < 1e-10
            ax.plot([q[0], f[0]], [q[1], f[1]], color=blue, lw=2.2)
            for p, label in ((c, "$C$"), (f, "$F$")):
                ax.scatter(*p, color=blue, s=21, zorder=5)
                ax.text(*(1.15 * p), label, color=blue, ha="center", va="center")
        for p, label in ((a, "$A$"), (b, "$B$"), (e, "$E$"), (d, "$D$")):
            ax.scatter(*p, color="#27323c", s=18, zorder=5)
            shift = np.array([0, -.15]) if label == "$A$" else .13 * p
            ax.text(*(p + shift), label, ha="center", va="center")
        ax.scatter(*q, color="#27323c", s=21, zorder=6)
        ax.text(q[0] + .06, q[1] - .15, "$P$", ha="center")
        ax.set_title(title, fontsize=13)
        ax.set(xlim=(-1.2, 1.75), ylim=(-1.2, 1.25), aspect="equal")
        ax.axis("off")
    fig.text(.5, .05, "The two secants continue through the same tangent; reorder C and F.",
             ha="center", color=blue, fontsize=11)
    path = (Path(output) if output is not None else
            Path(__file__).resolve().parents[1] / "papers/15-elementary-polygon-intersections/figures/elementary-boundary-tangent")
    fig.savefig(path.with_suffix(".pdf"), bbox_inches="tight")
    fig.savefig(path.with_suffix(".png"), dpi=180, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    main()
