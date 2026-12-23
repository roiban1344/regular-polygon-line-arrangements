"""A longer example of the hexagonal common-subresultant lemma."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import FancyArrowPatch


def main(output=None):
    h = np.exp(2j * np.pi * np.arange(6) / 6)
    seqs = ([0, 2, 0, 2, 1, 2], [0, 2, 1, 1, 2], [1, 1, 1, 2])
    prefix = (2, 2, 1)
    target = 3*h[1] + h[2]
    blue, gray = "#2166ac", "#747f88"
    plt.rcParams.update({"font.size": 11, "mathtext.fontset": "stix", "pdf.fonttype": 42})
    fig, axes = plt.subplots(1, 3, figsize=(8.7, 4.6))
    fig.subplots_adjust(left=.03, right=.97, top=.90, bottom=.12, wspace=.12)
    for ax, seq, p in zip(axes, seqs, prefix):
        steps = h[seq]
        assert abs(steps.sum() - target) < 1e-10
        assert abs(steps[:p].sum() - h[1]) < 1e-10
        path = np.r_[0, np.cumsum(steps)]
        for k, (a, b) in enumerate(zip(path[:-1], path[1:])):
            color = blue if k < p else gray
            ax.add_patch(FancyArrowPatch((a.real, a.imag), (b.real, b.imag),
                arrowstyle="-|>", mutation_scale=13, color=color,
                linewidth=2.1 if k < p else 1.5, shrinkA=0, shrinkB=0))
            mid = (a+b)/2 + .12j*(b-a)
            ax.text(mid.real, mid.imag, f"$h_{seq[k]}$", color=color,
                    ha="center", va="center")
        if p == 2:
            ax.plot([0, h[1].real], [0, h[1].imag], color=blue, ls="--", lw=1.1)
        for v, label, offset in [(0j, "$S$", -.17-.11j),
                                 (h[1], "$T$", -.27+.03j),
                                 (target, "$F$", -.12+.15j)]:
            ax.scatter(v.real, v.imag, s=23, color="#202b36", zorder=6)
            ax.text(v.real+offset.real, v.imag+offset.imag, label, fontsize=12,
                    ha="center", va="center")
        ax.set(xlim=(-.35, 2.15), ylim=(-.27, 3.82), aspect="equal")
        ax.axis("off")
        ax.set_title(f"{len(seq)} original steps", pad=5)
    fig.text(.5, .035, r"Common subchain: $ST=h_1$; common resultant: $SF=3h_1+h_2$",
             ha="center", fontsize=12, color=blue)
    out = (Path(output) if output is not None else
           Path(__file__).resolve().parents[1] / "papers" / "15-elementary-polygon-intersections" / "figures" / "hexagon-compression")
    fig.savefig(out.with_suffix(".pdf"), bbox_inches="tight")
    fig.savefig(out.with_suffix(".png"), dpi=180, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    main()
