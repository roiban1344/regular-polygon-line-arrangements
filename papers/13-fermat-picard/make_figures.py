"""Reproduce the degree-nine Newton-slope figure from the exact CSV."""
import csv
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[2]
PAPERS = ROOT / "papers"
BLUE = "#2166ac"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10, "pdf.fonttype": 42,
                     "axes.spines.top": False, "axes.spines.right": False})


def plot_fermat_degree_nine():
    """Compare the slope-one eigenspace and geometric Picard rank."""
    output = PAPERS / "13-fermat-picard" / "figures"
    output.mkdir(parents=True, exist_ok=True)
    with (ROOT / "data/fermat-newton-chord-counts.csv").open() as source:
        rows = {r["p_residues"]: r for r in csv.DictReader(source) if r["degree"] == "9"}
    assert rows["2;5"]["pure"] == rows["8"]["pure"]
    assert rows["2;5"]["slope_one"] == rows["8"]["slope_one"]
    panels = [("1", "1"), ("4;7", "4,7"), ("2;5", "2,5,8")]
    fig, axes = plt.subplots(1, 3, figsize=(8.1, 3.4), sharex=True, sharey=True)
    for ax, (key, label) in zip(axes, panels):
        row = rows[key]
        slopes = {}
        for entry in row["slopes_with_multiplicity"].split(";"):
            slope, count = entry.split(":")
            slopes[Fraction(slope)] = int(count)
        pure = int(row["pure"])
        for slope, count in sorted(slopes.items()):
            algebraic = pure if slope == 1 else 0
            ax.bar(float(slope), count, width=.15, color="#c7c9cc")
            if algebraic:
                ax.bar(float(slope), algebraic, width=.15, color=BLUE)
            ax.text(float(slope), count + 12, str(count), ha="center", va="bottom", fontsize=9)
        ax.set_title(r"$p\equiv " + label + r"\ (\mathrm{mod}\ 9)$" + "\n" + r"$\rho=" + str(pure) + "$", fontsize=10)
        ax.set_xticks([0, 2 / 3, 1, 4 / 3, 2], ["0", "2/3", "1", "4/3", "2"])
        ax.set(xlim=(-.16, 2.16), ylim=(0, 520), xlabel="Newton slope")
        ax.grid(axis="y", color=".9", linewidth=.6)
        ax.set_axisbelow(True)
    axes[0].set_ylabel("Multiplicity")
    handles = [plt.Rectangle((0, 0), 1, 1, color=BLUE, label="Geometric Picard rank"),
               plt.Rectangle((0, 0), 1, 1, color="#c7c9cc", label="Other eigenvalues")]
    fig.legend(handles=handles, loc="lower center", ncol=2, frameon=False)
    fig.tight_layout(rect=(0, .10, 1, 1))
    fig.savefig(output / "degree-nine-newton.pdf", bbox_inches="tight")
    fig.savefig(output / "degree-nine-newton.png", dpi=180, bbox_inches="tight")
    plt.close(fig)



if __name__ == "__main__":
    plot_fermat_degree_nine()
