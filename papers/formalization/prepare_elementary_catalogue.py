"""Prepare an isolated build of the published classification for Paper XV.

The source revision is read from a local checkout, with no network access or
changes to that checkout. Only the proof of Galois.aeval_eq_zero_iff is replaced.
The CSV catalogues are the ones generated independently for Paper XV.
"""
import argparse
import csv
from fractions import Fraction
from pathlib import Path
import subprocess

REVISION = "7354673b70eda639492b9c547f75772553763c50"
MODULES = (
    "Basic", "Galois", "PrimeLayer", "Mann", "Relations", "SixthRoots",
    "Thirty", "Table1", "Lists", "Enum", "Table107Data", "Table107",
    "ConjData", "Conj", "FamData", "Families",
)
OLD_PROOF = """  rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, ← cyclotomic_eq_minpoly_rat hζ hn,
    ← cyclotomic_eq_minpoly_rat hξ hn]"""
NEW_PROOF = "  exact ElementarySubstitution.rational_eval_zero_iff hn hζ hξ Q"
BLOCKS = [
    [0, 2310],
    [0, 1540, 3080],
    [0, 924, 1848, 2772, 3696],
    [0, 154, 1078, 2002, 2926, 3080],
]


def scale(angles):
    values = [Fraction(x) * 2310 for x in angles.split()]
    assert all(x.denominator == 1 for x in values)
    return list(map(int, values))


def generate_data(certificates, output):
    with (certificates / "minimal-chains.csv").open(newline="") as f:
        chains = [list(map(int, row["exponents_mod_2310"].split()))
                  for row in csv.DictReader(f)]
    families = []
    with (certificates / "angular-families.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            constants = scale(row["fixed_half_turns"])
            blocks = [BLOCKS.index(scale(block))
                      for block in row["parameter_blocks"].split(";") if block]
            assert len(blocks) == int(row["parameters"])
            families.append((constants, sorted(blocks)))
    assert len(chains) == 107 and len(families) == 118

    def lean_list(xs):
        return "[" + ", ".join(map(str, xs)) + "]"

    chain_rows = ",\n   ".join(lean_list(row) for row in chains)
    family_rows = ",\n   ".join(
        f"({lean_list(constants)}, {lean_list(blocks)})"
        for constants, blocks in families)
    output.write_text(f"""-- Generated from the Paper XV CSV certificates.
namespace ElementaryCatalogue

def chainRows : List (List Nat) :=
  [{chain_rows}]

def familyRows : List (List Nat × List Nat) :=
  [{family_rows}]

end ElementaryCatalogue
""", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    sources = args.output / "PolygonLines"
    sources.mkdir(parents=True, exist_ok=True)
    for module in MODULES:
        path = f"lean/PolygonLines/{module}.lean"
        source = subprocess.check_output(
            ["git", "-C", str(args.checkout), "show", f"{REVISION}:{path}"],
            text=True, encoding="utf-8")
        if module == "Galois":
            assert source.count(OLD_PROOF) == 1
            source = source.replace("import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots",
                                    "import ElementarySubstitution")
            source = source.replace(OLD_PROOF, NEW_PROOF)
            source = source.replace(
                "only if it vanishes at every other one: both mean that `Φₙ` divides it.",
                "only if it vanishes at every other one, by elementary direction substitution.")
        (sources / f"{module}.lean").write_text(source, encoding="utf-8")
    certificates = Path(__file__).resolve().parent.parent / "15-elementary-polygon-intersections/certificates"
    generate_data(certificates, args.output / "ElementaryCatalogueData.lean")
    (args.output / "modules.txt").write_text("\n".join(MODULES) + "\n")
    print(f"Prepared {len(MODULES)} source modules from {REVISION}")


if __name__ == "__main__":
    main()
