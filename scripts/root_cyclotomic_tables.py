"""Generate shared numerical tables from the exact research catalogues."""
import csv
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def format_integer(number):
    return f"{number:,}".replace(",", r"\,")


def table_120_cell():
    counts = Counter()
    with (ROOT / "data/regular-4-polytope-intersection-counts.csv").open() as source:
        for row in csv.DictReader(source):
            if row["polytope"] == "120-cell":
                counts[row["geometry"], row["location"], int(row["multiplicity"])] += int(row["points"])
    places = [("all_vertex_lines", "interior"), ("all_vertex_lines", "face"),
              ("all_vertex_lines", "outside"), ("diagonal_lines", "outside")]
    ks = sorted({k for _, _, k in counts})
    totals = [sum(counts[g, loc, k] for k in ks) for g, loc in places]
    assert totals == [1213201, 23160, 1467840, 1441320]
    rows = [[str(k)] + [format_integer(counts[g, loc, k]) for g, loc in places] for k in ks]
    result = [" & ".join(row) + r"\\" for row in rows]
    (ROOT / "papers/10-root-polytope-intersections/tables/120-cell-multiplicities.tex").write_text(
        "\n".join(result) + "\n" + r"\bottomrule" + "\n")


def table_exponent_two():
    counts = Counter()
    with (ROOT / "data/multiquadratic-intersection-counts.csv").open() as source:
        for row in csv.DictReader(source):
            if row["polygon"] == "120":
                counts[row["field_radicands"], int(row["inside"])] += int(row["points"])
    fields = sorted({f for f, _ in counts}, key=lambda f: (0,) if f == "Q" else
                    (len(f.split(";")), *map(int, f.split(";"))))
    assert len(fields) == 16
    rows = []
    for field in fields:
        label = r"$\Q$" if field == "Q" else field.replace(";", ", ")
        rows.append(" & ".join((label, format_integer(counts[field, 1]),
                               format_integer(counts[field, 0]))) + r"\\")
    (ROOT / "papers/11-cyclotomic-intersections/tables/exponent-two-examples.tex").write_text(
        "\n".join(rows) + "\n" + r"\bottomrule" + "\n")


if __name__ == "__main__":
    table_120_cell()
    table_exponent_two()
