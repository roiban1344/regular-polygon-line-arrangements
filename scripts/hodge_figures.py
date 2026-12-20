#!/usr/bin/env python3
"""Figures for the circular order and Hodge-width results in Paper VI."""

import csv
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
BLUE, ORANGE = '#176aab', '#c45116'
INK, GRID = '#263449', '#d7dfe7'


def ordered(n, a, b, u):
    return sorted([(u * x % n, 1) for x in a] + [(u * x % n, -1) for x in b])


def circle(ax, n, a, b, u, labels=True):
    theta = np.linspace(0, 2 * np.pi, 361)
    ax.plot(np.cos(theta), np.sin(theta), color=GRID, lw=1.5)
    ax.scatter(np.cos(2 * np.pi * np.arange(n) / n), np.sin(2 * np.pi * np.arange(n) / n),
               s=5, c=GRID, zorder=2)
    for vertices, color, marker in [(a, BLUE, 'o'), (b, ORANGE, 's')]:
        angles = 2 * np.pi * np.array(sorted(u * x % n for x in vertices)) / n
        ax.scatter(np.cos(angles), np.sin(angles), s=48 if n < 10 else 27,
                   c=color, marker=marker, zorder=3, edgecolors='white', linewidths=.6)
        if labels:
            for x, angle in zip(sorted(u * x % n for x in vertices), angles):
                ax.text(1.12 * np.cos(angle), 1.12 * np.sin(angle), str(x), ha='center', va='center',
                        color=color, fontsize=9)
    ax.set_xlim(-1.28, 1.28)
    ax.set_ylim(-1.28, 1.28)
    ax.set_aspect('equal')
    ax.axis('off')


def save(fig, name):
    for extension in ('pdf', 'png'):
        fig.savefig(ROOT / 'figures' / f'{name}.{extension}', dpi=200,
                    bbox_inches='tight', facecolor='white')
    plt.close(fig)


def main():
    plt.rcParams.update({'font.size': 10, 'font.family': 'DejaVu Sans', 'text.color': INK,
                         'axes.labelcolor': INK, 'axes.edgecolor': GRID, 'xtick.color': INK,
                         'ytick.color': INK, 'pdf.fonttype': 42})
    fig, axs = plt.subplots(2, 3, figsize=(9.5, 5.0), gridspec_kw={'height_ratios': [2, 1.25]})
    a, b = (0, 1, 2), (3, 4, 5)
    for j, (u, profile) in enumerate([(1, '(1, 1, 1)'), (2, '(3)'), (3, '(2, 1)')]):
        circle(axs[0, j], 7, a, b, u)
        axs[0, j].set_title(f'u = {u}    Hodge profile {profile}', fontsize=11, pad=9)
        values = [label for _, label in ordered(7, a, b, u)]
        h = np.r_[0, np.cumsum(values)]
        h = h - min(h)
        ax = axs[1, j]
        for k, label in enumerate(values):
            ax.plot([k, k+1], h[k:k+2], color=BLUE if label == 1 else ORANGE, lw=2.4)
        ax.scatter(range(len(h)), h, s=12, c=INK, zorder=3)
        ax.set_ylim(-.15, 3.25)
        ax.set_yticks(range(4))
        ax.set_xticks(range(7))
        ax.set_title(f'Range = {max(h)}, width = {max(h)-1}', fontsize=10)
        ax.grid(axis='y', color=GRID, lw=.7)
        ax.spines[['top', 'right']].set_visible(False)
        ax.set_xlabel('Position in circular order')
    axs[1, 0].set_ylabel('Height')
    fig.subplots_adjust(wspace=.32, hspace=.18)
    save(fig, 'hodge-profiles-heptagon')

    a, b = (0, 1, 23, 27, 32, 40), (2, 6, 11, 19, 21, 22)
    fig, axs = plt.subplots(1, 3, figsize=(9.5, 3.0))
    for ax, u in zip(axs, (1, 5, 11)):
        circle(ax, 42, a, b, u, labels=False)
        # Highlight the two arcs containing the colours in this conjugate.
        sequence = ordered(42, a, b, u)
        for idx in range(len(sequence)):
            x, c = sequence[idx]
            y, d = sequence[(idx + 1) % len(sequence)]
            if c == d:
                y += 42 if y < x else 0
                theta = np.linspace(2 * np.pi * x / 42, 2 * np.pi * y / 42, 50)
                ax.plot(1.05 * np.cos(theta), 1.05 * np.sin(theta), color=BLUE if c == 1 else ORANGE,
                        lw=3.2, solid_capstyle='round', alpha=.65)
        ax.set_title(f'u = {u}', fontsize=12)
    fig.subplots_adjust(wspace=.02)
    save(fig, 'separated-rank-six')

    prob = {}
    with (ROOT / 'data/hodge-width-distribution.csv').open() as stream:
        for row in csv.DictReader(stream):
            from math import comb
            r, w, count = (int(row[k]) for k in ('rank', 'hodge_width', 'colour_words'))
            prob[r, w] = count / comb(2 * r, r)
    fig, ax = plt.subplots(figsize=(8.2, 3.7))
    for r, color in [(3, BLUE), (6, ORANGE), (10, '#35806c'), (20, '#7249a0')]:
        ax.plot(range(r), [prob[r, w] for w in range(r)], 'o-', label=f'r = {r}', lw=1.9,
                markersize=4, color=color)
    ax.set_xlim(-.3, 13)
    ax.set_xticks(range(14))
    ax.set_xlabel('Hodge width')
    ax.set_ylabel('Probability')
    ax.set_ylim(0, .65)
    ax.grid(axis='y', color=GRID)
    ax.spines[['top', 'right']].set_visible(False)
    ax.legend(frameon=False, ncols=2)
    fig.tight_layout()
    save(fig, 'hodge-width-distribution')


if __name__ == '__main__':
    main()
