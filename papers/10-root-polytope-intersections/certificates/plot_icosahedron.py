"""Draw the two exactly verified conjugate triple intersections."""
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

from verify_scope import icosahedron_example


def real_vector(v):
    return np.array([float(x.a) + float(x.b) * np.sqrt(5) for x in v])


vertices, edges, examples = icosahedron_example()
vertices = np.array([real_vector(v) for v in vertices])
R = np.linalg.norm(vertices[0])
vertices /= R
fig = plt.figure(figsize=(8.0, 4.0), layout='constrained')
for index, (point, chords) in enumerate(examples):
    ax = fig.add_subplot(1, 2, index + 1, projection='3d', computed_zorder=False)
    point = real_vector(point) / R
    up = point / np.linalg.norm(point)
    horizontal = np.cross(up, [1, 0, 0])
    if np.linalg.norm(horizontal) < 0.1:
        horizontal = np.cross(up, [0, 1, 0])
    horizontal /= np.linalg.norm(horizontal)
    basis = np.array([horizontal, np.cross(up, horizontal), up])
    v, p = vertices @ basis.T, basis @ point
    color = '#2566a0' if index == 0 else '#b34b24'
    for i, j in edges:
        ax.plot(*v[[i, j]].T, color='#aab2bd', lw=0.8, alpha=.8, zorder=1)
    ax.scatter(*v.T, color='#626d7b', s=10, depthshade=False, zorder=2)
    for i, j in chords:
        ax.plot(*v[[i, j]].T, color=color, lw=2.3, zorder=3)
        if index:
            nearest = min((v[i], v[j]), key=lambda x: np.linalg.norm(x - p))
            ax.plot(*np.array([nearest, p]).T, color=color, lw=1.8, ls='--', zorder=3)
    ax.scatter(*p, color=color, s=45, edgecolors='white', linewidths=.8,
               depthshade=False, zorder=5)
    ax.set_title(r'$q=3-6\sqrt{5}/5$' if index == 0 else r'$q=3+6\sqrt{5}/5$',
                 fontsize=14, color=color, pad=1)
    ax.set(xlim=(-1.15, 1.15), ylim=(-1.15, 1.15),
           zlim=(-1.1, 1.15 if index == 0 else 2.6))
    ax.set_box_aspect((2.3, 2.3, 2.25 if index == 0 else 3.7))
    ax.view_init(elev=13, azim=25)
    ax.set_axis_off()
    ax.set_proj_type('ortho')
fig.savefig(Path(__file__).resolve().parents[1] / 'figures' / 'icosahedron-conjugate-triple.pdf')
