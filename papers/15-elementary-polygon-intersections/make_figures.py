"""Generate the explanatory vector figures of paper XV (and Markdown previews).

All coordinates here are for illustrations. Closure and concurrence are
checked for each constructed example; the proofs are in the manuscript.
"""
from pathlib import Path
import runpy
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch
import numpy as np
OUT = Path(__file__).resolve().parent / 'figures'
OUT.mkdir(exist_ok=True)
BLUE, ORANGE, GREEN, PURPLE = ('#2166ac', '#b35806', '#1b7837', '#762a83')
INK, GRAY, LIGHT = ('#252b34', '#737982', '#c3c8cd')
plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 10, 'mathtext.fontset': 'stix', 'pdf.fonttype': 42, 'axes.titlesize': 11, 'savefig.facecolor': 'white'})


def root(t):
    return np.exp(2j * np.pi * np.asarray(t))


def polygon(n, turn=0):
    return root(np.arange(n) / n + turn)


def math(s):
    return '$' + str(s) + '$'


def plot(ax, pts, color=INK, lw=1.25, ls='-'):
    z = np.asarray(pts)
    ax.plot(z.real, z.imag, color=color, lw=lw, ls=ls)


def circle(ax, center=0, radius=1, color=GRAY, ls='-', lw=0.9):
    ax.add_patch(plt.Circle((center.real, center.imag), radius, edgecolor=color, facecolor='none', ls=ls, lw=lw))


def dot(ax, z, label=None, offset=0.12 + 0.05j, color=INK, size=21):
    ax.scatter(z.real, z.imag, s=size, color=color, zorder=7)
    if label:
        w = z + offset
        ax.text(w.real, w.imag, label, color=color, fontsize=11, ha='center', va='center', zorder=8, bbox=dict(facecolor='white', edgecolor='none', pad=0.3, alpha=0.88))


def vertex(ax, z, label, scale=1.14):
    dot(ax, z, label, (scale - 1) * z, size=17)


def arrow(ax, a, b, color=BLUE, lw=1.8, ls='-'):
    ax.add_patch(FancyArrowPatch((a.real, a.imag), (b.real, b.imag), arrowstyle='-|>', mutation_scale=11, shrinkA=0, shrinkB=0, color=color, lw=lw, linestyle=ls, zorder=5))


def crossing(a, b, c, d):
    v, w = (b - a, d - c)
    den = (v.conjugate() * w).imag
    assert abs(den) > 1e-10
    return a + v * ((c - a).conjugate() * w).imag / den


def on_line(p, a, b):
    return abs(((p - a) / (b - a)).imag) < 1e-08


def concurrent(z, pairs):
    p = crossing(*[z[i] for pair in pairs[:2] for i in pair])
    assert all((on_line(p, z[i], z[j]) for i, j in pairs))
    return p


def chord(ax, a, b, p=None, color=BLUE, lw=1.6):
    plot(ax, [a, b], color, lw)
    if p is not None:
        t = ((p - a) / (b - a)).real
        if t < 0:
            plot(ax, [p, a], color, lw, '--')
        elif t > 1:
            plot(ax, [b, p], color, lw, '--')


def arc(ax, t0, t1, label, color=GRAY, radius=1.08, label_radius=1.21):
    plot(ax, radius * root(np.linspace(t0, t1, 60)), color, 1.3)
    u = label_radius * root((t0 + t1) / 2)
    ax.text(u.real, u.imag, label, color=color, fontsize=11, ha='center', va='center')


def setup(ax, xlim=(-1.3, 1.3), ylim=(-1.3, 1.3), title=None):
    ax.set(xlim=xlim, ylim=ylim, aspect='equal')
    ax.axis('off')
    if title:
        ax.set_title(title, pad=5)


def panels(n, size=(7.4, 3.25)):
    fig, axs = plt.subplots(1, n, figsize=size, layout='constrained')
    return (fig, np.atleast_1d(axs))


def save(fig, name):
    fig.savefig(OUT / (name + '.pdf'), bbox_inches='tight', pad_inches=0.045)
    fig.savefig(OUT / (name + '.png'), dpi=180, bbox_inches='tight', pad_inches=0.045)
    plt.close(fig)


def intersection_types():
    z = polygon(10, 0.025)
    fig, axs = panels(2, (7.4, 3.05))
    for ax, pairs, title, col in zip(axs, [[(0, 6), (2, 9)], [(0, 2), (6, 9)]], ['(a) Interior', '(b) Exterior'], [BLUE, ORANGE]):
        p = concurrent(z, pairs)
        assert (abs(p) < 1) == title.startswith('(a)')
        circle(ax)
        plot(ax, np.r_[z, z[0]], LIGHT, 0.8)
        ax.scatter(z.real, z.imag, s=10, color=GRAY)
        for i, j in pairs:
            chord(ax, z[i], z[j], p, col)
        for i, l in zip([0, 2, 6, 9], 'ABCD'):
            vertex(ax, z[i], math(l))
        dot(ax, p, '$P$' if abs(p) < 1 else '$Q$', 0.12 + 0.12j, col)
        dot(ax, 0, '$O$', -0.1 - 0.15j, GRAY, 12)
        setup(ax, (min(-1.3, p.real - 0.25), max(1.3, p.real + 0.25)), (min(-1.3, p.imag - 0.25), max(1.3, p.imag + 0.25)), title)
    save(fig, 'intersection-types')


def cyclic_order():
    z = polygon(14)
    fig, axs = panels(2, (7.4, 3.4))
    examples = [([0, 1, 4, 7, 10, 13], 'ABCDEF', [(0, 7), (1, 10), (4, 13)], '(a) Interior order'), ([3, 7, 11, 13, 0, 1], 'ABCFED', [(0, 7), (1, 3), (11, 13)], '(b) Exterior order')]
    for ax, (inds, labels, pairs, title) in zip(axs, examples):
        p = concurrent(z, pairs)
        circle(ax)
        for i, j in pairs:
            chord(ax, z[i], z[j], p, BLUE)
        for i, l in zip(inds, labels):
            vertex(ax, z[i], math(l), 1.11)
        angles = np.unwrap(np.angle(z[inds])) / (2 * np.pi)
        for j in range(6):
            a = angles[j]
            b = angles[j + 1] if j < 5 else angles[0] + 1
            label = ['$U$', '$X$', '$V$', '$Y$', '$W$', '$Z$'][j] if title.startswith('(a)') else math('g_' + str(j + 1))
            arc(ax, a + 0.04 * (b - a), b - 0.04 * (b - a), label, BLUE if j % 2 == 0 else ORANGE, 1.2, 1.34)
        dot(ax, p, '$P$' if abs(p) < 1 else '$Q$', 0.0 - 0.17j, ORANGE)
        setup(ax, (min(-1.55, p.real - 0.28), max(1.55, p.real + 0.28)), (-1.5, 1.5), title)
    save(fig, 'cyclic-order')


def ceva_distance():
    A, C, D, E = root(np.array([0.09, 0.31, 0.57, 0.77]))

    def foot(z):
        return A + ((z - A) / (D - A)).real * (D - A)
    H, K = (foot(C), foot(E))
    for p, q in [(C, H), (E, K)]:
        assert np.isclose(abs(p - q), abs(A - p) * abs(p - D) / 2)
    fig, axs = panels(1, (5.2, 3.6))
    ax = axs[0]
    circle(ax)
    plot(ax, [A, C, E, A], LIGHT, 0.9)
    plot(ax, [A, D], INK, 1.5)
    plot(ax, [A, C, D], BLUE, 1.65)
    plot(ax, [A, E, D], ORANGE, 1.65)
    for p, q, col, label in [(C, H, BLUE, '$d_C$'), (E, K, ORANGE, '$d_E$')]:
        plot(ax, [p, q], col, 1.4, '--')
        u = (D - A) / abs(D - A)
        v = (p - q) / abs(p - q)
        plot(ax, [q + 0.08 * u, q + 0.08 * (u + v), q + 0.08 * v], col, 0.9)
        mid = (p + q) / 2
        ax.text(mid.real + 0.1, mid.imag, label, ha='left', va='center', color=col)
    for p, l in [(A, 'A'), (C, 'C'), (D, 'D'), (E, 'E')]:
        vertex(ax, p, math(l))
    dot(ax, H, '$H$', -0.11 - 0.11j, GRAY, 12)
    dot(ax, K, '$K$', 0.12 + 0.11j, GRAY, 12)
    setup(ax)
    save(fig, 'ceva-distance')


def draw_chain(ax, steps, labels=None, colors=None, label_positions=None, label_offsets=None):
    path = np.r_[0, np.cumsum(steps)]
    for i, (a, b) in enumerate(zip(path[:-1], path[1:])):
        col = colors[i] if colors else BLUE
        arrow(ax, a, b, col)
        if labels:
            fraction = label_positions[i] if label_positions else 0.5
            offset = label_offsets[i] if label_offsets else 0.12j * (b - a) / abs(b - a)
            mid = a + fraction * (b - a) + offset
            ax.text(mid.real, mid.imag, labels[i], ha='center', va='center', fontsize=11, color=col, bbox=dict(facecolor='white', edgecolor='none', pad=0.3, alpha=0.8))
    return path


def chain_limits(ax, pts, title, margin=0.3):
    setup(ax, (pts.real.min() - margin, pts.real.max() + margin), (pts.imag.min() - margin, pts.imag.max() + margin), title)


def rotation_substitution():
    n, k = (30, 7)
    labels = np.array([25, 5, 6, 12, 18, 24])
    fig, axs = panels(2, (7.4, 3.1))
    for ax, inds, title in [(axs[0], labels, '(a) Original directions'), (axs[1], k * labels % n, '(b) Multiply by 7 mod 30')]:
        steps = root(inds / n)
        assert abs(steps.sum()) < 1e-10
        positions = [0.5, 0.5, 0.22, 0.15, 0.22, 0.15] if ax is axs[1] else None
        offsets = (
            [0.1 + 0.05j, -0.1 + 0.05j, 0.08 + 0.13j,
             -0.12 + 0.03j, 0.13 - 0.04j, -0.04 + 0.12j]
            if ax is axs[1] else None
        )
        pts = draw_chain(ax, steps, [math(i) for i in inds], [ORANGE] * 2 + [BLUE] * 4, positions, offsets)
        dot(ax, pts[0], '$S$', -0.13 - 0.13j, INK, 18)
        chain_limits(ax, pts, title)
    save(fig, 'rotation-substitution')


def cyclic_average():
    dirs = np.array([[1, 0], [0, 1], [-1, 1], [-1, 0], [0, -1], [1, -1]])
    P = np.eye(6, dtype=int)
    P[0] -= dirs[:, 0]
    P[1] -= dirs[:, 1]
    terms = np.array([np.roll(P[:, r], -r) for r in range(6)])
    a = terms.sum(axis=0)
    assert np.array_equal(a, [4, -1, 1, 2, 1, -1]) and np.all(terms @ dirs == 0)
    fig, axs = panels(2, (7.4, 3.15))
    ax = axs[0]
    circle(ax, color=LIGHT)
    for r, u in enumerate(polygon(6)):
        arrow(ax, 0, u, BLUE if r < 2 else GRAY, 1.6 if r < 2 else 1.1)
        vertex(ax, u, math('u_' + str(r)))
    ax.text(0, -1.28, '$u_2=u_1-u_0$', ha='center', color=ORANGE)
    setup(ax, (-1.38, 1.38), (-1.4, 1.25), '(a) Six directions')
    ax = axs[1]
    ax.axis('off')
    rows = [list(map(str, row)) for row in terms] + [list(map(str, a))]
    labels = [math('S^{-%d}P(S^%de_0)' % (r, r)) for r in range(6)] + ['$a=Q(e_0)$']
    table = ax.table(cellText=rows, rowLabels=labels, colLabels=list(map(str, range(6))), colWidths=[0.115] * 6, cellLoc='center', loc='center')
    table.auto_set_font_size(False)
    table.set_fontsize(10)
    table.scale(1, 1.65)
    for (r, c), cell in table.get_celld().items():
        cell.set_edgecolor('white')
        cell.set_facecolor('#e4edf5' if r == 7 else '#e9edf1' if r == 0 else '#f7f8fa' if r % 2 else 'white')
        if r == 7:
            cell.set_text_props(color=BLUE, weight='bold')
        if c == -1:
            cell.set_text_props(ha='right')
    ax.set_title('(b) Sum of the shifted retractions')
    save(fig, 'cyclic-average')


def prime_orbits():
    fig, axs = panels(2, (7.4, 2.25))
    colors = {0: BLUE, 1: ORANGE, 4: GREEN}
    for ax, rows, title in [(axs[0], [(0, 1, 4), (1, 4, 0), (4, 0, 1)], '(a) Orbit of length 3'), (axs[1], [(1, 1, 1)], '(b) A fixed tuple')]:
        ax.axis('off')
        ax.set(xlim=(0, 5), ylim=(-0.25, 3.0), aspect='equal')
        ax.set_title(title)
        ys = [2.35, 1.35, 0.35] if len(rows) == 3 else [1.35]
        for y, seq in zip(ys, rows):
            for i, d in enumerate(seq):
                x = 0.4 + 0.7 * i
                ax.add_patch(plt.Circle((x, y), 0.24, facecolor=colors[d], edgecolor='none'))
                ax.text(x, y, str(d), color='white', weight='bold', ha='center', va='center')
            arrow(ax, 2.15 + y * 1j, 2.95 + y * 1j, GRAY, 1)
            ax.text(3.15, y, math(sum(seq)), ha='center', va='center')
        if len(rows) == 3:
            plot(ax, [3.48 + 0.35j, 3.73 + 0.35j, 3.73 + 2.35j, 3.48 + 2.35j], GRAY, 0.95)
        ax.text(4.32, 1.35, math(str(len(rows) % 3)) + '\n' + '$(\\mathrm{mod}\\ 3)$', ha='center', va='center', color=BLUE)
    save(fig, 'prime-orbits')


def reflection_inversion():
    A, B = root(np.array([1, 3]) / 14)
    Ap, Bp = (A.conjugate(), B.conjugate())
    P = crossing(A, Bp, Ap, B)
    Q = crossing(A, B, Ap, Bp)
    assert abs(P) < 1 < abs(Q) and abs(P * Q - 1) < 1e-10
    fig, axs = panels(2, (7.4, 3.15))
    for ax, ps, p, title, col in [(axs[0], [(A, Bp), (Ap, B)], P, '(a) Crossed pairs', BLUE), (axs[1], [(A, B), (Ap, Bp)], Q, '(b) Uncrossed pairs', ORANGE)]:
        circle(ax)
        plot(ax, [-1.13, max(1.14, p.real + 0.17)], GRAY, 1)
        for a, b in ps:
            chord(ax, a, b, p, col, 1.75)
        for v, l in [(A, 'A'), (B, 'B'), (Ap, "A'"), (Bp, "B'")]:
            vertex(ax, v, math(l))
        dot(ax, 0, '$O$', -0.1 - 0.15j, INK, 15)
        dot(ax, p, '$P$' if p == P else '$Q$', 0.07 + 0.15j, col)
        setup(ax, (-1.27, max(1.27, p.real + 0.28)), (-1.27, 1.27), title)
    save(fig, 'reflection-inversion')


def trident():
    z = polygon(24, 0.25)
    A, B, C = z[[0, 8, 14]]
    a, b, c = (abs(B - C), abs(C - A), abs(A - B))
    I = (a * A + b * B + c * C) / (a + b + c)
    J = (-a * A + b * B + c * C) / (-a + b + c)
    D = z[11]
    assert on_line(I, A, D) and on_line(J, A, D)
    assert np.allclose([abs(D - C), abs(D - I), abs(D - J)], abs(D - B)) and abs(I) < 1 < abs(J)
    fig, axs = panels(2, (7.4, 3.8))
    for ax, P, title, col in [(axs[0], I, '(a) Incenter', BLUE), (axs[1], J, '(b) A-excenter', ORANGE)]:
        circle(ax)
        plot(ax, [A, B, C, A], INK, 1.3)
        circle(ax, D, abs(D - B), GRAY, '--', 0.9)
        for v in [A, B, C]:
            w = P - v
            second = v - 2 * (v.conjugate() * w).real * w / abs(w) ** 2
            assert np.isclose(abs(second), 1)
            chord(ax, v, second, P, col, 1.6)
            if abs(second - D) > 1e-07:
                ax.scatter(second.real, second.imag, s=16, color=col, zorder=6)
        for q, l in [(A, 'A'), (B, 'B'), (C, 'C'), (D, 'D')]:
            vertex(ax, q, math(l))
        dot(ax, P, '$I$' if P == I else '$J$', 0.15 + 0.09j, col)
        plot(ax, [B, D, C], GRAY, 0.9, '--')
        setup(ax, (-1.38, 1.38), (min(-2.25, J.imag - 0.3), 1.28), title)
    save(fig, 'trident')


def edge_replacement():
    path = np.r_[0, np.cumsum(polygon(5))]
    A, B = path[:2]
    C = A + root(-1 / 6)
    assert np.isclose(abs(C - A), 1) and np.isclose(abs(B - C), 1)
    fig, axs = panels(2, (7.4, 3.15))
    for ax, replaced, title in [(axs[0], False, '(a) Regular pentagon'), (axs[1], True, '(b) Replace one edge')]:
        for a, b in zip(path[1:-1], path[2:]):
            arrow(ax, a, b, INK, 1.6)
        if replaced:
            plot(ax, [A, B], GRAY, 1, '--')
            arrow(ax, A, C, ORANGE, 2)
            arrow(ax, C, B, ORANGE, 2)
            dot(ax, C, '$C$', -0.13j, ORANGE)
        else:
            arrow(ax, A, B, BLUE, 2)
        dot(ax, A, '$A$', -0.12 - 0.04j)
        dot(ax, B, '$B$', 0.12 - 0.04j)
        chain_limits(ax, np.r_[path, C], title, 0.26)
    save(fig, 'edge-replacement')


def prime_slices():
    z = polygon(5)
    path = np.r_[0, np.cumsum(z)]
    fig, axs = panels(2, (7.4, 3.1))
    colors = [BLUE, ORANGE, GREEN, PURPLE, GRAY]
    ax = axs[0]
    detours = []
    for j in range(5):
        a, b = path[j:j + 2]
        if j in (0, 2):
            c = a + z[j] * root(-1 / 6)
            detours.append(c)
            plot(ax, [a, b], LIGHT, 0.9, '--')
            arrow(ax, a, c, colors[j])
            arrow(ax, c, b, colors[j])
        else:
            arrow(ax, a, b, colors[j])
        mid = (a + b) / 2 + 0.18j * z[j]
        ax.text(mid.real, mid.imag, math('j=' + str(j)), ha='center', va='center', fontsize=10)
    chain_limits(ax, np.r_[path, detours], '(a) Five groups of steps', 0.24)
    ax = axs[1]
    for j in range(5):
        s = (4 - j) * 1.1j
        t = s + 1
        ax.text(-0.24, s.imag, math('F_' + str(j)), ha='right', va='center')
        if j in (0, 2):
            c = s + root(-1 / 6)
            arrow(ax, s, c, colors[j])
            arrow(ax, c, t, colors[j])
            plot(ax, [s, t], GRAY, 0.85, '--')
        else:
            arrow(ax, s, t, colors[j])
        ax.scatter([s.real, t.real], [s.imag, t.imag], s=10, color=INK, zorder=6)
    setup(ax, (-0.65, 1.23), (-0.27, 4.7), '(b) Undo the five rotations')
    save(fig, 'prime-slices')


def hexagon_subsums():
    z = polygon(6)
    fig, axs = panels(3, (7.4, 2.65))
    for ax, seq, k, title in zip(axs, [[0, 1], [0, 2, 0], [1, 5, 1]], [1, 1, 2], ['$\\{0,1\\}$', '$\\{0,0,2\\}$', '$\\{1,1,5\\}$']):
        s = z[seq]
        assert np.isclose(s.sum(), z[0] + z[1]) and np.isclose(s[:k].sum(), z[0])
        path = draw_chain(ax, s, [math('h_' + str(i)) for i in seq], [BLUE] * k + [ORANGE] * (len(seq) - k))
        plot(ax, [0, path[-1]], GRAY, 0.9, '--')
        dot(ax, 0, '$S$', -0.1 - 0.13j, GRAY, 14)
        dot(ax, path[k], '$T$', 0.12 - 0.13j, BLUE, 16)
        dot(ax, path[-1], '$F$', 0.14 + 0.1j, GRAY, 14)
        setup(ax, (-0.22, 1.95), (-0.3, 1.17), title)
    save(fig, 'hexagon-subsums')


def mirror_blocks():
    B = root(np.array([1 / 6, -1 / 6, 1 / 5, 2 / 5, 3 / 5, 4 / 5]))
    r = root(1 / 12)
    assert abs(B.sum()) < 1e-10 and all((any((abs(w - v.conjugate()) < 1e-10 for w in B)) for v in B))
    fig, axs = panels(2, (7.4, 3.05))
    for ax in axs:
        circle(ax, color=LIGHT)
        plot(ax, [-1.19, 1.19], GRAY, 0.8, '--')
    ax = axs[0]
    for i, z in enumerate(B):
        arrow(ax, 0, z, ORANGE if i < 2 else BLUE, 1.65)
        vertex(ax, z, ['$\\omega$', '$\\omega^{-1}$', '$\\eta$', '$\\eta^2$', '$\\eta^3$', '$\\eta^4$'][i], 1.17)
    setup(ax, (-1.4, 1.4), (-1.37, 1.37), '(a) Six-step block $B$')
    ax = axs[1]
    for z in r * B:
        arrow(ax, 0, z, BLUE, 1.55)
    for z in r.conjugate() * B:
        arrow(ax, 0, z, ORANGE, 1.3, '--')
    ax.text(0, -1.28, '$rB$ (blue), $r^{-1}B$ (orange)', ha='center', fontsize=10)
    setup(ax, (-1.38, 1.38), (-1.42, 1.37), '(b) Two mirror-related blocks')
    save(fig, 'mirror-blocks')


def fivefold_data():
    half = np.array([1, 2, 3, 5, 4])
    gaps = np.r_[half, half[::-1]]
    inds = np.r_[0, np.cumsum(gaps)[:-1]]
    z = root(inds / 30)
    pairs = [(j, j + 5) for j in range(5)]
    p = concurrent(z, pairs)
    assert abs(p) < 1 and abs(p.imag) < 1e-10
    return (z, pairs, p, inds)


def shared_chords():
    z, pairs, p, _ = fivefold_data()
    fig, axs = panels(3, (7.4, 2.65))
    for ax, ids, title in zip(axs, [[0, 1, 2], [0, 1, 3], [0, 1, 2, 3]], ['(a) First triple', '(b) Second triple', '(c) Four lines']):
        circle(ax)
        for j in ids:
            a, b = pairs[j]
            col = INK if j < 2 else [BLUE, ORANGE][j - 2]
            chord(ax, z[a], z[b], p, col, 1.55)
            ax.scatter(z[[a, b]].real, z[[a, b]].imag, s=15, color=col)
        dot(ax, p, '$P$', 0.12 + 0.15j, INK, 17)
        setup(ax, title=title)
    save(fig, 'shared-chords')


def open_interval():
    fig, axs = panels(1, (7.4, 1.6))
    ax = axs[0]
    ax.axis('off')
    ax.set(xlim=(-1.2, 6.2), ylim=(-0.9, 1.05))
    arrow(ax, -1 + 0j, 6 + 0j, GRAY, 1)
    plot(ax, [0, 5], BLUE, 2.4)
    for j in range(6):
        ax.scatter(j, 0, s=50, facecolors='white' if j in (0, 5) else BLUE,
                   edgecolors=BLUE, zorder=6, lw=1.3)
        ax.text(j, -0.25, math(j), ha='center', va='top', fontsize=11)
    ax.text(0, 0.32, '$n\\alpha=0$', ha='center')
    ax.text(5, 0.32, '$n\\beta=5$', ha='center')
    ax.text(2.5, 0.73, '$\\alpha=0,\\ \\beta=1/12,\\ n=60$', ha='center')
    ax.text(2.5, -0.72, '$\\lceil n\\beta\\rceil-\\lfloor n\\alpha\\rfloor-1=4$',
            ha='center', fontsize=12)
    save(fig, 'open-interval')


def ptolemy():
    u, v = (0.31, 0.13)
    t = np.array([0, v, u, u + v]) + 0.14
    A, B, C, D = root(t)
    fig, axs = panels(2, (7.4, 3.1))
    ax = axs[0]
    circle(ax)
    plot(ax, [A, C], BLUE, 1.6)
    plot(ax, [B, D], BLUE, 1.6)
    for a, b, col in [(A, B, ORANGE), (B, C, GREEN), (C, D, ORANGE), (D, A, GREEN)]:
        plot(ax, [a, b], col, 1.55)
    for a, l in zip([A, B, C, D], 'ABCD'):
        vertex(ax, a, math(l), 1.11)
    for j, l in enumerate(['$v$', '$u-v$', '$v$', '$1-u-v$']):
        arc(ax, t[j], t[j + 1] if j < 3 else t[0] + 1, l, GRAY, 1.21, 1.36)
    setup(ax, (-1.51, 1.51), (-1.5, 1.5), "(a) Ptolemy's quadrilateral")
    ax = axs[1]
    circle(ax)
    A = -1 + 0j
    B = 1 + 0j
    C = root(0.15)
    Cp = C.conjugate()
    H = C.real + 0j
    plot(ax, [A, B], INK, 1.4)
    plot(ax, [A, C, B], BLUE, 1.6)
    plot(ax, [A, Cp, B], LIGHT, 0.9, '--')
    plot(ax, [C, Cp], ORANGE, 1.8)
    plot(ax, [H + 0.1, H + 0.1 + 0.1j, H + 0.1j], GRAY, 0.9)
    for a, l in [(A, 'A'), (B, 'B'), (C, 'C'), (Cp, "C'")]:
        vertex(ax, a, math(l))
    dot(ax, H, '$H$', -0.11 - 0.14j, GRAY, 12)
    setup(ax, title='(b) Doubling a chord')
    save(fig, 'ptolemy')


def fivefold_inversion():
    z, pairs, P, inds = fivefold_data()
    Q = 1 / P.conjugate()
    outer = [pairs[0]]
    for j in [1, 2]:
        a, b = pairs[j]
        a2, b2 = pairs[5 - j]
        if abs(z[a2] - z[a].conjugate()) > 1e-09:
            a2, b2 = (b2, a2)
        assert np.isclose(z[a2], z[a].conjugate()) and np.isclose(z[b2], z[b].conjugate())
        outer += [(a, b2), (a2, b)]
    assert all((on_line(Q, z[a], z[b]) for a, b in outer))
    fig, axs = panels(2, (7.4, 3.35))
    for ax, ps, p, title, colors in [(axs[0], pairs, P, '(a) Five selected chords', [INK, BLUE, ORANGE, ORANGE, BLUE]), (axs[1], outer, Q, '(b) Inverted chord pairs', [INK, BLUE, BLUE, ORANGE, ORANGE])]:
        circle(ax)
        # At this parameter the selected five lines extend to seven concurrent
        # lines. Show the two extra lines in gray, with the selected five in color.
        full = polygon(30)
        additional = [(2,22),(8,28)] if p == P else [(2,8),(22,28)]
        for a,b in additional:
            assert on_line(p,full[a],full[b])
            chord(ax,full[a],full[b],p,GRAY,.85)
            for i in (a,b):
                ax.scatter(full[i].real,full[i].imag,s=12,color=GRAY,zorder=4)
        for j, (a, b) in enumerate(ps):
            chord(ax, z[a], z[b], p, colors[j], 1.6)
        for j, idx in enumerate(inds):
            vertex(ax, z[j], math(idx), 1.13)
        dot(ax, p, '$P$' if p == P else '$Q$', 0.08 + 0.16j, ORANGE)
        setup(ax, (min(-1.3, p.real - 0.32), max(1.3, p.real + 0.32)), (-1.3, 1.3), title)
    save(fig, 'fivefold-inversion')

def rotation_chord():
    # The oriented chord B -> A is the image of OA by 1 - rho^j.
    A = 1+0j
    B = root(1/5)
    M = (A+B)/2
    T = A-B
    fig, axs = panels(2, (7.4, 3.1))
    ax = axs[0]
    circle(ax)
    plot(ax, [A,0,B], GRAY, 1.05)
    plot(ax, [0,M], GREEN, 1.15, '--')
    arrow(ax, B, A, BLUE, 2.2)
    arrow(ax, 0, T, BLUE, 1.6, '--')
    plot(ax, [T,A], LIGHT, 1, '--')
    for q,l in [(A,'A'),(B,'B')]:
        vertex(ax,q,math(l))
    dot(ax, 0, '$O$', -.12-.12j, GRAY)
    dot(ax, M, '$M$', -.1+.09j, GREEN)
    dot(ax, T, '$T$', .1-.09j, BLUE)
    ax.text(.38, -.34, r'$1-\rho^j$', color=BLUE, fontsize=12)
    ax.text(.2,.3,r'$\pi j/n$', color=GREEN)
    setup(ax, title='(a) Subtract two unit directions')
    ax = axs[1]
    arrow(ax,0,A,GRAY,1.35)
    arrow(ax,0,T,BLUE,2)
    arrow(ax,0,M,GREEN,1.4,'--')
    # Small circular arcs give the angles in radians on the illustration.
    plot(ax,.33*root(np.linspace(0,1/10,40)),GREEN,1.3)
    plot(ax,.52*root(np.linspace(1/10,-3/20,40)),GRAY,1.25)
    ax.text(.37,.17,r'$\pi j/n$',color=GREEN,fontsize=11)
    ax.text(.54,-.21,r'$\pi/2$',color=GRAY,fontsize=12)
    ax.text(1.07,.02,'$OA$',ha='left')
    ax.text(T.real+.06,T.imag-.12,'$OT$',color=BLUE)
    ax.text(M.real+.02,M.imag+.08,'$OM$',color=GREEN)
    ax.text(.03,-.17,'$O$')
    setup(ax,(-.25,1.35),(-1.18,.9), '(b) Rotation angle of the chord')
    save(fig,'rotation-chord')


def exterior_trident():
    z = polygon(24, .25)
    A,B,C = z[[0,8,14]]
    a,b,c = abs(B-C),abs(C-A),abs(A-B)
    D = z[23]
    JB = (a*A-b*B+c*C)/(a-b+c)
    JC = (a*A+b*B-c*C)/(a+b-c)
    assert on_line(JB,A,D) and on_line(JC,A,D)
    assert np.allclose([abs(D-C),abs(D-JB),abs(D-JC)],abs(D-B))
    fig, axs = panels(2,(7.4,3.45))
    for ax,P,label,title,col in [(axs[0],JB,'J_B','(a) B-excenter',BLUE),
                                (axs[1],JC,'J_C','(b) C-excenter',ORANGE)]:
        circle(ax)
        circle(ax,D,abs(D-B),GRAY,'--',.9)
        plot(ax,[A,B,C,A],INK,1.2)
        plot(ax,[B,D,C],GRAY,.8,'--')
        for v in [A,B,C]:
            w=P-v
            second=v-2*(v.conjugate()*w).real*w/abs(w)**2
            assert np.isclose(abs(second),1)
            chord(ax,v,second,P,col,1.5)
        for q,l in [(A,'A'),(B,'B'),(C,'C'),(D,"D'")]:
            vertex(ax,q,math(l),1.12)
        dot(ax,P,math(label),.13+.12j,col)
        setup(ax, (min(-1.48,P.real-.32),max(1.48,P.real+.32)),
              (min(-1.48,P.imag-.25),max(1.48,P.imag+.25)), title)
    save(fig,'exterior-trident')


def arc_example():
    # Exact arc numerators in §7.1; endpoints are labelled in ABCFED order.
    inds=[4,5,7,17,25,28]
    z=polygon(30)
    pairs=[(4,28),(5,25),(7,17)]
    P=concurrent(z,pairs)
    assert abs(P)>1
    fig,axs=panels(2,(7.4,3.55))
    ax=axs[0]
    circle(ax)
    ax.scatter(z.real,z.imag,s=7,color=GRAY)
    for pair,col in zip(pairs,[BLUE,ORANGE,GREEN]):
        chord(ax,z[pair[0]],z[pair[1]],P,col,1.65)
    for idx,l in zip(inds,'ABCFED'):
        vertex(ax,z[idx],math(l),1.11)
    for i,gap in enumerate([1,2,10,8,3,6]):
        t0=inds[i]/30
        arc(ax,t0,t0+gap/30,math(gap),GRAY,1.18,1.29)
    dot(ax,P,'$P$',.14+.13j,INK)
    setup(ax,(min(-1.42,P.real-.26),max(1.42,P.real+.26)),
          (min(-1.42,P.imag-.26),max(1.42,P.imag+.26)),'(a) Arc numerators (unit $1/30$)')
    ax=axs[1]
    blocks=[[15,45],[3,33],[57,27],[27,47,7],[33,13,53]]
    centers=[-1.15+.85j,0+.85j,1.15+.85j,-.65-.55j,.65-.55j]
    for block,center,col in zip(blocks,centers,[BLUE,ORANGE,ORANGE,GREEN,GREEN]):
        path=np.r_[0,np.cumsum(root(np.array(block)/60))]*.70
        assert abs(path[-1])<1e-10
        path+=center-(max(path.real)+min(path.real))/2-1j*(max(path.imag)+min(path.imag))/2
        for a,b in zip(path,path[1:]):
            arrow(ax,a,b,col,1.8)
        ax.text(center.real,center.imag-.50,','.join(map(str,block)),ha='center',fontsize=10,color=col)
    setup(ax,(-1.78,1.78),(-1.24,1.38),'(b) Closing blocks (unit $1/60$)')
    save(fig,'arc-example')


if __name__ == '__main__':
    for make in (intersection_types, cyclic_order, ceva_distance, rotation_chord, rotation_substitution, prime_orbits, reflection_inversion, trident, exterior_trident, edge_replacement, prime_slices, mirror_blocks, arc_example, shared_chords, open_interval, ptolemy, fivefold_inversion):
        make()
        print(make.__name__, flush=True)
    exterior_pencil = runpy.run_path(str(OUT.parents[2] / 'experiments/2026-12-22-elementary-exterior-pencil-figure.py'))
    exterior_pencil['main'](OUT / 'exterior-pencil')
    print('exterior_pencil', flush=True)
    for script, name in (
        ('2026-12-22-hexagon-compression-figures.py', 'hexagon-compression'),
        ('2026-12-22-elementary-boundary-figure.py', 'elementary-boundary-tangent'),
        ('2026-12-22-elementary-sparse-figure.py', 'elementary-three-chord-sorting'),
    ):
        generator = runpy.run_path(str(OUT.parents[2] / 'experiments' / script))
        generator['main'](OUT / name)
        print(name, flush=True)
