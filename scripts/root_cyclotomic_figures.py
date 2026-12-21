"""Reproduce vector figures for paper drafts using their proof data."""
import csv
import runpy
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ROOT / "papers"
ROOT_FIG = PAPERS / "10-root-polytope-intersections" / "figures"
CYC_FIG = PAPERS / "11-cyclotomic-intersections" / "figures"
BLUE, ORANGE, GREEN, PURPLE = "#2166ac", "#b35806", "#1b7837", "#762a83"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10, "pdf.fonttype": 42,
                     "axes.spines.top": False, "axes.spines.right": False})


def polygon(n, radius=1):
    angle = 2 * np.pi * np.arange(n) / n
    return radius * np.column_stack((np.cos(angle), np.sin(angle)))


def crossing(a, b, c, d):
    matrix = np.column_stack((b-a, c-d))
    if abs(np.linalg.det(matrix)) < 1e-10:
        return None
    t, _ = np.linalg.solve(matrix, c-a)
    return a + t * (b-a)


def plot_a2():
    vertices = polygon(6, np.sqrt(2))
    lines = list(combinations(range(6), 2))
    points = {}
    for (a,b),(c,d) in combinations(lines, 2):
        if len({a,b,c,d}) < 4:
            continue
        p = crossing(vertices[a], vertices[b], vertices[c], vertices[d])
        if p is not None:
            points[tuple(np.round(p, 9))] = p
    classes = {0: [], .5: [], 2/3: [], 6: [], 14: []}
    for p in points.values():
        radius = float(p @ p)
        key = min(classes, key=lambda q: abs(q-radius))
        assert abs(key-radius)<1e-7
        classes[key].append(p)
    assert [len(v) for v in classes.values()] == [1, 6, 6, 6, 12]
    fig, axes = plt.subplots(1, 2, figsize=(9.0,4.5))
    fig.subplots_adjust(left=.01,right=.99,bottom=.12,top=.92,wspace=.10)
    colors = ["#222222", BLUE, GREEN, ORANGE, PURPLE]
    labels = [r"$q=0$", r"$q=1/2$", r"$q=2/3$", r"$q=6$", r"$q=14$"]
    for ax, limit in zip(axes, (1.65, 4.05)):
        ax.add_patch(plt.Circle((0,0),np.sqrt(2),fill=False,ls="--",color=".6",lw=.9))
        for a,b in lines:
            direction = vertices[b]-vertices[a]
            direction /= np.linalg.norm(direction)
            end = np.array([vertices[a]-9*direction,vertices[b]+9*direction])
            ax.plot(*end.T,color=".75",lw=.55,zorder=0)
        ax.plot(*np.vstack((vertices,vertices[0])).T,color=".30",lw=1.2)
        ax.scatter(*vertices.T,s=22,facecolor="white",edgecolor="black",zorder=4)
        for (q,pts),color,label in zip(classes.items(),colors,labels):
            if pts and np.sqrt(q) < limit:
                ax.scatter(*np.array(pts).T,s=25,color=color,label=label,zorder=5)
        ax.set(xlim=(-limit,limit),ylim=(-limit,limit),aspect="equal")
        ax.set_axis_off()
    axes[0].set_title("Interior",pad=5)
    axes[1].set_title("All finite intersections",pad=5)
    handles, legend_labels = axes[1].get_legend_handles_labels()
    fig.legend(handles,legend_labels,loc="lower center",bbox_to_anchor=(.5,.01),ncol=5,frameon=False,fontsize=9)
    fig.savefig(ROOT_FIG / "a2-intersections.pdf",bbox_inches="tight")
    plt.close(fig)


def draw_trapezoid(ax,n,quad,limits):
    vertices = polygon(n)
    a,b,c,d = quad
    ordered=sorted(quad)
    # The convex quadrilateral has just one crossing of diagonals and one
    # crossing on the extension of nonparallel opposite sides.
    pairings=[((ordered[0],ordered[2]),(ordered[1],ordered[3])),
              ((ordered[0],ordered[1]),(ordered[2],ordered[3])),
              ((ordered[0],ordered[3]),(ordered[1],ordered[2]))]
    ax.add_patch(plt.Circle((0,0),1,fill=False,color=".75",lw=.8))
    ax.scatter(*vertices.T,s=13,c=".60",zorder=3)
    polygon_pts=np.array([vertices[i] for i in ordered+[ordered[0]]])
    ax.plot(*polygon_pts.T,color=".44",lw=1.0,zorder=1)
    finite=0
    for first, second in pairings:
        p=crossing(*(vertices[i] for i in (*first,*second)))
        if p is None:
            for chord in (first, second):
                ax.plot(*(vertices[list(chord)]).T,color=".35",lw=1.8,ls=":")
            continue
        finite+=1
        inside=np.linalg.norm(p)<1
        color=BLUE if inside else ORANGE
        for chord in (first,second):
            seg=vertices[list(chord)]
            ax.plot(*seg.T,color=color,lw=1.65)
            if not inside:
                near=seg[np.argmin(np.linalg.norm(seg-p,axis=1))]
                ax.plot(*np.vstack((near,p)).T,color=color,lw=1.3,ls="--")
        ax.scatter(*p,s=42,color=color,zorder=5,edgecolor="white",linewidth=.5)
        ax.annotate(r"$P_{\rm in}$" if inside else r"$P_{\rm out}$",p,
                    xytext=(5,5),textcoords="offset points",color=color,fontsize=10)
    assert finite==2
    for i in quad:
        v=vertices[i]
        ax.scatter(*v,s=26,c="black",zorder=4)
        ax.annotate(str(i),v,xytext=(v[0]*10,v[1]*10),textcoords="offset points",
                    ha="center",va="center",fontsize=9)
    ax.set(xlim=limits[0],ylim=limits[1],aspect="equal")
    ax.set_axis_off()


def plot_trapezoids():
    fig,axes=plt.subplots(1,2,figsize=(9.2,4.7),constrained_layout=True)
    draw_trapezoid(axes[0],30,(3,5,10,12),((-1.15,1.15),(-1.15,1.65)))
    draw_trapezoid(axes[1],24,(0,1,7,8),((-1.2,1.65),(-1.2,1.65)))
    axes[0].set_title(r"$n=30, K=\mathbb{Q}(\sqrt{5})$")
    axes[1].set_title(r"$n=24, K=\mathbb{Q}(\sqrt{6})$")
    fig.savefig(CYC_FIG / "mixed-trapezoids.pdf",bbox_inches="tight")
    plt.close(fig)



def plot_tensor_directions():
    """Show the two real direction factors of the twisted conductor-40 model."""
    fig, axes = plt.subplots(1, 3, figsize=(9.1, 3.3), constrained_layout=True)
    colors = {0: BLUE, 1: ORANGE}

    vertices = polygon(40)
    ax = axes[0]
    ax.add_patch(plt.Circle((0, 0), 1, fill=False, color=".75", lw=.8))
    ax.scatter(*vertices.T, s=9, color=".70")
    selected = [5, 8, 32, 35]
    ax.plot(*vertices[selected + [selected[0]]].T, color=".40", lw=.9)
    ax.plot(*vertices[[5, 32]].T, color=".25", lw=1.25)
    ax.plot(*vertices[[8, 35]].T, color=".25", lw=1.25)
    for j in (5, 35, 8, 32):
        ax.scatter(*vertices[j], s=34, color=colors[j % 2], zorder=3)
    point = crossing(*(vertices[j] for j in (5, 32, 8, 35)))
    ax.scatter(*point, s=25, color="black", zorder=4)
    ax.set_title("A mixed trapezoid", fontsize=10)

    for ax, n, factor in ((axes[1], 8, "w"), (axes[2], 5, "u")):
        for parity in (0, 1):
            if factor == "w":
                angles = [2*np.pi*k/n for k in range(parity, n//2, 2)]
            else:
                angles = [2*np.pi*j/n - parity*np.pi/2 for j in range(n)]
            for angle in angles:
                v = np.array([np.cos(angle), np.sin(angle)])
                ax.plot(*np.vstack((-v, v)).T, color=colors[parity], lw=1.55,
                        solid_capstyle="round")
        ax.scatter([0], [0], color=".25", s=10, zorder=4)
        ax.set_title(r"$" + factor + r"$-directions", fontsize=11)
    for ax in axes:
        ax.set(xlim=(-1.12, 1.12), ylim=(-1.12, 1.12), aspect="equal")
        ax.set_axis_off()
    handles = [plt.Line2D([0], [0], color=colors[k], lw=2, label=label)
               for k, label in ((0, "Even"), (1, "Odd"))]
    axes[2].legend(handles=handles, loc="lower right", bbox_to_anchor=(1.03, -.07),
                   ncol=2, frameon=False, fontsize=8)
    fig.savefig(CYC_FIG / "tensor-directions.pdf", bbox_inches="tight")
    plt.close(fig)


def plot_lifts():
    with (ROOT/"data/e8-h4-projected-orbits.csv").open() as source:
        rows=list(csv.DictReader(source))
    fig, ax=plt.subplots(figsize=(7.5,4.4),constrained_layout=True)
    styles={"e8_intersection":(BLUE,"o","$E_8$ intersection"),
            "outer_vertex":(ORANGE,"^","Outer-shell vertex"),
            "projection_only":(".5","x","Projection only")}
    for category,(color,marker,label) in styles.items():
        chosen=[r for r in rows if r["lift_type"]==category]
        x=[float(Fraction(r["h4_squared_norm_a"]))+np.sqrt(5)*float(Fraction(r["h4_squared_norm_b"])) for r in chosen]
        y=[float(Fraction(r["e8_squared_norm"])) for r in chosen]
        if marker=="x":
            ax.scatter(x,y,marker=marker,color=color,label=label,s=32,zorder=4)
        else:
            ax.scatter(x,y,marker=marker,facecolor=color,edgecolor="white",linewidth=.6,label=label,s=45,zorder=5)
    for q in (0, .5, 2/3, 1, 6, 14):
        ax.axhline(q,color=".90",lw=.7,zorder=0)
    ax.axvline(1,color=".55",lw=.9,ls="--")
    # Symlog preserves the origin and separates low and high squared radii.
    ax.set_xscale("symlog",linthresh=.25)
    ax.set_yscale("symlog",linthresh=.5)
    ax.set_xlabel(r"Squared radius in the unit $H_4$ model")
    ax.set_ylabel(r"Squared radius under the $E_8$ trace metric")
    ax.set_xticks([0,.25,.5,1,2,5,10,20],["0","1/4","1/2","1","2","5","10","20"])
    ax.set_yticks([0,.5,1,2,4,6,10,14],["0","1/2","1","2","4","6","10","14"])
    ax.set_xlim(-.015, max(float(Fraction(r["h4_squared_norm_a"]))+np.sqrt(5)*float(Fraction(r["h4_squared_norm_b"])) for r in rows)*1.2)
    ax.set_ylim(-.03, max(float(Fraction(r["e8_squared_norm"])) for r in rows)*1.2)
    ax.legend(loc="lower left",bbox_to_anchor=(0,1.01),ncol=3,frameon=False,fontsize=9)
    fig.savefig(CYC_FIG / "e8-h4-lift-orbits.pdf",bbox_inches="tight")
    plt.close(fig)


def plot_sevenfold_lift():
    """Highlight exactly the three K5-qualifying lines at a 30-gon sevenfold point."""
    source = runpy.run_path(str(ROOT/'verify/cyclotomic_parameter_counts.py'))
    field = source['Cyclotomic'](30)
    with (ROOT/'data/fu-sevenfold-orbits.csv').open() as stream:
        rows = {r['position']: r for r in csv.DictReader(stream) if r['primitive_degree']=='30'}
    fig, axes = plt.subplots(1, 2, figsize=(7.8,3.6), constrained_layout=True)
    golden = (1+np.sqrt(5))/2
    vertices = polygon(30)
    for ax, position, t in zip(axes, ('inside','outside'), (1/golden,golden)):
        chords = [tuple(map(int,entry.split('-'))) for entry in rows[position]['chords'].split()]
        diameter = next((a,b) for a,b in chords if (b-a)%30 == 15)
        qualified = set()
        for a,b in chords:
            c,d = next((c,d) for c,d in chords if (a,b) != (c,d))
            denominator = field.denominator(field.cross_terms(a,b,c,d))
            parameter = field.parameter(field.cross_terms(a,c,c,d),denominator)
            if parameter is not None:
                assert parameter[1] != 0
                qualified.add((a,b))
        assert len(qualified) == 3 and diameter in qualified
        assert all((j-diameter[0])%3 == 0 for chord in qualified for j in chord)
        p = np.array([t,0.])
        ax.plot(*np.vstack((vertices,vertices[0])).T,color='.75',lw=.8)
        ax.scatter(*vertices.T,c='.55',s=10,zorder=3)
        for a,b in sorted(chords, key=lambda line: line in qualified):
            segment = vertices[[(a-diameter[0])%30,(b-diameter[0])%30]]
            keeps = (a,b) in qualified
            color, weight = (BLUE,2.0) if keeps else ('#b0b0b0',1.1)
            ax.plot(*segment.T,c=color,lw=weight,zorder=2 if keeps else 1)
            if position == 'outside':
                close = min(segment,key=lambda v: np.linalg.norm(v-p))
                ax.plot(*np.vstack((close,p)).T,c=color,lw=weight,ls='--',zorder=2 if keeps else 1)
        ax.scatter(*p,s=42,c=BLUE,edgecolor='white',linewidth=.5,zorder=4)
        ax.set(xlim=(-1.1,1.8),ylim=(-1.1,1.1),aspect='equal')
        ax.set_axis_off()
        ax.set_title(r'$r=\phi^{-1}$' if position == 'inside' else r'$r=\phi$')
    handles = [plt.Line2D([0],[0],c=BLUE,lw=2,label=r'$K_5$ (3)'),
               plt.Line2D([0],[0],c='#b0b0b0',lw=1.1,label='4 further lines')]
    fig.legend(handles=handles,loc='lower center',ncol=2,frameon=False,fontsize=9)
    fig.savefig(CYC_FIG/'sevenfold-lift.pdf')
    fig.savefig(ROOT/'figures/sevenfold-lift.png',dpi=180)
    plt.close(fig)


if __name__=="__main__":
    plot_a2()
    plot_trapezoids()
    plot_tensor_directions()
    plot_lifts()
    plot_sevenfold_lift()
