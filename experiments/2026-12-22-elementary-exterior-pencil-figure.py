"""The seven exterior secants of a regular 30-gon and their interior fan."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
N = 30
COLORS = ["#2166ac", "#0f887a", "#b78615", "#b84d43", "#8263a8"]
INK = "#303c47"


def p(i):
    t = 2*np.pi*i/N
    return np.array([np.cos(t), np.sin(t)])


def intersect(a,b,c,d):
    a,b,c,d = map(p, (a,b,c,d))
    return a+np.linalg.solve(np.column_stack((b-a,c-d)),c-a)[0]*(b-a)


def circle(ax):
    t = np.linspace(0,2*np.pi,361)
    ax.plot(np.cos(t),np.sin(t),color="#b9c2cb",lw=1)
    pts = np.array([p(i) for i in range(N)])
    ax.scatter(pts[:,0],pts[:,1],s=6,color="#b9c2cb",zorder=2)
    ax.set_aspect("equal")
    ax.axis("off")


def label(ax, i, text, offset):
    xy = p(i)
    ax.scatter(*xy,s=24,color=INK,zorder=6)
    ax.annotate(text,xy=xy,xytext=xy+offset,ha="center",va="center",fontsize=11,
                arrowprops=dict(arrowstyle="-",color=INK,lw=.7))


def segment(ax, a,b,color,lw=1.6):
    ax.plot([a[0],b[0]],[a[1],b[1]],color=color,lw=lw)


def interiors(ax, zoom=False):
    pairs = [(7,9),(8,13),(9,17),(10,20),(11,22)]
    circle(ax)
    segment(ax,p(0),p(6),INK,2.2)
    points = []
    for (s,r),color in zip(pairs,COLORS):
        segment(ax,p(4),p(s),color)
        segment(ax,p(5),p(r),color)
        cut=intersect(0,6,4,s)
        assert np.linalg.norm(cut-intersect(0,6,5,r))<1e-9
        ax.scatter(*cut,color=color,s=23,zorder=8,edgecolor="white",linewidth=.4)
        points.append(cut)
    if zoom:
        for i,(cut,color) in enumerate(zip(points,COLORS),1):
            ax.annotate(str(i),xy=cut,xytext=(cut[0]+.043,cut[1]+.032),
                        fontsize=11,color=color,ha="center",va="center",
                        arrowprops=dict(arrowstyle="-",color=color,lw=.9))
        ax.set(xlim=(.315,.55),ylim=(.685,.96))
    else:
        label(ax,0,"$X$",(.12,-.08));label(ax,4,"$V$",(.19,.11))
        label(ax,5,"$U$",(.05,.19));label(ax,6,"$T$",(-.13,.16))
        ax.set(xlim=(-1.16,1.32),ylim=(-1.12,1.29))


def main(path=None):
    fig,axes=plt.subplots(1,3,figsize=(10.5,4.25),gridspec_kw={"width_ratios":[1.06,1.05,.72]})
    fig.subplots_adjust(left=.02,right=.98,bottom=.13,top=.88,wspace=.14)
    ax=axes[0];circle(ax)
    q=intersect(0,27,1,25)
    for a,b,color in [(0,27,INK),(1,25,INK),*[(a,b,color) for (a,b),color in zip([(2,22),(3,18),(4,14),(5,11),(6,9)],COLORS)]]:
        assert np.linalg.norm(np.cross(np.r_[p(b)-p(a),0],np.r_[q-p(a),0]))<1e-8
        segment(ax,p(a),p(b),color)
        ax.plot([p(a)[0],q[0]],[p(a)[1],q[1]],color=color,lw=1.3,ls="--")
    label(ax,0,"$A$",(.02,-.16));label(ax,1,"$B$",(.18,-.03))
    label(ax,25,"$E$",(.06,-.13));label(ax,27,"$D$",(.15,-.08))
    ax.scatter(*q,s=34,color=INK,zorder=8);ax.text(q[0]+.08,q[1]+.04,"$Q$",fontsize=12)
    ax.set(xlim=(-1.19,1.58),ylim=(-1.15,1.22))
    ax.set_title("Seven exterior secants",fontsize=12)
    interiors(axes[1]);axes[1].set_title("One common interior chord",fontsize=12)
    interiors(axes[2],True);axes[2].set_title("Five triple points",fontsize=12)
    fig.text(.5,.055,"Regular 30-gon: fix two secants, then each remaining secant gives one point on XT.",ha="center",fontsize=11,color=INK)
    if path is None:
        path=ROOT/"papers/15-elementary-polygon-intersections/figures/elementary-exterior-pencil"
    fig.savefig(path.with_suffix(".pdf"),bbox_inches="tight")
    fig.savefig(path.with_suffix(".png"),dpi=180,bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    main()
