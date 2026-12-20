"""Illustrations for Paper IV and the interior-count section of Paper I (Matplotlib and NumPy)."""
from pathlib import Path
from fractions import Fraction as F
import csv
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"figures"
BLUE="#1d618d"
ORANGE="#c97b25"
SLATE="#668090"
INK="#172c3b"

def save(fig,name):
    fig.savefig(OUT/f"{name}.pdf",bbox_inches="tight",facecolor="white")
    fig.savefig(OUT/f"{name}.png",dpi=180,bbox_inches="tight",facecolor="white")
    plt.close(fig)

def families():
    t=F(1,12)
    samples=[
        ("A", (F(0),t,-t%1,F(1,2))),
        ("B", (F(0),F(1,6),F(5,6),F(2,3))),
        ("C", (F(0),2*t+F(1,3),t,F(1,3)-t)),
        ("D", (F(0),F(3,8),F(5,8),F(7,16))),
    ]
    fig,axes=plt.subplots(1,4,figsize=(12,3.25),layout="constrained")
    q=np.linspace(0,2*np.pi,400)
    for ax,(name,angles) in zip(axes,samples):
        pts=np.array([[math.cos(2*math.pi*a),math.sin(2*math.pi*a)] for a in angles])
        p=pts[0];u=pts[1]-p;r=pts[2];v=pts[3]-r
        lam,mu=np.linalg.solve(np.stack((u,-v),axis=1),r-p)
        P=p+lam*u
        assert np.linalg.norm(P)>1
        ax.plot(np.cos(q),np.sin(q),color=SLATE,lw=1.15)
        for j,col in ((0,BLUE),(2,ORANGE)):
            endpoints=pts[j:j+2]
            ax.plot(*endpoints.T,color=col,lw=2.3)
            ax.plot(*np.stack((P,endpoints[0])).T,color=col,lw=1.2,alpha=.65)
            ax.scatter(*endpoints.T,color=col,s=25,zorder=4,edgecolor="white",linewidth=.4)
        ax.scatter(*P,color=INK,s=33,zorder=5,edgecolor="white",linewidth=.65)
        ax.annotate("$P$",P,xytext=(5 if P[0]>=0 else -12,5),textcoords="offset points",color=INK,fontsize=10)
        ax.set_aspect("equal")
        ax.set_xlim(-1.95,1.95)
        ax.set_ylim(-1.4,1.4)
        ax.set_title(f"Family {name}",fontweight="normal",color=INK,fontsize=12)
        ax.axis("off")
        def term(a):
            return str(a.numerator) if a.denominator==1 else f"{a.numerator}/{a.denominator}"
        ax.text(.5,-.03,"; ".join(", ".join(term(t) for t in angles[j:j+2]) for j in (0,2)),
                transform=ax.transAxes,ha="center",va="top",fontsize=9,color=INK)
    save(fig,"totally-exterior-families")

def contributions():
    with (ROOT/"data/pr-direct-coefficients.csv").open() as f:
        table={(r["quantity"],int(r["divisor"])):int(r["constant"])
               for r in csv.DictReader(f)
               if r["quantity"] in {f"b{j}/n" for j in range(3,8)}
               and r["divisor"] in ("30","60")}
    fig,axes=plt.subplots(1,2,figsize=(9,3.3),layout="constrained")
    for ax,d in zip(axes,(30,60)):
        js=range(3,8)
        val=[(-1)**j*(j-1)*table[(f"b{j}/n",d)] for j in js]
        bars=ax.bar(list(js),val,color=[BLUE if t>0 else ORANGE for t in val],width=.65)
        ax.axhline(0,color=SLATE,lw=.8)
        ax.spines[["top","right","left"]].set_visible(False)
        ax.set_xticks(list(js),[f"$b_{j}$" for j in js])
        ax.tick_params(axis="both",length=0,labelsize=9)
        ax.bar_label(bars,fmt="%+d",padding=3,fontsize=9)
        ax.set_ylim(min(val)*1.24,max(val)*1.24)
        ax.set_title(f"$n\\delta_{{{d}}}$  coefficient  =  {sum(val)}",color=INK,fontsize=12)
        ax.set_ylabel("Signed contribution",fontsize=9,color=SLATE)
    save(fig,"pr-coefficient-contributions")

if __name__=="__main__":
    families()
    contributions()
