#!/usr/bin/env python3
"""Figures and multiplicity summaries for the regular four-polytopes."""
import csv
from collections import Counter
from itertools import combinations
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/"data"
ASSETS=ROOT/"papers"/"10-root-polytope-intersections"/"figures"


def summarize():
    counts=Counter()
    for name in ("rational-4-polytope-intersection-orbits.csv","coxeter-intersection-orbits.csv",
                 "120-cell-intersection-orbits.csv"):
        with (DATA/name).open(newline="") as stream:
            for r in csv.DictReader(stream):
                solid=r["solid"]
                if solid in ("icosahedron","dodecahedron"):
                    continue
                location=r.get("location") or ("interior" if r["inside_sphere"]=="1" else "outside")
                for label,column in [("all_vertex_lines","line_multiplicity"),
                                     ("diagonal_lines","diagonal_multiplicity")]:
                    k=int(r[column])
                    if k>=2:
                        counts[solid,label,location,k]+=int(r["orbit_size"])
    with (DATA/"regular-4-polytope-intersection-counts.csv").open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(["polytope","geometry","location","multiplicity","points"])
        for key,count in sorted(counts.items()):
            writer.writerow([*key,count])


def axis_figure():
    phi=(1+5**.5)/2
    fig,(ax,bx)=plt.subplots(1,2,figsize=(10.8,4.5),layout="constrained")
    angles=2*np.pi*np.arange(10)/10
    vertices=np.column_stack((np.cos(angles),np.sin(angles)))
    colors={phi**-2:"#296d98",phi**2:"#c86639"}
    for i,j in combinations(range(10),2):
        a,b=vertices[i],vertices[j]
        ax.plot([a[0],b[0]],[a[1],b[1]],color="#c4cbd1",linewidth=.65,zorder=1)
        if abs(b[1]-a[1])<1e-8:
            continue
        q=a-(a[1]/(b[1]-a[1]))*(b-a)
        for x,color in colors.items():
            if np.isclose(q[0],x) and i not in (0,5) and j not in (0,5):
                ax.plot([a[0],b[0],q[0]],[a[1],b[1],q[1]],color=color,lw=1.7,zorder=3)
    ax.axhline(0,color="#273345",lw=1)
    ax.scatter(vertices[:,0],vertices[:,1],color="#233447",s=14,zorder=4)
    for x,c in colors.items():
        ax.scatter([x],[0],color=c,s=47,zorder=5)
        ax.text(x,.11,r"$\phi^{-2}$" if x<1 else r"$\phi^2$",ha="center",color=c,fontsize=13)
    ax.set_aspect("equal")
    ax.set(xlim=(-1.1,2.85),ylim=(-1.1,1.1),title="One of six decagonal planes")
    ax.axis("off")

    radii=[1/(2*phi),phi**-2,.5,phi**-1,phi/2,phi,phi**2]
    multiplicities=[7,13,11,13,7,13,13]
    for x,k in zip(radii,multiplicities):
        c="#296d98" if x<1 else "#c86639"
        bx.vlines(x,0,k,color=c,lw=2)
        bx.scatter(x,k,color=c,s=36,zorder=3)
    bx.axvline(1,color="#81909d",ls="--",lw=1)
    bx.text(1,13.9,"circumsphere",ha="center",va="bottom",fontsize=9,color="#536372")
    bx.set(xlim=(.2,2.8),ylim=(0,15.5),xlabel="Distance from centre (unit circumradius)",
           ylabel="Incident vertex-join lines",title="600-cell · Every positive root ray")
    bx.set_yticks([0,7,11,13])
    bx.spines[["right","top"]].set_visible(False)
    bx.grid(axis="y",alpha=.17)
    fig.savefig(ASSETS/"600-cell-root-rays.pdf")
    plt.close(fig)


if __name__=="__main__":
    summarize()
    axis_figure()
