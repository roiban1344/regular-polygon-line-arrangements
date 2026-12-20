#!/usr/bin/env python3
"""Figures for Paper VII, using the explicit rank-three family and rank-four catalogue."""

from math import pi
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
BLUE, ORANGE, GRID, INK = '#176aab', '#c45116', '#dce4eb', '#22344a'


def circle(ax, n, a, b, added=(), labels=True):
    theta = 2*pi*np.arange(n)/n
    ax.plot(np.cos(np.linspace(0,2*pi,400)),np.sin(np.linspace(0,2*pi,400)),color=GRID)
    ax.scatter(np.cos(theta),np.sin(theta),s=14,color=GRID)
    for S,col,marker in ((a,BLUE,'o'),(b,ORANGE,'s')):
        regular = [k for k in S if k not in added]
        t = theta[regular]
        ax.scatter(np.cos(t),np.sin(t),color=col,marker=marker,s=24 if n>120 and len(S)>10 else 54,zorder=3)
        for k in regular if labels else ():
            ax.text(1.19*np.cos(theta[k]),1.19*np.sin(theta[k]),str(k),
                    ha='center',va='center',color=col,fontsize=9)
        for k in set(S)&set(added):
            t = theta[k]
            ax.scatter(np.cos(t),np.sin(t),s=110,marker=marker,facecolor='white',
                       edgecolor=col,linewidth=2,zorder=4)
            ax.text(1.19*np.cos(t),1.19*np.sin(t),str(k),
                    ha='center',va='center',color=col,weight='bold',fontsize=10)
    ax.set(xlim=(-1.35,1.35),ylim=(-1.35,1.35),aspect='equal')
    ax.axis('off')


def save(fig,name):
    fig.tight_layout()
    for ext in ('png','pdf'):
        fig.savefig(ROOT/'figures'/f'{name}.{ext}',dpi=200,bbox_inches='tight',facecolor='white')
    plt.close(fig)


def main():
    plt.rcParams.update({'font.size':11,'font.family':'DejaVu Sans','text.color':INK,
                         'axes.labelcolor':INK,'axes.edgecolor':GRID,'pdf.fonttype':42})
    fig,axes = plt.subplots(1,3,figsize=(9,3.1))
    for ax,n,t in zip(axes,(10,14,18),(1,2,4)):
        a = [0,t,n//2-t]
        b = [(x+n//2)%n for x in a]
        circle(ax,n,a,b)
        ax.set_title(rf'$n={n},\quad t={t}/{n}$')
    save(fig,'rank-three-family')

    fig,axes = plt.subplots(1,3,figsize=(9,3.1))
    circle(axes[0],10,[0,1,3,4],[5,6,8,9])
    axes[0].set_title('Rank 4, $n=10$')
    circle(axes[1],20,[0,2,6,8,9],[10,12,16,18,19],(9,19))
    axes[1].set_title('Rank 5, $n=20$')
    circle(axes[2],20,[0,2,6,8,19],[9,10,12,16,18],(9,19))
    axes[2].set_title('Other rank-5 extension')
    save(fig,'rank-four-degree-lift')

    fig,axes = plt.subplots(1,3,figsize=(9,3.1))
    a = [0,60]
    b = [66,72,75,80,90,100,102,120,132,138,144,150,165,174,180,200,204,
         216,220,240,246,255,270,276,282,288,300,318,320,330,340,345,348,354]
    circle(axes[0],360,a,b,labels=False)
    axes[0].set_title('2 + 34 points, $n=360$')
    circle(axes[1],60,[0,10,20],[22,25,30,34,40,46,50,55,58],labels=False)
    axes[1].set_title('3 + 9 points, $n=60$')
    circle(axes[2],42,[0,1,3,11,16],[21,22,24,32,37,41],labels=False)
    axes[2].set_title('5 + 6 points, $n=42$')
    save(fig,'asymmetric-extremal')


if __name__=='__main__':
    main()
