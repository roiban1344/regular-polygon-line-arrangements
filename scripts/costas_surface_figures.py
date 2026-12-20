#!/usr/bin/env python3
"""Figures for Papers VII and VIII."""
import csv
from pathlib import Path
from math import pi

import matplotlib.pyplot as plt
import numpy as np

ROOT=Path(__file__).resolve().parents[1]
BLUE,ORANGE,GRID,INK='#176aab','#c45116','#dce4eb','#22344a'


def save(fig,name):
    for ext in ('png','pdf'):
        fig.savefig(ROOT/'figures'/f'{name}.{ext}',dpi=200,bbox_inches='tight',facecolor='white')
    plt.close(fig)


def main():
    plt.rcParams.update({'font.size':11,'font.family':'DejaVu Sans','text.color':INK,
                         'axes.labelcolor':INK,'axes.edgecolor':GRID,'pdf.fonttype':42})
    A=[16,17,19,27,32,36];B=[(a+21)%42 for a in A]
    fig,(ax,bx)=plt.subplots(1,2,figsize=(8.9,3.9),gridspec_kw={'width_ratios':[1,1.15]})
    for S,col,mark in ((A,BLUE,'o'),(B,ORANGE,'s')):
        ax.scatter([x%6 for x in S],[x%7 for x in S],s=54,c=col,marker=mark,zorder=3)
    for j in range(6):
        ax.text(j,.55,str(pow(5,j,7)),ha='center',va='top',color=BLUE,fontsize=9)
    ax.set_xlim(-.5,5.5);ax.set_ylim(.1,6.5);ax.set_xticks(range(6));ax.set_yticks(range(1,7));ax.grid(color=GRID)
    ax.set_xlabel('Exponent j (mod 6)');ax.set_ylabel('Residue in F7');ax.set_title('Welch graphs: $5^j$ and $-5^j$')
    x=np.linspace(0,2*pi,420);bx.plot(np.cos(x),np.sin(x),color=GRID,lw=1.5)
    th=2*pi*np.arange(42)/42;bx.scatter(np.cos(th),np.sin(th),c=GRID,s=8,zorder=2)
    for S,col,mark in ((A,BLUE,'o'),(B,ORANGE,'s')):
        th=2*pi*np.array(S)/42;bx.scatter(np.cos(th),np.sin(th),c=col,marker=mark,s=43,zorder=3,edgecolor='white',linewidth=.6)
        for j,t in zip(S,th):bx.text(1.16*np.cos(t),1.16*np.sin(t),str(j),ha='center',va='center',fontsize=8,color=col)
    bx.set_xlim(-1.35,1.35);bx.set_ylim(-1.35,1.35);bx.set_aspect('equal');bx.axis('off');bx.set_title('The same residues on the 42-gon')
    fig.tight_layout();save(fig,'costas-rank-six')

    with (ROOT/'data/surface-generation-ranks.csv').open() as s:
        rows=[r for r in csv.DictReader(s) if int(r['degree'])<=120]
    n=np.array([int(r['degree']) for r in rows]);b=np.array([int(r['signed_hodge_module_rank']) for r in rows]);
    fixed=b-np.array([int(r['surface_rank']) for r in rows]);lift=b-np.array([int(r['surface_rank_allowing_lifts']) for r in rows]);
    fig,ax=plt.subplots(figsize=(9.0,3.6));ax.bar(n,lift,color=BLUE,width=.78,label='After allowing lifts');ax.bar(n,fixed-lift,bottom=lift,color=ORANGE,width=.78,label='Additional obstruction at fixed degree');
    for q in (33,39,99,117):
        j=np.where(n==q)[0][0]
        if fixed[j]>lift[j]:ax.annotate(str(q),(q,fixed[j]),xytext=(0,5),textcoords='offset points',ha='center',color=ORANGE,fontsize=9)
    ax.set_xlabel('Fermat degree');ax.set_ylabel('Rank deficiency');ax.set_xticks(np.arange(0,121,10));ax.set_xlim(1,121);ax.grid(axis='y',color=GRID);ax.set_axisbelow(True);ax.spines[['top','right']].set_visible(False);ax.legend(frameon=False,loc='upper left');fig.tight_layout();save(fig,'surface-generation-deficiency')

if __name__=='__main__':main()
