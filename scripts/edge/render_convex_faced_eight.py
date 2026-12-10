"""Illustrate the integer eight-face example; not a proof input."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
from mpl_toolkits.mplot3d.art3d import Poly3DCollection

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'docs/figures/convex_faced_eight'
V = np.array([[-4,-1,0],[0,1,-4],[0,1,4],[4,-1,0],
              [-1,0,1],[-1,0,-1],[1,0,1],[1,0,-1]], dtype=float)
F = [[0,4,5],[1,2,6,7],[3,6,7],[0,3,6,4],
     [0,3,7,5],[1,5,7],[1,2,4,5],[2,4,6]]
# Display y vertically, with a proper rotation of the coordinates.
P = np.c_[V[:,0],-V[:,2],V[:,1]]
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':12})
fig = plt.figure(figsize=(13,5.7), facecolor='white')
ax = fig.add_subplot(1,2,1,projection='3d')
colors = ['#b4dbe5' if len(f)==3 else '#2b819a' for f in F]
mesh=Poly3DCollection([P[f]for f in F],facecolors=colors,
                     edgecolors='#173744',linewidths=1.25,alpha=1)
ax.add_collection3d(mesh)
for i,p in enumerate(P):
    offset=np.array([0.,0.,.17 if i>=4 else .12])
    ax.text(*(p+offset),str(i),color='#102c38',fontsize=12,ha='center',
            va='center',bbox={'facecolor':'white','alpha':.85,'edgecolor':'none','pad':.8})
ax.set(xlim=(-4.4,4.4),ylim=(-4.4,4.4),zlim=(-1.5,1.5))
ax.set_box_aspect((8.8,8.8,3))
ax.view_init(elev=28,azim=-58)
ax.set_axis_off()
ax.set_title('Eight intact convex faces',fontweight='bold',pad=12)
ax.text2D(.5,-.02,'8 vertices · 14 edges · integer coordinates',
          transform=ax.transAxes,ha='center',color='#37515b')

ax2=fig.add_subplot(1,2,2)
xy={4:(-1,1),5:(1,1),7:(1,-1),6:(-1,-1),
    0:(0,2.25),1:(2.25,0),3:(0,-2.25),2:(-2.25,0)}
cycle=[4,5,7,6];tips=[0,1,3,2]
for i,(u,w)in enumerate(zip(cycle,tips)):
    v=cycle[(i+1)%4]
    ax2.add_patch(Polygon([xy[u],xy[w],xy[v]],closed=True,
                         facecolor='#edf5f7',edgecolor='none'))
    for a,b in [(u,v),(u,w),(w,v)]:
        ax2.plot(*zip(xy[a],xy[b]),color='#b7c9ce',lw=1.8,zorder=2)
    path=[u,w,v]if i%2==0 else[u,v]
    ax2.plot(*zip(*(xy[x]for x in path)),color='#c14536',lw=3.4,zorder=3)
for i,p in xy.items():
    ax2.scatter(*p,s=38,color='#173744',zorder=4)
    delta=np.array(p);delta=delta/np.linalg.norm(delta)*.22
    ax2.text(*(np.array(p)+delta),str(i),ha='center',va='center',fontsize=12,color='#173744')
ax2.text(0,.15,'A cut edge',ha='center',color='#8b3026',fontsize=12)
ax2.text(0,-.15,'or both detour edges',ha='center',color='#8b3026',fontsize=12)
ax2.set(xlim=(-2.75,2.75),ylim=(-2.75,2.75),aspect='equal')
ax2.axis('off')
ax2.set_title('Every allowed cut pattern contains a cycle',fontweight='bold',pad=12)
ax2.text(.5,-.02,'One of the 16 forced cycles is shown in red.',
         transform=ax2.transAxes,ha='center',color='#37515b')
fig.subplots_adjust(left=.02,right=.98,bottom=.13,top=.90,wspace=.08)
fig.text(.5,.035,'Four triangles connect the middle square to four distinct tips. '
         'The two remaining edges are omitted from the cut diagram.',
         ha='center',fontsize=10,color='#526771')
OUT.parent.mkdir(parents=True,exist_ok=True)
fig.savefig(OUT.with_suffix('.png'),dpi=180,facecolor='white')
fig.savefig(OUT.with_suffix('.svg'),facecolor='white')
svg = OUT.with_suffix('.svg')
svg.write_text('\n'.join(line.rstrip() for line in svg.read_text().splitlines()) + '\n')
print(OUT.with_suffix('.png'))
