"""Draw the integer-coordinate vertex-ununfoldable truncated tetrahedron.

The drawing is illustrative. The boundary and obstruction proofs use exact
coordinates and inequalities, not the image or this program.
"""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
from matplotlib.patches import Patch

HERE=Path(__file__).resolve().parent
V={}
for s in (-1,1):
    V[f'G{s}']=(0,48*s,8)
    V[f'K{s}']=(48*s,0,-8)
    for t in (-1,1):
        V[f'A{s},{t}']=(3*s,5*t,2)
        V[f'E{s},{t}']=(5*s,3*t,-2)
F={}
for s in (-1,1):
    F[f'Q{s}']=[f'G1',f'G-1',f'E{s},-1',f'A{s},-1',f'A{s},1',f'E{s},1']
    F[f'S{s}']=[f'K{s}',f'A{s},1',f'A{s},-1']
for t in (-1,1):
    F[f'R{t}']=[f'K-1',f'K1',f'A1,{t}',f'E1,{t}',f'E-1,{t}',f'A-1,{t}']
    F[f'T{t}']=[f'G{t}',f'E1,{t}',f'E-1,{t}']

def clip_window(points, limit=8):
    """Clip the planar polygon to the central x/y observation window."""
    out=list(points)
    for axis,sign in ((0,1),(0,-1),(1,1),(1,-1)):
        incoming=out;out=[]
        for i,p in enumerate(incoming):
            q=incoming[(i+1)%len(incoming)]
            fp=limit-sign*p[axis];fq=limit-sign*q[axis]
            if fp>=0:out.append(p)
            if (fp<0<fq) or (fq<0<fp):out.append(p+fp/(fp-fq)*(q-p))
    return np.array(out)

def draw(ax, zoom=False):
    for name,cycle in F.items():
        points=np.array([V[k] for k in cycle],dtype=float)
        if zoom:points=clip_window(points)
        light=name[0] in 'QT'
        color='#6D9FC4' if light else '#D99A66'
        poly=Poly3DCollection([points],facecolors=color,edgecolors='#293746',
                             linewidths=.9,alpha=.82,zsort='average')
        ax.add_collection3d(poly)
    p=np.array([v for k,v in V.items() if not zoom or k[0] in 'AE'],dtype=float)
    ax.scatter(p[:,0],p[:,1],p[:,2],s=12,color='#263441',depthshade=False)
    ax.view_init(elev=37,azim=-53)
    ax.set_proj_type('ortho')
    if zoom:
        ax.set(xlim=(-8,8),ylim=(-8,8),zlim=(-6,6))
        ax.set_box_aspect((1,1,.75))
        ax.set_title('The eight mixed vertices',fontsize=12,pad=4)
    else:
        ax.set(xlim=(-51,51),ylim=(-51,51),zlim=(-12,12))
        ax.set_box_aspect((1,1,.32),zoom=1.12)
        for k,label in [('G1','G+'),('G-1','G−'),('K1','K+'),('K-1','K−')]:
            x,y,z=V[k]
            ax.text(x,y,z+1.3,label,size=10,color='#172D40',ha='center')
        ax.set_title('Union of two tetrahedra',fontsize=12,pad=4)
    ax.set_axis_off()

fig=plt.figure(figsize=(12,5.8),facecolor='white')
ax=fig.add_subplot(121,projection='3d');draw(ax)
ax=fig.add_subplot(122,projection='3d');draw(ax,True)
fig.suptitle('A vertex-ununfoldable polyhedron with 12 vertices and 8 faces',
             fontsize=16,fontweight='bold',x=.06,ha='left',y=.97)
fig.text(.06,.91,'Four concave hexagons + four triangles · Truncated-tetrahedron incidence',
         fontsize=10,color='#52677D')
fig.legend(handles=[Patch(facecolor='#6D9FC4',edgecolor='#293746',label='Light faces: Q±, T±'),
                    Patch(facecolor='#D99A66',edgecolor='#293746',label='Dark faces: R±, S±')],
           loc='lower center',bbox_to_anchor=(.5,.045),ncol=2,frameon=False,fontsize=10)
fig.text(.06,.025,'Every original light–dark vertex connection forces overlapping face interiors.',
         fontsize=10,color='#283C4E')
fig.subplots_adjust(left=.025,right=.99,bottom=.13,top=.86,wspace=.02)
fig.savefig(HERE/'vertex_counterexample.png',dpi=190,bbox_inches='tight')
fig.savefig(HERE/'vertex_counterexample.pdf',bbox_inches='tight')
print('Saved vertex_counterexample.png and vertex_counterexample.pdf')
