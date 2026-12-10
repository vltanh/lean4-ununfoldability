"""Illustrate the two complete admissible hinge intervals.

The exact obstruction is established in the paper. This figure displays the
formulas for the witness locus; it does not search for or verify a proof.
"""
from pathlib import Path
from math import sqrt, atan, pi
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon, Patch
from matplotlib.lines import Line2D

HERE=Path(__file__).resolve().parent
q=sqrt(5)
delta=atan(q)
epsilon=atan(q/9)
H=np.array([[-3*q,43],[-3*q,-53],[2*q,-8],[0,-10],[0,0],[2*q,-2]])
cap=np.array([[-3*q,0],[-3*q,43],[16*q/9,0]])
light='#6D9FC4'
ink='#263D50'
gold='#BC713C'

fig,axes=plt.subplots(1,2,figsize=(10.6,6.1),facecolor='white')
for ax in axes:
    ax.add_patch(Polygon(H,closed=True,facecolor=light,edgecolor=ink,
                         alpha=.20,lw=1.3,zorder=1))
    ax.add_patch(Polygon(cap,closed=True,facecolor=light,edgecolor=light,
                         alpha=.25,hatch='///',lw=.6,zorder=2))
    # These are strict boundaries; none is part of the witness cap.
    ax.plot([-3*q,16*q/9],[0,0],ls=(0,(4,3)),lw=1.15,color='#4D7A9A',zorder=3)
    ax.plot([-3*q,-3*q],[-4,12],ls=(0,(4,3)),lw=1.15,color='#4D7A9A',zorder=3)
    us=np.linspace(-8,6,300)
    ax.plot(us,16-9*us/q,ls=(0,(4,3)),lw=1.15,color='#4D7A9A',zorder=3)
    ax.scatter([0],[0],s=44,color=ink,zorder=8)
    ax.annotate('O: shared hinge',xy=(0,0),xytext=(.4,-1.0),fontsize=9.2,color=ink)
    ax.text(-5.9,10.9,'Open cap C inside H',fontsize=10.5,color='#315B7B',weight='bold')
    ax.set(xlim=(-8,6),ylim=(-4,12),xlabel='u',ylabel='v')
    ax.set_aspect('equal',adjustable='box')
    ax.set_xticks([-6,-3,0,3,6]);ax.set_yticks([-3,0,3,6,9,12])
    ax.grid(color='#D6DEE5',alpha=.6,lw=.5,zorder=0)
    ax.tick_params(labelsize=8.5,colors='#506579',length=3)
    ax.spines[['top','right']].set_visible(False)
    ax.spines[['left','bottom']].set_color('#B4C0CB')

theta=np.linspace(delta-pi/2,delta-pi/2+epsilon,240)
u=-6*np.cos(theta);v=-6*np.sin(theta)
axes[0].plot(u,v,color=gold,lw=4,zorder=6,solid_capstyle='round')
axes[0].scatter(u[[0,-1]],v[[0,-1]],s=34,facecolor=gold,edgecolor='white',lw=.8,zorder=7)
sample=120
axes[0].plot([0,u[sample]],[0,v[sample]],ls=':',color=gold,lw=1.4,zorder=4)
axes[0].annotate('Every admissible W',xy=(u[sample],v[sample]),xytext=(-3.8,4.7),
                 arrowprops=dict(arrowstyle='->',color=gold,lw=1.2,
                                 connectionstyle='arc3,rad=.12'),
                 fontsize=10.5,color=gold,weight='bold')
axes[0].set_title('Orientation-preserving placements',fontsize=11.4,pad=10)
axes[0].text(.5,-.16,r'$W=(-6\cos\theta,-6\sin\theta)$'+'\n'+
             r'$\delta-\pi/2\leq\theta\leq\delta-\pi/2+\varepsilon$',
             transform=axes[0].transAxes,ha='center',va='top',fontsize=10.1,color=ink)

phi=np.linspace(0,epsilon,240)
u=6*np.sin(phi);v=6*np.cos(phi)
axes[1].plot(u,v,color=gold,lw=4,zorder=6,solid_capstyle='round')
axes[1].scatter(u[[0,-1]],v[[0,-1]],s=34,facecolor=gold,edgecolor='white',lw=.8,zorder=7)
axes[1].plot([0,u[sample]],[0,v[sample]],ls=':',color=gold,lw=1.4,zorder=4)
axes[1].annotate('Every admissible W',xy=(u[sample],v[sample]),xytext=(-5.5,8.0),
                 arrowprops=dict(arrowstyle='->',color=gold,lw=1.2,
                                 connectionstyle='arc3,rad=-.12'),
                 fontsize=10.5,color=gold,weight='bold')
axes[1].set_title('Reflected placements',fontsize=11.4,pad=10)
axes[1].text(.5,-.16,r'$W=(6\sin\varphi,6\cos\varphi)$'+'\n'+
             r'$0\leq\varphi\leq\varepsilon$',
             transform=axes[1].transAxes,ha='center',va='top',fontsize=10.1,color=ink)

fig.suptitle('Every admissible hinge position forces overlap',
             fontsize=16,weight='bold',x=.05,ha='left',y=.985,color=ink)
fig.text(.05,.93,'An additional dark-face vertex W always lies strictly inside the light hexagon H.',
         fontsize=10.5,color='#52677D')
fig.legend(handles=[Patch(facecolor=light,alpha=.20,edgecolor=ink,label='Light hexagon H'),
                    Patch(facecolor=light,alpha=.35,hatch='///',edgecolor=light,label='Open cap C'),
                    Line2D([],[],color=gold,lw=3,marker='o',markersize=4,label='Complete witness locus')],
           loc='lower center',bbox_to_anchor=(.5,.015),ncol=3,frameon=False,fontsize=9.5)
fig.text(.5,.088,r'$C:\ u>-3\sqrt{5},\quad v>0,\quad v+9u/\sqrt{5}<16;\qquad'
                 r'\delta=\arctan\sqrt{5},\quad\varepsilon=\arctan(\sqrt{5}/9)$',
         ha='center',fontsize=10.2,color=ink)
fig.subplots_adjust(left=.07,right=.97,top=.85,bottom=.27,wspace=.27)
fig.savefig(HERE/'vertex_hinge_obstruction.png',dpi=200,bbox_inches='tight')
fig.savefig(HERE/'vertex_hinge_obstruction.pdf',bbox_inches='tight')
print('Saved vertex_hinge_obstruction.png and vertex_hinge_obstruction.pdf')
