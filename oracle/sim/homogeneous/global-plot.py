"""Display the coverage of the simultaneous global test in physical units."""
import runpy
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Patch, Polygon

mesh=runpy.run_path('global-mesh.py')['mesh']
mpl.rcParams.update({'font.size':10,'axes.spines.top':False,'axes.spines.right':False,
    'axes.spines.left':False,'axes.spines.bottom':False,'text.color':'#18344b',
    'axes.labelcolor':'#18344b','xtick.color':'#37515a','ytick.color':'#37515a'})
fig,ax=plt.subplots(figsize=(10,5.8))
fig.subplots_adjust(left=.075,right=.98,top=.86,bottom=.25)
fig.text(.075,.94,'Risk comparison across all widths and prices',fontsize=16,weight='bold')
fig.text(.075,.889,'The shaded regions overlap at their boundaries. Beyond the plot, the analytic bounds continue.',fontsize=10.5)
colors={'small':'#755c99','outer':'#3479a0','belt':'#208f8c','high':'#74b6a2','right':'#47869a','top':'#9acbb3','focus':'#ebae49','ext':'#dee5e7'}
ax.set_facecolor(colors['ext'])
for name in ('small','tip'):
    nodes,faces=mesh(name)
    for i,j in faces:
        ax.fill_between([0,1],float(nodes[i][1]),float(nodes[j][1]),color=colors['small'],edgecolor='white',lw=.6)
def draw(t,p,faces,c):
    s=p/t
    for i,j,k in faces:
        xy=[]
        for a,b in [(i,j),(j,k),(k,i)]:
            u=np.linspace(t[a],t[b],25)
            xy.extend(zip(u**(2/3),u*np.linspace(s[a],s[b],25)))
        ax.add_patch(Polygon(xy,fc=c,ec='white',lw=.53))
for name in ('top','right','high','belt','outer'):
    nodes,faces=mesh(name)
    t,p,_=np.array(nodes,dtype=float).T
    draw(t,p,faces,colors[name])
focus=runpy.run_path('tess-check.py')
t,s=np.array(focus['x'],dtype=float).T
draw(t,t*s,focus['faces'],colors['focus'])
ax.plot(1.58,.24,'*',color='#182f44',ms=10,zorder=20)
ax.set(xlim=(0,3.46),ylim=(0,17.8),xlabel='Minimum width δ',ylabel='Price λ')
ax.set_xticks([0,.5,1,1.5,2,2.5,3,3.156],['0','0.5','1','1.5','2','2.5','3','3.156'])
ax.set_yticks([0,1,3.5,6,8,10,12,14,16])
ax.tick_params(length=0,pad=5)
ax.text(1.7,16.98,'Adjacent merges',ha='center',va='center',weight='bold')
ax.text(3.31,8,'Minimum bias',ha='center',va='center',weight='bold',rotation=90)
labels=['Relaxed floor','Low prices','Middle prices','High prices','Wide bins','Highest prices','Previous 60 triangles','Analytic bounds']
fig.legend([Patch(color=c) for c in colors.values()],labels,ncol=4,loc='lower center',frameon=False,bbox_to_anchor=(.5,.015))
fig.savefig('global-risk.png',dpi=175)
