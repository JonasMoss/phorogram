"""Visualise the 60 tests in physical coordinates, including curved edges."""
import csv
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
from matplotlib.colors import LinearSegmentedColormap, Normalize
rows=list(csv.DictReader(open('tess-faces.csv')))
assert len(rows)==60
t=np.repeat(np.linspace(1.6,2.5,7),6)
s=np.tile(np.linspace(0,1,6),7)/t
def edge(i,j):
    u=np.linspace(t[i],t[j],60)
    return np.column_stack((u**(2/3),u*np.linspace(s[i],s[j],60)))
fig,ax=plt.subplots(figsize=(9,5.1),layout='constrained')
cmap=LinearSegmentedColormap.from_list('sea',['#fff0ad','#57c1af','#266782','#182b52'])
values=np.log10([float(r['product']) for r in rows])
norm=Normalize(2,np.ceil(values.max()))
for row,value in zip(rows,values):
    i,j,k=[int(row[c]) for c in 'abc']
    xy=np.vstack([edge(i,j),edge(j,k),edge(k,i)])
    ax.add_patch(Polygon(xy,fc=cmap(norm(value)),ec='white',lw=1.2))
ax.plot(*edge(24,31).T,lw=3,color='#ac3650',label='Weakest edge')
ax.scatter(1.58,.24,marker='*',s=175,color='#12244c',edgecolor='white',zorder=5,label='Original point')
a=np.linspace(1.94,2.03,60)
ax.fill_between(a**(2/3),.09*a,.15*a,facecolor='none',edgecolor='#12244c',lw=1.35,ls='--',label='Previous region')
ax.set(xlim=(1.6**(2/3)-.002,2.5**(2/3)+.002),ylim=(-.003,1.007),xlabel='Minimum width δ',ylabel='Price λ')
ax.set_title('60 triangles covering the low-penalty region',loc='left',weight='bold',pad=10)
ax.spines[:].set_visible(False)
ax.tick_params(length=0)
ax.legend(loc='upper center',bbox_to_anchor=(.5,-.13),ncol=3,frameon=False)
fig.colorbar(mpl.cm.ScalarMappable(norm=norm,cmap=cmap),ax=ax,pad=.02,label='Log₁₀ of smallest product   ·   threshold 2')
fig.savefig('tessellation.png',dpi=170)
