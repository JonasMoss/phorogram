"""Render the five densities and paired estimated savings."""
import numpy as np
import matplotlib.pyplot as plt
from shapes import shapes, best_regular
from matplotlib.lines import Line2D

data = np.genfromtxt("spectral.dat",names=True,dtype=None,encoding="utf8")
fig = plt.figure(figsize=(8,3.65))
grid = fig.add_gridspec(5,2,width_ratios=[1,3.15],left=.155,right=.973,bottom=.17,top=.86,hspace=.18,wspace=.10)
ax = fig.add_subplot(grid[:,1])
x = np.linspace(0,1,601)
colors = ['#c45625','#075d7c']
for i,(key,model) in enumerate(shapes.items()):
    a = fig.add_subplot(grid[i,0])
    a.fill_between(x,model.pdf(x),color='#d3e8ef')
    a.plot(x,model.pdf(x),color='#183d56',lw=1.35)
    a.set(xlim=(0,1),ylim=(0,5.25))
    a.axis('off')
    a.text(-.08,.47,key.title(),ha='right',va='center',transform=a.transAxes,fontsize=10)
    for j,n in enumerate([4096,32768]):
        r, = data[(data['shape']==key)&(data['n']==n)]
        scale = 100/(best_regular(model,n)[2]*n**(2/3))
        ax.errorbar(-scale*r['diff'],4-i+.14-.28*j,xerr=1.96*scale*r['se_diff'],
                    color=colors[j],marker=['s','o'][j],ms=5,capsize=3,lw=1.4)
ax.set(ylim=(-.5,4.5),xlim=(-7,40),yticks=[],xticks=[-5,0,5,10,15,20,25,30,35,40])
ax.set_xlabel("Reduction in squared error relative to regular bins (%)",fontsize=10)
ax.set_axisbelow(True)
ax.grid(axis='x',color='#e4e7e9',lw=.7)
ax.axvline(0,color='#48535d',lw=1)
for y in [.5,1.5,2.5,3.5]: ax.axhline(y,color='#e4e7e9',lw=.7)
ax.spines[:].set_visible(False)
ax.tick_params(length=0,labelsize=9)
ax.legend([Line2D([0],[0],marker=m,color=c,lw=0) for m,c in zip(['s','o'],colors)],
          ['n = 4,096','n = 32,768'],loc='lower center',bbox_to_anchor=(.5,1),
          ncol=2,frameon=False,fontsize=10)
fig.savefig("comparison.pdf")
fig.savefig("comparison.png",dpi=170)
