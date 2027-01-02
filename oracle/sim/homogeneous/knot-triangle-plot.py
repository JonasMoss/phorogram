"""Illustrate the domain and the test. The exact decision is in knot-triangle-check.py."""
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
from matplotlib.ticker import MaxNLocator

raw=np.loadtxt('knot-triangle.txt')
assert raw.shape==(1536,4)
mpl.rcParams.update({'font.size':10,'axes.spines.top':False,'axes.spines.right':False,
                     'axes.spines.left':False,'axes.spines.bottom':False,'text.color':'#142f3d',
                     'axes.labelcolor':'#142f3d','xtick.color':'#37515a','ytick.color':'#37515a'})
fig,(p,a)=plt.subplots(1,2,figsize=(11.5,4.6),layout='constrained')
for ax in (p,a):
    ax.tick_params(length=0,pad=6)
    ax.set_axisbelow(True)
    ax.grid(color='#e3ebed',lw=.8)
c=['#277d92','#c68026','#ac3c53','#42744e']
t=np.linspace(1.94,2.03,301)
d=t**(2/3)
diag=t*(.09+.06*(t-1.94)/.09)
p.fill_between(d,.09*t,diag,color='#d2eee9')
p.fill_between(d,diag,.15*t,color='#c5dfef')
p.plot(d,diag,'-',lw=1.25,color='#61899e')
p.plot(d,.09*t,d,.15*t,color='#61899e',lw=1)
p.add_patch(Rectangle((1.556,.183),.047,.108,fc='none',ec='#224759',lw=1.3,ls='--'))
p.scatter(1.58,.24,marker='*',s=175,color='#142f3d',zorder=10)
p.annotate(' (1.58, 0.24)',(1.58,.24),xytext=(6,-10),textcoords='offset points')
for j,(x,y) in enumerate([(1.94,.09),(2.03,.09),(2.03,.15),(1.94,.15)]):
    p.scatter(x**(2/3),x*y,s=45,color=c[j],zorder=3)
    p.annotate('ABCD'[j],(x**(2/3),x*y),xytext=(0,8 if j>1 else -15),ha='center',
               textcoords='offset points',color=c[j],weight='bold')
p.set(xlabel=r'Minimum width $\delta$',ylabel=r'Price $\lambda$',xlim=(1.551,1.608),ylim=(.16,.32))
p.set_title('Two triangles in the original coordinates',loc='left',weight='bold',pad=14)
e=np.cumsum(np.log10((raw+2.4995)/2.50001),axis=0)
for j in range(4):
    a.plot(np.arange(len(e)+1),np.r_[0,e[:,j]],color=c[j],lw=2)
    a.text(len(e)+30,e[-1,j],'ABCD'[j],color=c[j],va='center',weight='bold')
a.axhline(2,ls='--',lw=1.3,color='#224759')
a.text(20,2.1,'99% threshold',backgroundcolor='white')
a.set(xlabel='Independent blocks',ylabel='Log₁₀ of product at zero excess',xlim=(0,1650),ylim=(0,e.max()+.4))
a.set_xticks([0,384,768,1152,1536])
a.yaxis.set_major_locator(MaxNLocator(integer=True))
a.set_title('All four corners must clear the threshold',loc='left',weight='bold',pad=14)
fig.savefig('knot-triangle.png',dpi=160)
