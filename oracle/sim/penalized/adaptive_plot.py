"""Replay the wave subset where the dyadic selector chose eight blocks."""
import numpy as np
import matplotlib.pyplot as plt
from adaptive_study import draws
from adaptive import select
from rank_one import design
from relaxed import heights, relaxed


def profiles():
    for _,law,x,shift in draws():
        if len(x)!=4096:
            break
        if law!='wave' or shift:
            continue
        params = design(x,1)
        count,k = params[:2]
        if k!=8:
            continue
        cuts = [relaxed(*params)[0],select(params,fixed=True)[0],select(params)[0]]
        yield [np.repeat(heights(count,idx),np.diff(idx)) for idx in cuts]


data = np.array(list(profiles()))
print('pairs',len(data))
t = np.linspace(0,1,1001)
fig,axes = plt.subplots(1,3,figsize=(11,3.45),sharey=True)
for ax,h,title,color in zip(axes,data.mean(0),
        ['Equal spacing, 8 blocks','Adaptive knots, 8 blocks','Adaptive knots and count'],
        ['#b54b26','#246798','#00766e']):
    jump = np.abs(np.diff(h)[7::16]).mean()
    print(title,jump)
    ax.set_title(title,loc='left',weight='bold',fontsize=11)
    for j in (1,3,5,7):
        ax.axvline(j/8,color='#ced3d6',lw=1,ls=':')
    ax.stairs(h,np.linspace(0,1,len(h)+1),color=color,lw=2,baseline=None)
    ax.plot(t,1+.8*np.cos(4*np.pi*t),lw=1.4,color='#243245')
    ax.set(xlim=(0,1),ylim=(0,2),xticks=np.arange(5)/4)
    ax.spines[['top','right']].set_visible(False)
axes[0].set_ylabel('Density')
fig.subplots_adjust(bottom=.23,top=.86,left=.06,right=.98,wspace=.08)
fig.text(.06,.045,f'Dark line shows the wave. Steps average the same {len(data)} fits. Dotted lines mark the four steepest points.',fontsize=10)
fig.savefig('adaptive.png',dpi=120)
