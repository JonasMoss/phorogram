"""python harmonic_plot.py after analyze_harmonics.py"""
import numpy as np
import matplotlib.pyplot as plt

data=np.genfromtxt('harmonics.csv',delimiter=',',names=True,dtype=None,encoding='utf-8')
fig,axes=plt.subplots(1,2,figsize=(10.5,5.6))
fig.subplots_adjust(left=.09,right=.97,wspace=.32,bottom=.22,top=.8)
for ax,name,title,lim in zip(axes,['cost','wide'],['Squared error','Number of long bins'],[410,1200]):
    ax.set_aspect('equal')
    ax.set_title(title,fontsize=14,weight='bold',pad=10)
    ax.set(xlim=(-lim,lim),ylim=(-lim,lim),xlabel='Cosine coefficient',ylabel='Sine coefficient')
    ax.spines[:].set_visible(False)
    ax.set_facecolor('#f5f7f8')
    ax.tick_params(length=0,pad=6)
    ax.axhline(0,lw=.7,color='#697783')
    ax.axvline(0,lw=.7,color='#697783')
    for r,color in zip([32,64,128],['#127564','#bc461c','#5655a1']):
        row=data[(data['study']=='main')&(data['quantity']==name)&(data['k']==1)&(data['r']==r)][0]
        center=np.array([row['cos'],row['sin']])*1e6
        chol=np.linalg.cholesky([[row['se_cos']**2,row['cov']],[row['cov'],row['se_sin']**2]])
        t=np.linspace(0,2*np.pi,301)
        x,y=center[:,None]+1e6*np.sqrt(5.9915)*chol@np.array([np.cos(t),np.sin(t)])
        ax.fill(x,y,color=color,alpha=.08)
        ax.plot(x,y,color=color,lw=1.6)
        ax.plot(*center,'o',color=color,label=f'{r} cells per unit')
    ax.plot(0,0,'+',color='#16282e',ms=10,mew=2)
fig.suptitle('First harmonic of the greedy tree by mesh resolution',weight='bold',fontsize=17,y=.965)
fig.legend(*axes[0].get_legend_handles_labels(),loc='lower center',bbox_to_anchor=(.5,.064),ncol=3,frameon=False)
fig.text(.5,.03,'Units of 10⁻⁶ per natural length. Ellipses show 95% Monte Carlo uncertainty. The cross marks zero.',ha='center',fontsize=10)
fig.savefig('harmonics.png',dpi=160)
