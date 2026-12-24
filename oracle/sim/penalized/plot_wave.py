"""Show the average shape, holding the candidate menu fixed."""
import matplotlib.pyplot as plt
import numpy as np

curves = np.loadtxt("wave_means.csv", skiprows=1, delimiter=",").T
t = np.linspace(0,1,1001)
fig, axes = plt.subplots(1,2,figsize=(10,3.45),sharey=True)
for ax, h, k, color in zip(axes, curves, [4,8], ['#00766e','#b54b26']):
    ax.set_title(f'{k} trend blocks',loc='left',weight='bold')
    for j in range(1,k):
        ax.axvline(j/k, color='#ced3d6',lw=1,ls=':')
    ax.stairs(h, np.linspace(0,1,len(h)+1),color=color, lw=2.2,baseline=None)
    ax.plot(t,1+.8*np.cos(4*np.pi*t),lw=1.5,color='#243245')
    ax.set_xlim(0,1)
    ax.set_ylim(0,2)
    ax.set_xticks(np.arange(5)/4)
    ax.spines[['top','right']].set_visible(False)
axes[0].set_ylabel('Density')
fig.subplots_adjust(bottom=.23,top=.86,left=.07,right=.98,wspace=.08)
fig.text(.07,.045,'Dark line shows the true density. Colored steps average 100 fits. Dotted lines mark trend boundaries.',fontsize=10)
fig.savefig('wave.png', dpi=125)
