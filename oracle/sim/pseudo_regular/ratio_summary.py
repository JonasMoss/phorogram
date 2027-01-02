"""Combine independent path batches. All contrasts within a batch are paired."""
from pathlib import Path
import numpy as np

rng = np.random.default_rng(68007)
levels = np.arange(6,21,2)
labels = ['liberal','centre','strict']
B=4000

def load(name):
    d = np.loadtxt(Path(__file__).with_name(name+'.dat'))
    return {int(k):d[d[:,1]==k] for k in np.unique(d[:,1])}

def boot(b):
    # One resampling vector per independent path, shared across resolutions.
    w = rng.multinomial(len(b),np.full(len(b),1/len(b)),B)
    return np.vstack([np.ones(len(b)),w])

def ratios(w,a):
    v = w @ a[:,3:]
    return v[:,1:]/v[:,0,None]

def summarize(name,v):
    print(f'{name:28}', '  '.join(f'{col[0]:.6f} ({col[1:].std(ddof=1):.6f})'
                                         for col in v.reshape(B+1,-1).T))

def estimate():
    m,f,e=map(load,['ratio_main','ratio_fine','ratio_ends'])
    for dataset in (m,f,e):
        for k in dataset:
            assert np.array_equal(dataset[k][:,0],dataset[1 if dataset is e else 6][:len(dataset[k]),0])
    wm,wf,we=boot(m[14]),boot(f[20]),boot(e[1])
    print('Ratio and path bootstrap standard error. Column order: liberal, centre, strict.')
    curve = {}
    for j in levels:
        curve[j] = ratios(wm,m[j]) if j<=14 else ratios(wm,m[14])+ratios(wf,f[j])-ratios(wf,f[14])
        summarize('depth '+str(j),curve[j])
    summarize('fine only at 20',ratios(wf,f[20]))
    summarize('20 minus 14 within fine',ratios(wf,f[20])-ratios(wf,f[14]))
    for j in [2,4,8,16,32]:
        summarize(f'{960//j} minus 960',ratios(we,e[j])-ratios(we,e[1]))
    edge=(ratios(we,e[1])-ratios(we,e[8]))*8/7
    # Span test is nested in endpoint batch. Use the matching bootstrap
    # subweights for those paths, normalized by ratios().
    wc = we[:,:len(e[-48])]
    cap = ratios(wc,e[-48])-ratios(wc,e[1][:len(e[-48])])
    summarize('edge correction',edge)
    summarize('span 48 minus 12',cap)
    summarize('span 24 minus 12',ratios(wc,e[-24])-ratios(wc,e[1][:len(e[-24])]))
    summarize('bin gamma (length 960)',(we@e[1][:,3])/(we@e[1][:,2]))
    adj={k:v+edge+cap for k,v in curve.items()}
    summarize('corrected at 20',adj[20])
    point = adj[20].mean(axis=1)
    summarize('mean of three rules',point)
    summarize('sixth power',point**6)
    scenarios=[adj[20]]
    for p in [.25,.5,1.]:
        scenarios.append(adj[20]+(adj[20]-adj[16])/(2**(4*p)-1))
        summarize(f'power {p} using 16,20',adj[20]+(adj[20]-adj[16])/(2**(4*p)-1))
    for p in [point,1-point,1-point**6,1-point**1.2]:
        print('Estimate, MC 2.5% and 97.5%:',p[0],*np.quantile(p[1:],[.025,.975]))
    bounds=np.quantile(np.hstack(scenarios)[1:], [.025,.975],axis=0)
    print('Sensitivity envelope',bounds[0].min(),bounds[1].max())
    return adj

def plot(adj):
    import matplotlib.pyplot as plt
    fig,ax=plt.subplots(figsize=(8.4,4.25),layout='constrained')
    for i,(name,color,marker) in enumerate(zip(labels,['#006477','#bd5115','#694c97'],'os^')):
        values=np.array([adj[j][:,i] for j in levels])
        ax.errorbar(levels,values[:,0],yerr=values[:,1:].std(axis=1,ddof=1),
                    color=color,label=name.capitalize(),marker=marker,capsize=3,lw=1.7)
    ax.set(xticks=levels,xlabel='Mesh depth d   (cell width = 2⁻ᵈ)',ylabel='Run cost / bin cost')
    ax.set_title('Spacing rules agree more closely on finer meshes',loc='left',weight='bold',pad=12)
    ax.grid(axis='y',alpha=.25)
    ax.spines[['right','top']].set_visible(False)
    ax.legend(frameon=False,loc='lower right',title='Paired estimates ± 1 SE')
    fig.savefig(Path(__file__).with_name('ratio.png'),dpi=160)

if __name__=='__main__':
    plot(estimate())
