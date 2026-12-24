"""python phase_summary.py /tmp/tree32.csv /tmp/tree.csv /tmp/tree512.csv > brownian.csv"""
import sys
import pandas as pd

print("base_length,cells_per_unit,replicates,phase_eighths,mean,se,change_from_coarser,paired_se")
for path in sys.argv[1:]:
    df=pd.read_csv(path)
    L=df.L.unique().item()
    prior=None
    for mesh, rows in df.groupby('r'):
        paths=rows.pivot(index='rep',columns='phase',values='cost')
        assert paths.shape[1]==9 and not paths.isna().any().any()
        # phase 8 repeats phase 0 one octave higher, omit it from average
        paths['mean']=paths.iloc[:,:8].mean(axis=1)
        for j in paths:
            x=paths[j]
            d=x-prior[j] if prior is not None else None
            print(L,mesh,len(x),j,round(x.mean(),7),round(x.sem(),7),
                  '' if d is None else round(d.mean(),7),
                  '' if d is None else round(d.sem(),7),sep=',')
        prior=paths
