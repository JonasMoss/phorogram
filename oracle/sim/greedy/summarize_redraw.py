"""Paired Monte Carlo summary from the CSV files in the argument directory."""
from pathlib import Path
import sys
import pandas as pd
from redraw_risk import NAMES


def paired_ratio(x,y):
    ratio=x.mean()/y.mean()
    return ratio,(x-ratio*y).sem()/y.mean()


def summary(folder):
    for name in NAMES:
        df=pd.read_csv(folder/f'rd_{name}.csv')
        assert df.density.eq(name).all() and df.notna().all().all()
        for n,group in df.groupby('n'):
            scores=group.pivot(index='rep',columns='method',values='objective')
            risks=group.pivot(index='rep',columns='method',values='risk')
            bins=group.pivot(index='rep',columns='method',values='bins')
            assert scores.shape==(100,4) and scores.notna().all().all()
            for method in ('greedy','redraw','span','full'):
                x=risks[method]
                ratio,se=paired_ratio(x,risks.greedy)
                comp,err=paired_ratio(x,risks.full)
                gain,gse=paired_ratio(scores.greedy-scores[method],scores.greedy-scores.full)
                yield dict(density=name,n=n,method=method,reps=len(scores),bins=bins[method].mean(),
                           risk=x.mean(),risk_se=x.sem(),vs_greedy=ratio,ratio_se=se,
                           vs_full=comp,vs_full_se=err,objective_recovery=gain,recovery_se=gse,
                           matches=((scores[method]-scores.full).abs()<=1e-10).sum(),
                           worse_than_greedy=(x>risks.greedy+1e-10).sum())


if __name__=='__main__':
    results=pd.DataFrame(summary(Path(sys.argv[1])))
    assert len(results)==72
    results.to_csv(sys.stdout,index=False,float_format='%.9g')
