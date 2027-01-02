"""Summarize paired Monte Carlo draws, stratified by density."""
import pandas as pd

d = pd.read_csv('draws.csv')
keys = ['density', 'n', 'grid']
draw = keys + ['seed', 'id']
loss = d.pivot(index=draw, columns='rule', values='loss')
assert len(loss) == 13200 and not loss.isna().any().any()
d = d.join(loss.weighted.rename('target'), on=draw)
d['ratio'] = d.loss / d.fixed
d['delta'] = (d.loss - d.target) / d.fixed
summary = d.groupby(keys + ['rule']).agg(
    reps=('ratio','size'), best_fixed_risk=('fixed','first'), ise=('loss','mean'),
    ratio=('ratio','mean'), se=('ratio','sem'), minus_weighted=('delta','mean'),
    paired_se=('delta','sem'), exact=('exact','mean'), ceiling=('ceiling','mean'))
assert (summary.reps == summary.index.get_level_values('n').map({100:500,1000:500,10000:100})).all()
summary.to_csv('summary.csv',float_format='%.9g')
print(summary.ratio.unstack().round(3).to_string())
w = loss.weighted.unstack('grid').dropna()
base = d[d.grid.eq('anchored')].groupby(['density','n']).fixed.first()
w = w.join(base)
w['change'] = (w.shifted-w.anchored)/w.fixed
paired = w.groupby(['density','n']).agg(anchored=('anchored','mean'),
    shifted=('shifted','mean'), change=('change','mean'), paired_se=('change','sem'))
paired.to_csv('phases.csv',float_format='%.9g')
print(paired.round(5))
print(summary.xs('weighted',level='rule')[['exact','ceiling']].T)
