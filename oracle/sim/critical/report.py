"""Summarize path-level Monte Carlo uncertainty; run in this directory."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

fit = pd.read_csv("paths.csv")
fit["risk"] = fit.bias + fit.noise
scan = pd.read_csv("maxima.csv")
assert (fit.groupby(["L", "delta", "m"]).size() == 48).all()
assert (scan.groupby(["L", "m"]).size() == 256).all()
assert (fit.groupby(["L", "rep", "m"]).bins.diff().dropna() <= 0).all()
assert (scan.groupby(["L", "rep"]).excess.diff().dropna() >= -1e-9).all()


def summarize(data, keys, values, name):
    grouped = data.groupby(keys)[values]
    result = grouped.mean().join(grouped.sem().add_suffix("_se"))
    result.to_csv(name + ".csv", float_format="%.7g")
    return result.reset_index()


r = summarize(fit, ["m", "L", "delta"], ["risk", "bias", "noise", "bins", "short"], "risk")
s = summarize(scan, ["m", "L"], ["excess"], "scan")
wide = fit.pivot(index=["L", "delta", "rep"], columns="m", values="risk")
paired = pd.DataFrame({"fine_minus_medium": wide[16]-wide[4],
                       "fine_minus_coarse": wide[16]-wide[1]})
summarize(paired, ["L", "delta"], list(paired), "paired")

# Local scan regression. Estimate sampling error from independent replicate slopes.
slopes = []
for m, group in scan.groupby("m"):
    y = group.pivot(index="rep", columns="L", values="excess")
    for first in [6, 10]:
        z = y.loc[:, first:]
        x = np.log(z.columns.to_numpy())
        x -= x.mean()
        a = (z @ x)/(x @ x)
        err = z.mean().to_numpy()
        err -= err.mean()
        row = dict(m=m, first=first, slope=a.mean(), se=a.sem())
        for name, coef in [("fixed", -7/3), ("flat", 0), ("scan", 5/3)]:
            row[name+"_rms"] = np.sqrt(np.mean((err-coef*x)**2))
        slopes.append(row)
pd.DataFrame(slopes).to_csv("slopes.csv", index=False, float_format="%.7g")

# Compare translations of risk curves with the same offset at L=10.
rows = []
for m, group in r.groupby("m"):
    means = group.pivot(index="L", columns="delta", values="risk")
    for coef in [-7/3, 0, 5/3, 11/3]:
        curves = []
        for L, y in means.iterrows():
            x = np.linspace(0, 6, 25) + coef*np.log(L/10)
            assert y.index.min() <= x.min() and x.max() <= y.index.max()
            curves.append(np.interp(x, y.index, y))
        rows.append(dict(m=m, coefficient=coef, rms=np.sqrt(np.var(curves, axis=0).mean())))
pd.DataFrame(rows).to_csv("translations.csv", index=False, float_format="%.7g")

plt.rcParams.update({"axes.spines.top": False, "axes.spines.right": False,
                     "font.size": 10, "axes.labelsize": 11})
fig, (a,b,c) = plt.subplots(1,3,figsize=(13.6,4.5))
fig.subplots_adjust(left=.06, right=.98, bottom=.21, top=.74, wspace=.31)
fig.text(.06,.90,"Brownian histograms near the critical price",fontsize=18,weight="bold")
fig.text(.06,.82,"Each minimum width contains m grid steps.   Bars show ±1.96 Monte Carlo standard errors.",color="#475569")
palette = ["#184980","#158a84","#db641a","#a13c7c","#606965"]
for ax in (a,b,c):
    ax.grid(axis="y", color="#d9e2ed")
    ax.set_axisbelow(True)


def series(ax, data, x, y, label, color):
    ax.errorbar(data[x], data[y], yerr=1.96*data[y+"_se"], label=label, color=color,
                marker="o", markersize=4, lw=1.7, elinewidth=1, capsize=2)


for color,L in zip(palette,[6,10,14]):
    series(a,r.query("m == 16 and L == @L and delta >= 0"),"delta","risk",f"L = {L}",color)
for color,m in zip(palette,[1,4,16,64]):
    if m < 64:
        series(b,r.query("m == @m and delta == 0"),"L","risk",f"m = {m}",color)
    series(c,s.query("m == @m"),"L","excess",f"m = {m}",color)
for ax,title,label in [(a,"Optimised risk at m = 16","Price minus L"),
                       (b,"Optimised risk at price L","L"),
                       (c,"Local noise scan over h/L","L")]:
    ax.set_title(title,loc="left",weight="bold",pad=10)
    ax.set_xlabel(label)
    ax.legend(frameon=False,fontsize=9,ncol=2 if ax is c else 1)
a.set_ylabel("Normalised risk")
b.set_ylabel("Normalised risk")
c.set_ylabel("Mean maximum minus L")
b.set_xticks(range(6,15,2))
c.set_xticks(range(6,19,2))
c.set_ylim(top=max(s.excess)+2.5)
fig.text(.06,.045,"48 paths per L for the optimised partition.   256 independent paths per L for the local scan.   Mesh comparisons use the same paths.", color="#475569")
fig.savefig("critical.png",dpi=155)
