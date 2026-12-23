"""Paired fresh-sample comparison. Read only holdout.csv."""
import csv
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter


root = Path(__file__).resolve().parent
data = list(csv.DictReader((root / "holdout.csv").open()))
data.sort(key=lambda r: float(r["both_ratio"]))
col = lambda name: np.array([float(r[name]) for r in data])
y = np.arange(len(data))
blue, green, ink, grey = "#285183", "#007760", "#192a3d", "#556475"
plt.rcParams.update({"font.size":11,"text.color":ink,"axes.labelcolor":ink,
                     "xtick.color":grey,"ytick.color":ink,"font.family":"DejaVu Sans"})
fig, axes = plt.subplots(1,2,figsize=(11.8,5.7),gridspec_kw={"width_ratios":[1.15,1]})
fig.subplots_adjust(left=.101,right=.967,top=.715,bottom=.227,wspace=.19)
fig.text(.025,.920,"What changes when the sample grows from 500 to 512?",
         weight="bold",fontsize=19)
fig.text(.025,.855,"Mean integrated squared error relative to the previous fit. Lower is better. "
         "Each density uses 200 paired samples.",color=grey,fontsize=11)
for i,(ax,c,title,note) in enumerate(zip(axes,[blue,green],
         ["1   Change the design","2   Add 12 observations"],
         ["Hold the original 500 observations fixed","Hold the new grid and spline menu fixed"])):
    ax.set_title(title,loc="left",pad=28,color=c,weight="bold",fontsize=13)
    ax.text(0,1.04,note,transform=ax.transAxes,color=grey,fontsize=10)
    ax.set_ylim(5.6,-.6)
    ax.set_xlim(0,1.245)
    ax.set_yticks(y, [r["id"] for r in data] if not i else [])
    ax.xaxis.set_major_formatter(PercentFormatter(1,0))
    ax.set_xticks([0,.25,.5,.75,1])
    ax.grid(axis="x",color="#e3e9ed",linewidth=.9)
    ax.axvline(1,color="#9ba8b3",dashes=(3,3),linewidth=1.2)
    ax.tick_params(length=0,pad=7)
    for spine in ax.spines.values():
        spine.set_visible(False)
    values = col("both_ratio" if i==0 else "added_data_ratio")
    se = col("both_se" if i==0 else "data_se")
    ax.hlines(y,0,values,color=c,linewidth=5,alpha=.14)
    ax.errorbar(values,y,xerr=1.96*se,fmt="o",color=c,capsize=3,markersize=7,linewidth=1.6)
    for k,v in enumerate(values):
        ax.text(v+1.96*se[k]+.033,k,f"{100*v:.1f}%",va="center",fontsize=10,color=c,weight="bold")
fig.text(.025,.087,"Design change   •   12 to 32 grid cells and 4 to 8 maximum spline intervals. "
         "The dashed line marks unchanged risk.",fontsize=10,color=grey)
fig.text(.025,.043,"Whiskers show approximate 95% Monte Carlo intervals for paired ratios of means. "
         "The horizontal scales are identical.",fontsize=10,color=grey)
fig.savefig(root / "threshold.png",dpi=165,facecolor="white")
