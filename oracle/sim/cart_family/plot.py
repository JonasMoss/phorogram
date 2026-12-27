"""gamma.png from results.csv, run main. Needs matplotlib."""
import csv
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

H = Path(__file__).parent
R = [r for r in csv.DictReader(open(H / "results.csv")) if r["run"] == "main"]
INK, MUTED, GRID = "#191919", "#666666", "#e6e6e6"
SER = [("a", "$|T|$", "#f47230"), ("s", "signed $T$", "#257de0")]
MID = -5
plt.rcParams.update({"font.family": "sans-serif", "font.size": 10, "text.color": INK, "axes.labelcolor": MUTED,
                     "xtick.color": MUTED, "ytick.color": MUTED})
fig, axs = plt.subplots(1, 2, figsize=(9.6, 4.4), dpi=160, sharey=True)
for ax, meth, title in zip(axs, ("subtree", "prune"), ("Best subtree, $f$ and noise known", r"Pruned with the best price $\lambda$")):
    for s, name, col in SER:
        q = {r["rule"][2:]: float(r["loss"]) for r in R if r["rule"][0] == s and r["method"] == meth}
        g = sorted(float(k) for k in q if k not in ("mid", "lim") and -4 <= float(k) <= .5)
        ax.plot(g, [q[f"{x:g}"] for x in g], color=col, lw=2, marker="o", ms=7, mec="white", mew=1.5, label=name,
                solid_joinstyle="round", zorder=3)
        ax.plot([MID], [q["mid"]], color=col, marker="o", ms=7, mec="white", mew=1.5, zorder=4 if s == "s" else 3)
    y = next(float(r["loss"]) for r in R if r["rule"] == "s:0" and r["method"] == meth)
    ax.annotate("taut string", (0, y), (-.35, .36), ha="center", color=INK, arrowprops=dict(arrowstyle="-", color=MUTED, lw=1, shrinkB=5))
    y = next(float(r["loss"]) for r in R if r["rule"] == "a:0.5" and r["method"] == meth)
    ax.annotate("CART", (.5, y), (-.1, y + .12), ha="right", color=INK, arrowprops=dict(arrowstyle="-", color=MUTED, lw=1, shrinkB=5))
    ax.axvline(-4.5, color=GRID, lw=1)
    ax.set_title(title, loc="left", fontsize=11, color=INK)
    ax.set_xticks([MID, -4, -3, -2, -1, 0, .5], ["mid-\npoint", "−4", "−3", "−2", "−1", "0", "½"])
    ax.set_xlabel(r"$\gamma$  (cut where $T/(pq)^\gamma$ is largest)")
    ax.set_ylim(0, 2.3)
    ax.grid(axis="y", color=GRID, lw=1)
    ax.set_axisbelow(True)
    ax.tick_params(length=0)
    for k in ax.spines.values():
        k.set_visible(False)
axs[0].set_ylabel("loss per unit length")
axs[0].legend(frameon=True, framealpha=1, edgecolor="white", loc="upper left", labelcolor=INK)
fig.text(.01, .01, "Simulation, local model, mesh 1/64, L = 64, 4000 paths. Standard errors are at most 0.006, smaller than the dots. For the midpoint the two dots on the left coincide.",
         fontsize=8, color=MUTED)
fig.tight_layout(rect=(0, .035, 1, 1))
fig.savefig(H / "gamma.png")
