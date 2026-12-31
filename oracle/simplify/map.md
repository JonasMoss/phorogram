# Who proposes, who picks

*Written by an AI agent. No human has read this. A draft for the survey.*

Every method does two jobs. Something **proposes** cuts, and something **picks** among them.

![Methods by who proposes the cuts and who picks among them.](map.svg)

*Code: [map.py](map.py). The grid mixes results from Lean, from paper and from simulations. The entries say which is which.*

**The story.** The loss is of larger order when the fit to the same data gets to choose among many cuts, in either job.

1. *The first two columns are nearly the same.* A smooth first estimate picks as well as $f$ itself, to first order ([attainment](../entries/attainment.md)).
2. *The bottom rows are bad even for an oracle.* If the fit proposed the cuts, picking well cannot repair them ([fitted trees](../entries/fitted-trees.md), [number of bins](../entries/bin-number.md)).
3. *Penalties and AIC repair only the picking.*
4. *Ordinary AIC works for equal bins*, since it then chooses among few histograms.
5. *A least width limits what can be proposed.* That is why it helps where a penalty cannot ([width and price](../entries/width-and-price.md)).

**What does not fit.**

* The [taut string](../entries/taut-string.md) never proposes and picks separately.
* The jump at the critical price and the exact constants are inside the cells.
* The first two columns agree for a fixed density. If the trend shrinks with $n$ they do not: the best worst-case ratio can tend to five ([attainment](../entries/attainment.md)).
* That a pilot finds bins as good as Kogure's is expected of a plug-in rule. It is not one of our theorems.
* For [greedy splitting](../entries/greedy.md) towards a pilot, Lean lets the numbers of blocks and starts depend on $f$, except where the entry says otherwise.

**To do before it goes in the survey.** Mark the status of each cell.
