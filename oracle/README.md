# Histogram oracles before and after sampling

How much does seeing the data change the best partition? The project studies
both the loss attained by the histogram and the number of bins it uses.

## Manuscripts

- [Histogram bin selection before and after sampling](note/histograms.pdf) and [supplement](note/supplement.pdf)
- [Choosing the width and origin after seeing the sample](note/regular-grid.pdf)
- [How large can the oracle histogram be?](note/count-growth.pdf) and [proof audit](note/count-audit.pdf)
- [How many bins does the sample-dependent oracle use?](note/compact-count.pdf)

## Histogram selection from counts

See the [intrinsic estimator](notes/intrinsic-histogram.md), its
[conditional Lean proof](INTRINSIC-LEAN.md) and the
[paired experiments](sim/jh/README.md). Related notes cover
[full-sample selection](notes/full-sample-counts.md) and
[sharp families of histograms](notes/two-theorems.md).

## Information and adaptive partitions

[The information threshold](notes/information-theorem.md) compares what the final
partition learns with what a tree learns when pruning is free. It links the Haar,
Kakutani and translated-tree proofs, the local 40–60 construction and
[issue 8](https://github.com/JonasMoss/phorogram/issues/8). [Lean verifies the main information theorem](notes/information-lean.md).
The extensions to trees remain research drafts.

## Research and replication

Start with the [research tiers](notes/tiers.md) for the main claims and what
remains to prove. The [oracle handoff](notes/handoff.md) tracks work in progress.

Start with the [theorem overview](notes/theorems.md), [count law](notes/count-law.md)
and [risk calculation](notes/sharp-honest-oracle.md). The [reviews](reviews/)
record checks on individual arguments. See [Lean verification](COUNT-LEAN.md)
for formal statements and build instructions.

Run simulation commands from this directory. See the [whole-line study](sim/whole/README.md),
[Berlinet–Devroye comparison](sim/bd/README.md) and [local model](notes/local-model.md).
The comparison scripts use the estimators in the adjacent [spline project](../splines/sim/README.md).
