module

public import OneCut.Example

/-! # A tree with one pattern and a little information

The tree cuts every interval by the same pattern, such as 40 and 60 percent, and may stop anywhere.
In the model with constant density and slope the loss splits over the nodes. This library finds
what information is worth at a small price. It is the calculation in section 4 of
oracle/notes/menu-rate.md.

* `Renewal`: the renewal theorem with its constant, `nodeSum_limit`.
* `Node`: the gain at one node, `gain_zero` and `gain_expand`.
* `Chi`: the noise of a cut into several pieces satisfies the assumptions of `Node`.
* `Rate`: the gain per unit of length exists, `gain_limit`, and is asymptotic to
  (k-1) θ² / (18 μ t⋆), `gain_rate`.
* `Example`: cutting at 40 percent satisfies the density assumption, `forty_dense`.

Not here yet: that no rule for pruning the tree does better than the sum over the nodes, and the
step from the model to samples. -/
