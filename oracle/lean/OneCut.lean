module

public import OneCut.Example
public import OneCut.Attain

/-! # A tree with one pattern and a little information

The tree cuts every interval by the same pattern, such as 40 and 60 percent, and may stop anywhere.
In the model with constant density and slope the loss splits over the nodes. This library finds
what information is worth at a small price. It is the calculation in section 4 of
oracle/notes/menu-rate.md.

* `Renewal`: the renewal theorem with its constant, `nodeSum_limit`.
* `Node`: the gain at one node, `gain_zero` and `gain_expand`.
* `Chi`: the noise of a cut into several pieces satisfies the assumptions of `Node`.
* `Path`: along a Brownian path, the noise of a cut has this law and is independent of the shapes of
  the path inside the pieces.
* `Rate`: the gain per unit of length exists, `gain_limit`, and is asymptotic to
  (k-1) θ² / (18 μ t⋆), `gain_rate`.
* `Example`: cutting at 40 percent satisfies the density assumption, `forty_dense`.

* `Optimal`: the best prior probability of a cut at one node.
* `Lower`: no rule for pruning the tree beats the sum over the nodes, `lower`.
* `Attain`: for small θ a rule attains it, `node_sum`. So `gain_rate` is the gain of the best rule
  from information at price 1/θ, `info_worth`.

Not here yet: the step from the model to samples. -/
