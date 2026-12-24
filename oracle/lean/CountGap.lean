module

public import CountGap.Final
public import CountGap.Upper

/-! # The price of a finite menu of split fractions

Notation: C = `sharpC` is the constant of the free oracle on a Brownian path.

* `counting_bound` (Final): every family of partitions of [0,h] that is fixed before the path is
  seen, with at most A^N members with N knots, stays κ/A² per unit length above the optimum.
* `fraction_price` (Final): a recursive oracle with q split fractions has a limit constant of at
  least C + κ/q², for every density in H¹, if the scales are dense. `fraction_profile` and
  `fraction_liminf`: the same for every menu, for the profile and for the lower limit.
* `net_price` (Upper): if the fractions are a δ-net of [0,1], δ ≤ 1/4, the profile is also at most
  C + K √δ log(2/δ)⁵. `equal_price`: for q equally spaced fractions the constant lies between
  C + κ/q² and C + K log(q)⁵/√q.

The steps of the lower bound are:

* `Mrg` (Defs), `sav_le`, `adds_le` (Path): removing the knots of a partition in some order, and
  adding one knot to each bin, bounds its excess over the optimum from below.
* `exists_order` (Order): an order in which few knots have a large label.
* `factor_le` (Factor): for this order the exponential moment of the excess splits into factors.
* `leaf_small` (Leaf), `oneSign_prob` (Cyclic): the factor of one bin. A bridge changes sign near
  the ends of the bin, by a cyclic shift argument.
* `fixed_le` (Fixed): one fixed partition with N knots is within ε of the optimum with probability
  at most of order (K√ε)^N.
* `mesh_family` (Family): the union bound on a mesh. `family_gap` (Round): real knots.
* `shape_count` (Split): at most (4q)^N trees with N cuts.

The steps of the upper bound are:

* `exists_chain`, `knot_bounds`, `cell_bound` (UpChain): on a mesh, with a small price on knots at
  large ΔW²/L, the best partition has bounded slopes and no long bins.
* `net_tree` (UpTree): a tree with cuts in the net whose knots are near those of the partition.
* `tree_le` (UpMove): the cost of moving the knots, for one path.
* `exists_max`, `risk_le` (UpMax): the maximum of N squared normal variables, and the mean of the
  best cost on a finite mesh.
* `risk_step` (UpRisk): the mean over all paths. `block_risk`, `risk_all` (Upper): the choice of
  the lengths, and the step from one block of scales to all larger scales. -/
