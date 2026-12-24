module

public import CountGap.Final

/-! # A finite menu of split fractions costs at least κ/q²

Notation: C = `sharpC` is the constant of the free oracle on a Brownian path.

* `counting_bound` (Final): every family of partitions of [0,h] that is fixed before the path is
  seen, with at most A^N members with N knots, stays κ/A² per unit length above the optimum.
* `fraction_price` (Final): a recursive oracle with q split fractions has a limit constant of at
  least C + κ/q², for every density in H¹, if the scales are dense. `fraction_profile` and
  `fraction_liminf`: the same for every menu, for the profile and for the lower limit.

The steps are:

* `Mrg` (Defs), `sav_le`, `adds_le` (Path): removing the knots of a partition in some order, and
  adding one knot to each bin, bounds its excess over the optimum from below.
* `exists_order` (Order): an order in which few knots have a large label.
* `factor_le` (Factor): for this order the exponential moment of the excess splits into factors.
* `leaf_small` (Leaf), `oneSign_prob` (Cyclic): the factor of one bin. A bridge changes sign near
  the ends of the bin, by a cyclic shift argument.
* `fixed_le` (Fixed): one fixed partition with N knots is within ε of the optimum with probability
  at most of order (K√ε)^N.
* `mesh_family` (Family): the union bound on a mesh. `family_gap` (Round): real knots.
* `shape_count` (Split): at most (4q)^N trees with N cuts. -/
