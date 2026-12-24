module

public import ClassRule.Trees

/-! # The best histogram in a class, chosen from the sample

Fix a countable class of partitions of [0,1]. Its oracle knows the density and the sample. A rule
that knows only the sample can take the member whose histogram is closest to a good estimate of
the density.

* `class_risk`: at every sample size, the root risk of the rule is at most that of the oracle of
  the class plus twice the root risk of the estimate. The class does not enter the error.
* `class_data_driven`: one cross-validated spline serves every class and every H¹ density. The
  ratio of the two risks tends to one if the density is not uniform. The classes may change with n.
* `tree_rule`: for every finite menu of patterns, one rule computed from the sample picks a
  recursive partition and has the risk of the tree oracle to first order.
* `tree_rule_limit`: unless all pieces are powers of one number, this risk converges, with the
  constant of the oracle.

The files are:

* `Basic`: the comparison for one class, measurable rules, and large samples.
* `Trees`: the rule for recursive partitions. -/
