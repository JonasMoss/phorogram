module

public import Patterns.Example
public import Patterns.GroupRisk
public import Patterns.Third
public import Patterns.WindowTransfer
public import Patterns.WindowGap
public import Patterns.WindowPath
public import Patterns.WindowShift
public import Patterns.WindowMean
public import Patterns.WindowScale
public import Patterns.WindowLaplace
public import Patterns.WindowTail
public import Patterns.WindowClock
public import Patterns.WindowMove
public import Patterns.WindowGrid
public import Patterns.WindowUniform
public import Patterns.WindowProfile
public import Patterns.GroupWindow
public import Patterns.WindowStage
public import Patterns.WindowEnvelope
public import Patterns.WindowBridge
public import Patterns.WindowPatch
public import Patterns.WindowCheap
public import Patterns.WindowPlace
public import Patterns.WindowDebit
public import Patterns.WindowCharge
public import Patterns.WindowStrict
public import Patterns.TemplateExample
public import Patterns.TemplateSharp
public import Patterns.Single
public import Patterns.EqualMaximum
public import Patterns.EqualLinear
public import Patterns.Pruning
public import Patterns.Arithmetic
public import Patterns.Infinite

/-! # The recursive oracle that cuts into several pieces

A pattern (p₁,…,pₖ) with k ≥ 2 cuts an interval into k pieces with these relative lengths. The
oracle has a finite menu of patterns. It starts at [0,1], and at each node it stops or cuts by one
pattern of the menu. It knows the density and the sample. Some results allow infinite menus.

* `pattern_profile`: one continuous profile gives the scaled mean risk at every H¹ density. The
  logarithm of each piece is a period.
* `pattern_limit`: either all pieces are natural powers of one number, or the scaled risk
  converges to L ∫ (f|f'|)^(2/3) with one constant L for all densities, and L exceeds the constant
  of the free oracle.
* `pattern_gap`: every finite menu loses to the free oracle by a fixed margin.
* `Equal.equal_pieces` proves the two phase bounds, nonconstancy for k ≥ 3 and divergence of
  the ratio of the maximum to the minimum.
* `Equal.maximum_limit` gives the sharp leading constant for the maximum as k tends to infinity.
* `Equal.linear_oscillation` gives two different subsequential limits of the scaled empirical
  risk for every equal split and every nonuniform linear density.
* `half_third_sixth`: an example with one constant.
* `Window.dichotomy` proves that for nested finite menus, visibility decides between equal Brownian
  profiles and a uniform strict gain. `Window.third_gain` applies the strict case to halving
  with an additional cut at one third.
* `Template.decision` decides profile equality or uniform gain when adding the base pattern
  to a finite menu of its templates.
* `rational_limit`: for rational pieces the only exceptions are powers of 1/b with an integer b.
* `PTree.prune_least`, `best_pruning`: the recursion for the best pruning of a tree.
* `Window.infinite_upper`: an infinite menu with a common lower bound on the pieces has one constant,
  and finitely many of its patterns nearly attain it for samples too.

The files are:

* `Basic`, `Tree`: patterns, trees, and a binary tree with the same bins (`PTree.embed_in`), so that facts
  about one fixed binary tree carry over from `HaarRisk`.
* `Finite`: a common lower bound on piece lengths and countably many trees.
* `Cells`, `Visibility`, `Third`: visibility transfers log periods, with an obstruction for thirds.
* `WindowCost`, `WindowTransfer`: lower bounds on large intervals pass to visible trees.
* `WindowGap`: a missing mark forces excess bias unless there is a distant cut.
* `WindowPath`: a continuous path separates an invisible partition from all old trees.
* `WindowShift`: a finite list of inward shifts works for all positions and widths.
* `WindowMean`: visibility transfers the mean profile under simultaneous block bounds.
* `WindowScale`, `WindowLaplace`, `WindowTail`: the split recursion amplifies fixed-interval lower bounds.
* `WindowClock`, `WindowMove`, `WindowGrid`, `WindowUniform`: one unit-interval lower bound controls all roots.
* `WindowStage` shows that a uniform probability of saving on one graft implies a gap at every phase.
* `WindowEnvelope` proves that a linear bound around any Brownian time has uniformly positive probability.
* `WindowBridge` proves that resampling a bridge preserves the law.
* `WindowPatch` shows that pathwise gains on a tent neighborhood imply a uniform trial probability.
* `WindowCheap` and `WindowPlace` control replacement costs and find a node for the target.
* `WindowDebit` and `WindowCharge` charge the gap to every old competitor, at most one per leaf.
* `WindowStrict` proves that an invisible tree forces a uniform saving at every phase.
* `Template` decides whether every ordered tree occurs in some expansion.
* `TemplateCells` relates expansions to bins. `TemplateWindow` isolates each fixed shape.
* `TemplateProfile` proves Proposition 11 using the finite test and reachable windows.
* `TemplateExample` checks the two and three pattern menus for halving.
* `TemplateMinimum`, `TemplateOrder`, `TemplateSharp` prove that exactly 2^k − 1 templates suffice
  to make an omitted k-piece split redundant, and fewer cannot do so.
* `WindowAverage` proves the Brownian mean profile for arbitrary menus with a piece floor.
* `Single` proves Theorem 9 for one old split and any such enlarged menu.
* `Contrast`, `ContrastMoments`, `ContrastThirds`, `ContrastTail` compute and bound the split noise.
* `EqualCost` compares the optimal cost before and after one level of equal splits.
* `EqualPhase`, `EqualBounds`, `EqualThirds`, `EqualPieces` prove Theorem 5 for equal splits.
* `EqualMaximum` proves Corollary 5a by bounding one full period.
* `EqualBinary` identifies the two halving risks. `EqualLinear` proves Corollary 5b.
* `Group`, `GroupRisk`: adding a missing split can have vanishing mean advantage.
* `GroupWindow`: the missing midpoint split is visible in a double-length interval.
* `Prune`, `Value`: short nodes can be pruned, wide bins can be cut, and few trees remain.
* `Transfer`: the risk changes little if the signal and the noise change little.
* `Renewal`: a function below a two-term mean of its earlier values follows a periodic profile.
* `Homogeneous`: the Brownian recursion on an interval, its profile and its concentration.
* `WindowProfile`: Wiener scaling supplies the unit bound and proves equality under visibility.
* `Field`: exports this recursion alongside the interval value and white noise field.
* `Layout`: block limits give the limit for the oracle.
* `White`: the limit in Gaussian noise.
* `Empirical`: the limit for samples.
* `Pruning`: the recursions for the best pruning and for the best tree, and the gain of one cut.
* `Arithmetic`: rational pieces, and why infinitely many patterns generate a dense group.
* `Infinite`: finite parts of an infinite menu, and the upper bound for samples. -/
