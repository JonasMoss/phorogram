# Exploration

*Written by an AI agent. No human has read this.*

Ideas that Jonas wants to look at before deciding whether to pursue them. Some results are proved here, and the entry [How rough may the density be?](../entries/roughness.md) states them. When an idea is taken up, its content moves to an entry. When it is dropped, its file is deleted.

| Note | Question | State |
|:--|:--|:--|
| [Which densities?](which-densities.md) | For which densities does the loss of the best histogram follow $n^{-2/3}J$, and is there a natural largest class? | Limits proved in the next note, the one after the data also in Lean. Minimax rates for each $V_p$ and what the spaces are like, written proofs, [checked by a second agent](../reviews/spaces-and-rates.md). The rest is sketches and numbers |
| [Our rule for rough densities](rule-for-rough-densities.md) | Does the rule for bounded variation have the limit $CJ$ for rougher densities? | Yes for $V_p<\infty$, $p>\frac23$, in [Lean](../lean/RoughRisk/Final.lean). At $p=\frac23$ no rule has it for all densities. Written proofs, [checked by a second agent](../reviews/rule-for-rough-densities.md) |
| [Unbounded densities](square.md) | Can the bound $f\le M$ go? | Yes, if $f^2$ replaces $f$ in the condition, for the best bins and for one rule from the data ($V_p(f^2)<\infty$, $p>\frac23$). Both limits after the data in [Lean](../lean/SquareRisk/Final.lean), the rest written proofs, [checked by other agents](../reviews/square.md) |
| [Sample and tree](sample-and-tree.md) | In white noise, is the worst risk of the best estimator the worst cost of a tree? | Yes up to constants, for classes closed under shrinking and swaps. Lean, and a written proof by the [referee](../reviews/approximation-referee.md) of the first version.|
| [Sample and tree for densities](sample-and-tree-densities.md) | The same question for $n$ observations from a density | Yes for densities $f\le M$, with constants that depend on $M$, and they must. Open for unbounded classes. Lean |
| [Addresses](addresses.md) | What replaces the cost of the tree for densities without a common bound? | Three lower bounds with absolute constants: unseen mass, noise, and addresses paid in relative entropy. An upper bound for every density, which gives $n^{-2/3}$ for $V_p(f^2)\le W$, $p>\frac23$. No upper bound for general classes. Also a histogram with this rate. Both rules are in Lean. Written proofs of the rest, the main ones checked by a second AI agent |
| [The second-order term](second-order.md) | For free bins: what comes after $CJ$, and does it rank the rules with the limit $CJ$? | A formula for the oracle's next term, with three small simulated constants, which agrees with samples from three densities. The excess of a pilot is quadratic in its slope error, so good pilots share the oracle's next term. Short proofs of five lemmas, not checked by a second agent. The rest is simulation and conjecture |
