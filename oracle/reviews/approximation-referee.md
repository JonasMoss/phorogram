# Referee report on view-approximation.md

*Written by an AI agent, not the author of the note. No human has read this. Version read: commit b18bb146. The corrections below are made in [the note](../simplify/view-approximation.md).*

## Verdict

**Payoff 1 is true as stated.** I found no wrong step, but several were only hinted at. The [full proof](../explore/sample-and-tree.md) is now written out, with constants: $\frac1{700}\sup_\Theta A\le R\le205\sup_\Theta A$. It is a little simpler than the first one. Nobody has checked the new text.

**Elsewhere** one claim was wrong, and three needed a condition.

## Payoff 1, step by step

| Step | Result |
|:--|:--|
| Upper bound, infinite trees, the additive $\sigma^2$ | Correct. The supremum of the noise over all trees has mean below $1.6$ after subtracting $12$ per node, so the best tree exists and the excess is a constant |
| Estimate $0$ if $A<\sigma^2$ on the class | Correct. A tree that is not empty costs at least $\sigma^2$, so $A=\sum b_I^2$, which is the risk of $0$ |
| The prior stays in the class | Correct. Shrink first, then swap. Signs are needed only for the bound by $\sum\min(b_I^2,1)$ |
| Visible leaves, fewer branchings than leaves | Correct, also for the separate trees outside $T$ |
| Energy inside $T$, $\frac m2$ to each chain | Correct. Hall's condition needs only the outermost chains of a set. Nested chains count in the size of the part below |
| Energy outside $T$, one unit to a node | Correct. Hall's condition is that $T$ with the added nodes is not better than $T$ |
| Energy goes to an ancestor chain | Correct. The chain is invisible, so what it gets comes from strictly below |
| Inside and outside together | The text did not say that these must be two priors. In one prior a chain of $T$ could have a second branch outside $T$, and the recursion would fail. With two priors, each set to $0$ elsewhere, it holds |
| Recursion for the second moment | Correct. If two copies part inside a chain, they are disjoint below it |
| $x_I\le2c_0(\cdot)+\sum2^{-m_i/2}$ | Correct, for $a_i\le m_i$. Also tried on 20,000 random trees with nested chains: the largest ratio at the top was $0.83$ (**Simulation**) |
| From the second moment to the risk | Correct. $\mathrm{mmse}(1)\ge E-2x$ |
| $\sum2^{-m_i/2}>\frac E4$ | Correct, and the case is not needed. Each term is at most $1$, and there are at most twice as many chains as visible nodes. So the risk is at least $E-4\,\#\{\text{visible}\}$ always, and short chains need no separate treatment |

**Both conditions are needed.** This is new in the text. Without (ii) a class can have its one large coefficient at a known deep place. Without (i) the jump at $\frac13$ with all its swaps has risk $O(\frac1n)$ and $A\asymp\frac{\log n}n$. The note said that this class violates (i), but not that its risk is small for all swaps at once.

## Errors and missing conditions elsewhere

1. **"One best shift gains nothing" (wrong).** The [note it cites](../notes/translated-haar.md) proves a floor of $0.686\,J$ for the best shift. The fixed tree has about $0.722\,J$ by simulation, and whether the best shift beats it is open.
2. **The jump at $\frac13$.** The bound $O(\frac1n)$ for two fitted bins needs an edge that stays away from $0$ and $1$. Otherwise a very short bin around one observation has the best fit.
3. **The $K$ jumps.** "The same argument" needs known cells with exactly one jump in each, away from the ends of the cell. If a jump may be missing, the fitted edge follows the noise, and I do not see $O(\frac Kn)$ from this argument. The conclusion stands, since one such class is enough.
4. **The factor $1.94$.** The constant is right: $\mathbb E\min(1,Z^2)=1-2\varphi(1)=0.516$, and the ratio falls up to $|\theta|=\sigma$ and then rises. But it holds only if each coefficient may be kept or dropped on its own. It is not a bound for trees.

## Other checks

| Statement | Result |
|:--|:--|
| Limit in payoff 2, $V_p(f^2)\le W$ | Correct. A period has mass $\frac43L^{1/2}h^{3/2}$, the intervals of length $2h$ stay below the floor, and longer cuts see no difference. $V_p(f^2)\le L^p$ for a Lipschitz constant $L$. The note now says what $f^2$ is on the rest, and that $V_p(f)$ is not bounded here |
| Exact mean loss of fixed bins, section 1 | Correct |
| Hardest local alternative, $3^{1/3}$ and $3^{2/3}$ | Correct by my own calculation for a line: $\omega^3=3\lvert f'\rvert\varepsilon^2$ with $\varepsilon^2=f/n$ |
| Price $2\log(n^{-1/3}/w)$ as $2\log(N/k)$ | Correct with $N=\frac1w$ and $k=n^{1/3}$ |
| The Besov ball has no smooth function | Correct. Every level adds about the same to $\sum\lvert b_I\rvert^{2/3}$ |
| $V_p\le v$, $f\le M$: both sides agree in rate | Correct. Payoff 2 covers $p>\frac23$ only. At $p=\frac23$ the tree is in the proof of the known upper bound. The note now says so |

## Not checked

Payoffs 2 and 3, which the coordinator checked. The literature: I opened none of the cited papers, and did not search for payoff 1. The formula for the information in Gaussian noise is cited from general knowledge.
