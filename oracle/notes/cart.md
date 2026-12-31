# Why CART fails and greedy splitting works

*By AI agents. The two theorems have proofs on paper that another AI agent refereed. Neither theorem is in Lean. A separate [matched block comparison](cart-blocks.md) has a Lean proof, also for samples. No human has checked this note. This note can be read alone. The proofs are in the notes listed at the end.*

**The question.** Build a histogram by splitting: start with one bin, cut it where it helps most, go on in the parts. If the density $f$ is known, this is nearly as good as the best histogram that one can draw. When CART chooses cuts by empirical gain, it often does worse than equal bins in simulations. Why?

**The answer.** Moving a cut changes mostly the noise and hardly the signal. So the freedom to choose a cut is a freedom to choose noise. With $f$ known, a greedy tree uses it to *avoid* noise. CART uses it to *find* noise, since noise looks like signal in the data. Pruning comes too late: it can only keep or drop the cuts that were found.

![One bin, two cuts](cart-one-bin.png)

*One simulated bin of length 3, picked to show the difference clearly. The noise at the cut of CART has size 2.3 here. Over 20,000 such bins the mean is 1.9 for CART and 0.1 for greedy splitting. The signal is almost flat, the noise is not.*

## The setting

**One formula.** At the scale of the bins $f$ is a line and the sampling noise is Brownian motion $W$. Rescale so that the slope is one. A bin of length $l$ then costs $\frac{l^3}{12}$ for being flat, plus $\frac{(\Delta W)^2}l$ for noise. For $n$ observations a cost of $C$ per unit of length corresponds to the loss $C\,n^{-2/3}\int(f|f'|)^{2/3}$. All constants below are such $C$.

**One cut.** Cut a bin at fraction $p$. Let the *signal* be $\sqrt a$ with $a=\frac{l^3p(1-p)}4$, and let $Z$ be the *noise* of the cut, a standard normal variable for each fixed cut. Then

* the true cost falls by $a-Z^2$,
* the fit to the data improves by $(\sqrt a-Z)^2$.

**The two rules.** *Greedy* splitting knows $f$, cuts at the largest $a-Z^2$, and stops if that is not positive. *CART* sees only the data, cuts at the largest $(\sqrt a-Z)^2$, grows a large tree and prunes it.

**Perfect pruning.** To see if the pruning is to blame, give CART the best one there is: the subtree with the least true cost, chosen with $f$ *and* the noise known. No real pruning can do better. All results for CART below are for this one.

## What happens

![More choice helps greedy and hurts CART](cart-choice.png)

With one random cut in each bin nobody has a choice, both grow the same cuts, and the perfect pruning wins because greedy splitting stops too early. With two or more, greedy splitting gets better and better. CART never beats equal bins here.

| Cuts allowed in a bin | CART, perfect pruning | CART, best penalty per bin |
|:--|--:|--:|
| the middle only | 0.73 | 1.42 |
| best of 4 random cuts | 0.87 | 1.59 |
| best of 16 random cuts | 0.95 | 1.70 |
| all cuts in the middle half | 0.89 | 1.79 |
| all cuts, on a mesh of 1/64 | 1.30 | 2.03 |
| *for comparison:* | | |
| best partition | 0.22 | |
| greedy, $f$ known, all cuts | about 0.29 | |
| taut string | 0.66 | |
| equal bins of the best width | 0.825 | |

* **With perfect pruning the best choice is no choice.** Always cutting in the middle, which ignores the data, beats every version that we tried where CART chooses.
* **Pruning a large tree is no better than stopping early.** With the best penalty for each and at least two cuts to choose from, stopping early is as good or a little better.
* **Real samples look the same.** At $n=10^5$, with ten-fold cross-validation, CART has 1.9 to 2.6 for three densities, where the best partition has about 0.25.

## Theorem 1: with many cuts CART gets arbitrarily bad

Allow $M$ random cuts in each bin, or all cuts that leave pieces of length at least $\frac1M$.

**Theorem 1.** *There are absolute constants $c,C>0$ and $M_0$ such that*

* *for $M\ge M_0$, CART with perfect pruning costs at least $c\,(\log\log M)^{2/3}$ per unit of length, from every bin of length at least $10(\log\log M)^{1/3}$,*
* *greedy splitting costs at most $C$ per unit of length, for all $M\ge2$, for all cuts, and from every bin of length at least one.*

**Why, for CART.** Let $m$ be the typical size of the largest noise $|Z|$ in a bin, so $m^2\approx2\log\log M$.

1. In a short bin the signal is small, so CART cuts where the noise is of order $m$, and pays about $m^2$. In a long bin it does the same whenever it cuts off a short piece.
2. So a tree with final bins of length $l$ pays about $\frac{m^2}l$ per length for noise and $\frac{l^2}{12}$ for bias.
3. The best compromise is $l\approx m^{2/3}$, which costs about $m^{4/3}$. Pruning can only choose $l$.

**The hard step.** CART chose the bins as well. Could it lead itself into calm bins, where even the largest noise is small? One end of such a bin is an earlier cut of CART, so the noise has almost a local peak there. A given place is such a peak with probability about $\frac1M$, which just cancels the $M$ cuts on offer. That the path is *also* calm next to the peak has a probability that is smaller than every power of $\frac1{\log M}$. So calm bins are rare.

**Why, for greedy.** The middle has the largest signal. So the noise at the greedy cut is at most the noise in the middle, and the middle was not chosen by looking at the noise. More cuts cannot hurt.

## Theorem 2: even a little choice hurts CART

Theorem 1 needs cuts near the ends of the bins. Now forbid them. A cut may move by at most a share $\varepsilon$ of the bin around the middle.

**Theorem 2.** *Start from a bin of any fixed length. As $\varepsilon\to0$*

* *the cost of greedy splitting falls by $g\sqrt\varepsilon+o(\sqrt\varepsilon)$,*
* *the cost of CART with perfect pruning rises by $d\sqrt\varepsilon+o(\sqrt\varepsilon)$,*

*with explicit $g,d>0$ that depend on the length.*

So for small $\varepsilon$ CART is worse than a tree that never looks at the data.

**Why.** Near the middle the signal changes by order $\varepsilon$ and the noise by order $\sqrt\varepsilon$. So only the noise counts. Greedy splitting always moves to smaller noise. CART moves to a larger gap between signal and noise:

* If the noise is smaller than the signal, this makes the noise smaller when it is against the signal and larger when it is with it. Perfect pruning keeps cuts by the *size* of their noise, which does not show the direction. So the good and bad moves cancel exactly.
* If the noise is larger than the signal, the move makes it larger in both cases. A cut like that can be worth keeping for the sake of the cuts below it. This is the loss.

**Size.** From a bin of length 32, per unit of length, $g=2.04$ and $d=0.03$. The gain of greedy splitting is large, the loss of CART is small. For windows that are not tiny the loss is larger, and comes from terms that the theorem does not cover. Changes in simulation, with 65 cuts to choose from:

| $\varepsilon$ | CART, perfect pruning | greedy |
|:--|--:|--:|
| 1/64 | $+0.01$ | $-0.19$ |
| 1/16 | $+0.05$ | $-0.30$ |
| 1/4 | $+0.13$ | $-0.39$ |

## What is proved and what is not

| Statement | Rests on |
|:--|:--|
| Theorem 1 ([proof](why-cart-fails.md)) | refereed |
| Theorem 2 ([proof](window-cuts.md)) | refereed; the orders are in Lean, [`window_cuts`](../lean/WindowCuts/Main.lean) |
| With $M$ random cuts, CART with perfect pruning has one constant, and it is strictly above that of the best partition (0.22 in simulations) for every $M$ ([proof](grow-and-prune.md)) | refereed |
| With one random cut, no pruning that sees only the gains and the lengths comes near the perfect one, since a gain does not show the direction of the noise ([proof](grow-and-prune.md)) | refereed |
| With one random cut, the usual penalty $\lambda=2$ gives infinite mean cost if the tree is grown without limit. Stopping early with $\lambda=2$ does not ([proof](grow-and-prune.md), [proof](raw-trees.md)) | refereed |
| CART costs more than greedy splitting for all $\varepsilon$ from 0.005 to 1/24, from bins of length 2.4 to 3.5 ([proof](window-fixed.md)) | draft, computer-assisted |
| A middle-half CART split in each block of twice the optimal width loses to two equal bins, even if an oracle can undo splits and merge blocks ([proof](cart-blocks.md)) | Lean, also for samples |
| Middle-half CART to arbitrary depth in each block of twice the optimal width, even with perfect pruning ([two generations suffice](cart-two.md)) | Lean, conditional on three numerical bounds that are Computer-assisted ([`any_depth`](../lean/DeepCut/Local.lean)) |
| CART grown from one long root is worse than equal bins for ordinary $M$, or with cuts in the middle half ([code and numbers](../sim/cart/README.md)) | simulation only |

**Limits.**

* The constant $c$ in Theorem 1 is about $10^{-6}$, and $\log\log M$ grows extremely slowly. The theorem gives the reason and not the size. For real sizes there are the simulations.
* Theorems 1 and 2 are in the local model. For samples, the first part of Theorem 1 carries over if one starts from many equal bins, given one step of a draft. From one bin it holds for all real cuts with a small least width, and for cuts at midpoints with a small least width or count ([entry](../entries/fitted-trees.md#1-all-cuts)). For $M$ random cuts from one bin it is open.
* Theorem 2 is for a fixed starting length. That it holds uniformly for long bins is open.
* With the middle half, [the block result](cart-blocks.md) allows a fixed hierarchy above the CART cuts and no cuts below. The [two-generation draft](cart-two.md) allows arbitrary depth below each block. One long root remains open. The proof for explicit windows treats everything that CART could have looked at as known. In a window that wide, too little randomness is left.

## What does work

CART lacks the slope of $f$, not a better pruning. The [taut string](raw-trees.md) also builds a tree from the data alone, but it uses the direction of $f$ and cuts at the lowest point below the chord. It has 0.664 without any pruning. In fact CART becomes the string as soon as it is told the direction of $f$, see below. Estimating the slope first, from an average over many bins, and then placing the cuts gives the best constant 0.22 ([string slope rule](string-slope.md), in Lean). The [overview](adaptive-splitting.md) has the rest.

**CART that knows the direction is the taut string.** Let $f$ be increasing. In each bin let $T(p)$ be the chord minus the data path $S$, cut where $\frac{T}{(pq)^\gamma}$ is largest, and stop when $T\le0$ everywhere. CART maximizes $\frac{T^2}{pq}$, which is $\gamma=\frac12$ without the sign.

*Claim (paper, by an AI agent, not refereed).* For every $\gamma\in[0,1]$ the final cuts are those of the greatest convex minorant of $S$.

*Proof.* Let $m>0$ be the maximum, taken at $p_*$. Then $T\le m(pq)^\gamma$ with equality at $p_*$. The right side is concave in $p$, so it is below its tangent at $p_*$. Hence $S$, which is the chord minus $T$, is above a line that it touches at the cut. So the cut is on the minorant. At the end $S$ is above every chord, so nothing is missing. $\square$

The argument holds for every path $S$, so also for the empirical distribution function. In [simulations](../sim/cart_family/README.md) no other $\gamma$ beats the string without knowing $f$. Without the sign, $\gamma=0$ still costs 1.76 after pruning, against 1.99 for CART and 0.66 for the string. So what CART lacks is mostly the direction, and not a better weight.
