# Referee report on three drafts about CART histograms

*Written by an AI agent acting as referee. No human has read it. Commit reviewed: `e8bde20d`.*

Reviewed: [cart-width.tex](../note/cart-width.tex), [cart-limits.tex](../note/cart-limits.tex) and [adaptive-trees.tex](../note/adaptive-trees.tex).

## Verdict

The main theorem of `cart-width.tex` may be cited as stated, in both directions and for both scores. I rebuilt its proof and found no error, and the peak estimate that it borrows from `cart-limits.tex` is correct and does transfer to samples, count floors and midpoints. The theorems on all real cuts and on very sparse cuts in `cart-limits.tex` may also be cited. I found no error in the mirror-cut theorem or in the three theorems of `adaptive-trees.tex`, but I checked some of their sample steps less closely, as listed at the end. No statement needs a mathematical repair; the findings concern short omissions, text that is out of date and one warning about practical sample sizes.

| Statement | Verdict |
|---|---|
| Width, Theorem 1: rate $n^{-2/3}$ if and only if $h_n\asymp n^{-1/3}$ | correct |
| Width, Theorem 1: oracle, full growth and price pruning have loss of order $h_n^2$ when $h_n\gtrsim n^{-1/3}$ | correct |
| Width, Theorem 1: $c_f(\log\log M)^{2/3}$ for all prunings at once | correct |
| Width, section 3: a child gets a fixed fraction of its parent's count | correct |
| Limits, section 3.2: two-sided Brownian peak estimate | correct |
| Limits, Theorem 2: all real cuts, lower and upper order | correct |
| Limits, Theorem 4: very sparse cuts | correct |
| Limits, Theorem 1: mirror cuts | no error found, sample transfer is terse |
| Trees, Theorem 1: global fit | no error found |
| Trees, Theorem 2: CART with a margin | no error found, one estimate is only cited (finding 4) |
| Trees, Theorem 3: small widths | correct |
| Trees, Proposition 5: mirror CART at the golden ratio | correct |

## What I checked in the main theorem

**Large floor.** Uniform concentration at tolerance $\epsilon h$ gives leaf lengths in $[ah,Ch]$ under either constraint. The bias lower bound holds for every pruning, because every node of the grown tree has length at least $ah$. The noise bound takes the supremum over all intervals that contain a fixed $x$, so bins chosen from the data cause no trouble.

**Exceptional events.** If the width is active, $\int G^2\le1/h$. If the count is active, a leaf shorter than $u$ holds at least $k_n\ge4$ observations. This has probability at most $Cn^4u^3$, so $\mathbb E L^{-2}\le Cn^{8/3}$, which is better than the stated $O(n^4)$. Cauchy–Schwarz with a bad event of probability $O(n^{-A})$ finishes the step. The same bound covers every pruning. The lower bound for small floors needs no such step, since probability tending to one is enough.

**Price pruning.** The score drop is $n\lVert G-H\rVert^2$, or a relative entropy that dominates it on bounded heights. It is at most $\lambda/(ah)$. Both are right.

**Small floor.** I checked these steps separately.

1. The coupling in the coordinates $y=n^{1/3}x$, with its bridge term and error $O(\log n/T)$.
2. Both gain comparisons. The upper one needs only a parent height bounded below, so it also covers a winner with a very short child. The lower one is used only at tests whose heights are bounded.
3. Rounding a test to a legal midpoint. On intervals of scaled length $M^{-1/2}/2$ the count is at least $cT^2/\sqrt M$, while $k_n\le T^2/M$. So the count floor never blocks a test.
4. The jump from a parent longer than $rT$, where $f'$ may vanish outside $U$. The gain is at least $cT^3$ and the signal at an end cut is $O(T^2\Lambda)$.
5. The slope of the signed root of the gain at a balanced winner, for both scores. It gives the two-sided peak with slope $O(\Lambda)$.
6. The calm on one side of the same point, from a cheap next cut.
7. The union bound: $O(\Lambda M)$ grid points, times $M^{-1}(\log M)^4$, times $e^{-c\sqrt{\log M}}$. This tends to zero. The union over the grid replaces any claim that the chosen cut is independent of the path.
8. The charging. Each retained cut pays at least $c\Lambda^3$ and serves scaled length at most $3\Lambda$. The bound holds for all prunings at once because the set of good points does not depend on the pruning.

**The peak estimate.** For the one-sided event the exact formula for drifted Brownian motion gives a probability between $1.96\,yK$ and $2.17\,yK$ for $yK\le0.1$, in line with $O(yK)$. The change of measure to the three-dimensional radial process is right, and its second moment is $O(y^2K^2)$. The exponent $(4/(3\sqrt3))^2/2=0.2963$ is below $0.3$ as claimed.

**Hypotheses.** `cart-limits.tex` assumes $f\in C^2$ and $f'\ne0$ everywhere. `cart-width.tex` assumes only a nonconstant $C^1$ density. This is enough: the peak estimate does not involve $f$, and section 3.1 needs only that $f$ is Lipschitz and that the node lies where $|f'|$ is bounded below.

## Findings

### 1. Serious for the survey, not for the proof: the lower bound says nothing at ordinary sample sizes

*Place:* `cart-width.tex`, theorem and the example after it.

The proof needs scales between $M^{-1/2}$ and $(\log M)^{-2}$. With all constants equal to one this range is empty until $M$ is about $5500$, so $n$ is about $1.7\times10^{11}$. The constant $c_f$ is not computed.

In my simulation with $f(x)=\frac12+x$ and least squares, the scaled loss $n^{2/3}\mathcal L$ of the best pruning was as follows (standard errors 0.03 to 0.06).

| $n$ | $w_n=n^{-1/3}$ | no width, one observation |
|---|---|---|
| 512 | 0.74 | 1.08 |
| 4096 | 0.84 | 1.26 |
| 32768 | 0.88 | 1.44 |

The effect of a small floor is visible, but these numbers cannot confirm a double logarithm. *Repair:* add one sentence that the theorem is asymptotic and that $(\log\log M)^{2/3}$ should not be used to predict a finite loss.

### 2. Out of date: open questions that the companions answer

*Place:* `adaptive-trees.tex`, end of section 8 and "Questions left open".

The text says that the bound for all real cuts is not transferred to one empirical root, that the mirror menu is the chief missing case, and that midpoint cuts and minimum counts are not analysed. `cart-limits.tex` and `cart-width.tex` now treat all three. `cart-limits.tex`, section 1, likewise calls the midpoint grid "a separate problem" without a link. *Repair:* replace these sentences by references. There is no circular proof: `cart-limits.tex` uses the floor removal of `adaptive-trees.tex`, which uses nothing from the other two.

### 3. Gap, filled: finite loss when $n$ is small

*Place:* `cart-width.tex`, section 1, "On failure".

The sentence that begins with three observations and then turns to four is hard to follow, and the bound needs $k_n\ge4$. This holds for large $n$ only. *Repair:* say that the statements concern $n\to\infty$. If a bound for every $n$ is wanted, note that $\mathbb E L^{-1}<\infty$ always. A short interior leaf puts three observations within $2L$, and a short end leaf puts two observations within $2L$ of the end. Both events have probability $O_n(L^2)$.

### 4. Terse: a second moment that is only cited

*Place:* `adaptive-trees.tex`, section 5, "Sample comparison".

The second moment $C(1+nl^3+Tl)^2$ for a local CART fit at fine floors rests on "the local argument" of `priced-trees.tex`, which was written for one prescribed fraction. The extension to a menu does work: replace the count $4^k$ of trees by $(4m)^k$ and use the uniform noise lemma of `adaptive-trees.tex`. *Repair:* write this out in two lines, with the price slack that absorbs the number of cuts.

### 5. Terse: the order of the constants in the peak argument

*Place:* `cart-width.tex`, section 2.

The constants must be chosen in the order $\beta$, then $\epsilon$, then $\xi$ and $c_0$, and only then $M$ large. The text allows this order but never states it. Since $C_\beta$ enters the bound on $\xi$, a reader has to check that nothing is circular. Nothing is. *Repair:* one sentence.

### 6. Small points

* `adaptive-trees.tex`, condition (largeprice): $\lambda>v_m$ follows from the second inequality and can be dropped.
* `adaptive-trees.tex`: the number $4.25<\tau_S$ comes from a program, so mark it Computer-assisted. The theorems do not need it.
* `cart-width.tex`: say that $w_n$ and $k_n$ are not random.
* `cart-limits.tex`, after Theorem 4: the open range is wider than "$w_n$ of exact order $1/n$". The upper bounds cover $w_n\ge n^{-2/3}$ and $nw_n\le n^{-\epsilon_0}$. Matching orders are missing between these two.

## Numerical checks

* On grown midpoint trees with 2000 observations, the identity between the loss, the leaf biases and $\sum Z_*^2$ held to rounding error for both scores. Both gain comparisons held at every candidate cut in nodes with at least six observations.
* With $w_n=2n^{-1/3}$ the best pruning, full growth and price 2 had scaled losses between 0.95 and 1.19 for $n=512$, $4096$ and $32768$, as the first half of the theorem predicts.
* An independent program for the mirror rule at $p=0.4$, price two, gave 0.9694 (0.0004) at $h=24$, $\delta=1$, against 0.9701 (0.0008) in the draft. At $\delta=1/8$ it gave 3.077, 3.127 and 2.857 for $h=24,96,384$, against 3.079, 3.132 and 2.855.
* $\lambda_0=1.74104$, $2\log(1/s)=1.92485$ and the ratio $0.9903$ are right.

## Dependencies

| Input | Used for | Status |
|---|---|---|
| Komlós, Major and Tusnády | coupling, all three drafts | published, source not opened |
| Empirical process maximal inequality, Bernstein, Gaussian concentration | noise bounds | standard |
| Renewal theorem (Janson) | mirror cuts, CART with a margin | published, source not opened |
| [cart-limits.tex](../note/cart-limits.tex), section 3 | lower bound in `cart-width.tex` | checked here |
| [adaptive-trees.tex](../note/adaptive-trees.tex), Theorem 3 | mirror cuts with no floor, likelihood | checked here |
| [priced-trees.tex](../note/priced-trees.tex) | bound 4.25, wide-bin coefficient, local second moment | [AI-refereed](allowed-bins-referee.md) by someone else, taken as input |
| [recursive-phase.md](../notes/recursive-phase.md) | idea of the delay argument | the draft repeats the argument, checked here |
| [why-cart-fails.md](../notes/why-cart-fails.md) | origin of the peak argument | its header reports an AI referee, not needed for the proofs |

`cart-width.tex` depends on no other project note than section 3 of `cart-limits.tex`. Nothing here is in Lean.

## What I did not check

* In the mirror-cut theorem: I followed the return lemma, the renewal equation and the order of limits. I read the conditional Poisson step and the claims of uniformity in price and floor, but did not work out every constant.
* In `adaptive-trees.tex`: the wide-bin limit for the global fit, the lower bound for cheap CART and the rate without a margin. I read these and saw no error. None of them is a numbered theorem.
* The simulation tables and the figure in `adaptive-trees.tex`, except three Gaussian CART values, which agreed within about two standard errors.
* The simulation figure for continuous cuts in `cart-limits.tex`. I ran the draft's own check script, and it passed.
* The literature statements and every question of priority. I opened no external source.
