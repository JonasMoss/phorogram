# What do we want to prove about oracle histograms?

**Proposed priorities.** Tiers rank the questions by their role in the argument.
The [theorem inventory](theorems.md) records assumptions and proof status.
Here “written” means a proof is in the notes. Reviews in this repository are
by agents. Lean coverage is listed separately.

## Proposed scope for the count paper

Start with a known interval $[0,1]$, arbitrary knots and **every nonuniform
density in $H^1[0,1]$**. Allow zeros and flat pieces. A single bounded
interval satisfies (T) because $f$ is bounded and $\int_0^1|f'|<\infty$.
The uniform density needs separate treatment because one bin gives zero loss.
Keep the whole-line lower bound as a corollary where convenient. Defer
the whole-line upper bounds and pilot tails. The risk paper can keep its
whole-line scope.

| Compact result | Status and scope |
|---|---|
| Oracle count order | Lean, including zeros. |
| Sharp oracle risk, sharp count and Borel contents | Written for the full class. Present the order argument first. |
| Same three conclusions for a single data-driven pilot | [Compact Theorem 1 on the research branch](https://github.com/JonasMoss/phorogram/blob/d41ec6b4e992491fd6762a6b70f7ff5f9121115a/oracle/notes/one-rule.md). Written and agent-reviewed. Audit the compact risk argument and the transfer to all fits. |
| Stability for excess loss $o(n^{-7/3})$ | [Oracle](tolerance-extension.md) and [reflected pilot](attainment.md), relative to their own objectives. The full tolerance diagram is a separate problem. |
| Grid count and fluctuations | Retain extra hypotheses. Zeros can break the grid upper bound. The full variance and CLT question remains open even with nonzero derivative almost everywhere. |

**Proposed general pilot theorem.** Use [local moment expansions](pilot-expansion.md)
to separate slope bias, derivative consistency and stochastic error.
The draft covers signed linear smoothers with affine reproduction and gives
sharp expected risk plus count and contents in probability. It awaits review.

**Existing benchmark.** Reflect the Gaussian KDE at both endpoints, select
the bandwidth by least-squares cross-validation on the dyadic grid in
$[1/n,1]$, then fit to that pilot on the same sample. With unrestricted
knots the written theorem gives oracle risk, count and contents together.
For count and contents alone, $b\to0$ and $nb^3\to\infty$ suffice.
The [boundary example](attainment.md) shows why these conditions alone
do not ensure sharp risk. A computational grid needs its own count proof.

## Tier 1 — Why does the oracle need so many bins?

On $[0,1]$, about $n^{1/3}$ regular bins suffice for risk of order
$n^{-2/3}$. Yet when we let the oracle see the sample and minimize realized
integrated squared error over arbitrary knots, even its **smallest** optimal
histogram needs at least order $n^{2/3}$ occupied bins with high probability.
The additional bins can improve the leading risk constant while leaving
the risk rate unchanged.

Every bin carries its empirical mass. At fixed sample size take the smallest
and largest occupied counts among fits within $\tau$ of the infimum, then
let $\tau\downarrow0$ to obtain $m_n^-$ and $m_n^+$. This handles ties and
possible nonattainment. A lower bound on $m_n^+$ alone would leave open the
possibility that a much smaller fit does just as well.

**Lead theorem.** For each nonuniform $f\in H^1[0,1]$ or any density
$f\in H^1(\mathbb R)$, there is a $c_f>0$ such that

$$
\Pr\{m_n^-\ge c_f n^{2/3}\}\longrightarrow1.
$$

No tail assumptions. This is a statement about unrestricted oracle
optimization. Achieving the risk rate alone does not force this count.

| What we have | Evidence | What remains |
|---|---|---|
| Compact case, including zeros, plus matching expected upper bound for $m_n^+$ | [Lean](../lean/H1Counts/Final.lean) and [written proof](compact-h1-counts.md) | Present the lower bound first. Keep the compact upper bound alongside it to show sharpness. |
| Whole line, even a sharp almost sure lower bound | [Written proof, §10](limit-theorem.md#10-where-t-is-used-and-what-stays-open) | Extract a short proof of the order bound from the local crossing argument. Check explicitly that bins extending beyond the chosen interval cannot evade it. |
| Sharp risk and transfer to a feasible histogram on the paper's grid | [Risk manuscript](../note/histograms.tex) and proposed [cross-validation proof, §2](https://github.com/JonasMoss/phorogram/blob/d41ec6b4e992491fd6762a6b70f7ff5f9121115a/oracle/notes/one-rule.md#2-the-bandwidth) | Check the proposed extension to all of $H^1$ against the implemented criterion. Keep this risk claim separate from the count theorem. |

**Next compact task.** Assemble the oracle and pilot statements with the
same conventions for endpoints, empirical masses and optimization error.
Check the compact risk constant and the argument for random bandwidths
before relying on the joint conclusion.

**Optional whole-line proof.** Find one bounded region of positive mass where the
density varies. Show that enough disjoint local improvements are available
there to force the stated count simultaneously for all limiting fits.
The aim is a standalone argument that needs neither the value of the
universal constant nor control of the tails. The whole-line conclusion
already follows from the longer proof.

## Tier 2 — When is the lower bound sharp, and what fills the bins?

| Question | What we have | What remains |
|---|---|---|
| What is the leading constant? | The written lower bound is $\liminf n^{-2/3}m_n^-\ge\kappa I(f)$ almost surely, where $I(f)=\int(f\lvert f'\rvert)^{1/3}$. Under (T), both extrema converge after scaling to this constant almost surely and in every finite $L^p$. | Audit the dependence on the [local constant](mean-constant.md) and uniformity over fits in the [limit proof](limit-theorem.md). |
| Can the tails change the exponent? | Yes. [Heavy tails](heavy-tail-counts.md) can push expected counts arbitrarily close to linear. [Condition (T)](limit-theorem.md#0-statements) suffices for the matching limit. | Give an accessible sufficient condition and one counterexample to a universal upper bound. Keep the detailed classification separate. |
| How many observations does a typical occupied bin contain? | [Borel(1) law](limit-theorem.md) under (T) when $I(f)>0$, written. [Linear case](borel-law.md) in Lean. | Audit the passage from local frequencies to all optimal fits. |
| Does the implemented grid preserve the count? | [Grid law](grid-law.md) gives order $n^{7/20}$ for the normal oracle on the paper's grid. [Linear grid order](../lean/GridCounts/GridOrder.lean) is in Lean. | Prove or refute the same order for the same-sample pilot, starting with deterministic bandwidth. |

For the whole-line oracle with eventually monotone tails, a finite
$\mathbb E\log(1+|X|)$ suffices for (T). This is a convenient corollary.
The stronger requirement $\int\sqrt f<\infty$ arises in the separate
question of recovering the count across pilot bandwidths.

## Tier 3 — Further questions

* **Fluctuations.** [Variance and CLT](variance-h1.md) results cover regular cases.
  Remove the extra regularity condition or find a counterexample. Understand
  the second-order mean before replacing $\mathbb E m_n$ in the centering.
* **Numerical precision.** Extend the [linear tolerance results](tolerance.md)
  and settle the missing grid lower bound for $n^{3/4}\ll G\ll n^2$.
* **Pilot bandwidths.** Check the transition law and determine whether
  $\Phi(s)>\kappa s^{1/6}$ for every finite $s\ge0$. The
  [branch handoff](https://github.com/JonasMoss/phorogram/blob/d41ec6b/oracle/notes/handoff.md)
  distinguishes simulations, open questions and proofs awaiting a second read.
