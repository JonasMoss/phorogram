# Review of the pilot transfer at the second transition

**Verdict.** I accept [pilot-second](../notes/pilot-second.md) conditional
on the cited crossing, one-cell, fixed-end and renewal arguments. I checked
the adaptation to a pilot using the same data and the extension to
$1/3<z<1/2$. This review does not establish all inputs independently or
constitute a Lean verification.

## Random retained spans

* Use the proof of [attainment](../notes/attainment.md) Lemma 8(b).
  The narrower small-variation condition in (5.1) need not hold on every
  root for steep $f$. Part (b) uses two fixed positive density bounds and
  pays $T\int_J|f'|^2=O_f(1)$. The one-bin competitor has existing grid
  ends. Cauchy–Schwarz uses the sum of $K_J^2$ over all cells.
* Missing a strip means a long bin covers its interior. The oscillation
  test is necessary off the maximal-function exception. Integrate the
  unconditional probability over deterministic places before enlarging
  by $O(\sqrt a)$, giving $O_P(a^{-1})$. The slope test costs $O(a^3D_n)$
  in length. A deterministic diagonal choice of $a$ suffices.
* On retained spans the centered pilot error has oscillation $O(1/T)$.
  Only boundedly many regular comparison bins can start in any cell,
  giving the required common integrable energy bound despite span
  selection. Each fixed local window lies inside a retained span with
  probability tending to one. Centering changes the square roots of
  scaled losses by $O_R(1/a)$ there. This excludes strictly improving
  limiting replacements. For two places use the union bound and the
  same uniqueness input as [MC](../notes/mean-constant.md).
* The absolute leaf errors from the proof of MC Theorem 2 justify
  omitting random roots. Its fixed-set conclusion alone would be
  insufficient. At fixed smoothing width the omitted smoothed integral
  vanishes, and smoothing width is sent to zero last.

## Crossing words and ties

Increasing targets allow at most one initial empty stretch per retained
span. Drop endpoint blocks before grouping words so the $O_P(Tb_0)$
crossing cost has no extra factor $M$. The simultaneous prefix bounds
avoid conditioning on pilot-selected crossings. Even for $d=\infty$
the finite-grid null event is null at each $n$, and the sampling union
is over sample blocks and levels independently of $G$.

The multiplier $n^2B^3/G$ and centered loss difference give an error of
order $\eta B^2R(\sum|m|+R)/G$, exactly (3). The quadratic term controls
this linear perturbation for bounded $G/n^2$. Equal slopes give identical
physical heights for every pilot. They cannot occur across a forced
endpoint even after replacing a short run with another optimum at the
same total. Merging would contradict forcing. This validates the
fixed-end argument for the reduced maximum.

For $1/3<z<1/2$ [return-branch](../notes/return-branch.md) gives the
needed stronger conclusion. Every primary optimum refines at zero cost
to elementary edges and odd unit pairs. Overlapping positive gains have
a unique winner off finitely many phases per word. Thus the refined
path is unique there. Merging its maximal runs of constant slope gives
the unique reduced optimum because these refinements only inserted
equal slopes. This proves equality of the two free averages. The
fixed-end argument uses irrational $z$ pointwise after finite-word
truncation. Strict monotonicity of $ds/f^3$ removes exceptional levels.

## Shrinking range

The stronger slope test costs $O_P(aP^{104-200})$ outside enlarged end
strips. The extra objective error is $O_f(P^{-52+39})=O_f(P^{-13})$.
This leaves the required $P^{-11}$ tolerance even with two comparison
errors. Positive frequency of good words suffices, so no rate of
decay of the omitted fraction relative to $(G/n^2)^{1/5}$ is needed.

The matching mean upper bound also works for measurable bandwidths in
the stated interval by [normal-grid-count](../notes/normal-grid-count.md)
Theorem 1. Use finitely many fixed shells covering $[0,1]$ of probability
at most $1/2$ and density ratio at most two, with dyadic $p_U\asymp T$.
Then $s_U\asymp_f1$. Each block meets boundedly many cells of $\mathcal J$
and conversely. Thus $\mathbb E D_n=o(1)$ bounds the averaged expected
squared supremum in (B) on each shell. The reflected Gaussian derivative
is deterministically bounded by $C b^{-2}=O(n^{2/5})$ by summing the
Gaussian tails of the reflected images. This supplies the other part of
(B). Theorem 1 gives $O_f(T^{4/5}G^{1/5}+T\log n)$, with the first term
dominant.
