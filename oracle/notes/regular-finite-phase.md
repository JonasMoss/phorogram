# Hindsight over finitely many phases without a tail assumption

On the full line assume a density in H¹ with the intrinsic half-order L²
modulus on its derivative (`HalfSmooth`). For a fixed finite set of
deterministic functions $a_p:\mathbb N\to\mathbb R$ including the zero
function, consider all grids $(1/m,a_p(m))$, $m\ge1$. The eight-phase case
takes $a_p(m)=p/(8m)$, $0\le p<8$. The families need no moment condition.
The following argument uses the number of phases being fixed.

Write $R_f$ for the least deterministic risk over all widths and origins,
$L_p$ for the samplewise infimum for one origin function, and $L_P=\min_p L_p$.
All depend on $n$. In the notation of the line hindsight theorem, put
$Z_p=(R_f-L_p)/\gamma_n$ and $Z_P=\max_p Z_p$.

## The upper bound

For every deterministic $a_p$,

$$
\mathbb E (Z_p-1)_+ \longrightarrow 0.
$$

The proof uses the following generalizations in
[RegularSecond](../lean/RegularSecond/).

1. [NoiseMain](../lean/RegularSecond/LineSpline/NoiseMain.lean),
   `noise_upper_at`. For a set $S$ of near-optimal counts the heavy-bin
   coupling uses the image of $m\mapsto(1/m,a_p(m))$. The image has
   exactly $|S|$ elements since width determines count. The Gaussian bound
   already allows arbitrary origins. The light-bin inequality
   `light_tail_at` is uniform in the origin. Thus the sharp upper
   threshold has the same cardinality term as at zero.
2. [Menu](../lean/RegularSecond/LineFormula/Menu.lean),
   `near_menu_at`. Combine this estimate with `menu_crude_at`, which
   bounds all near-optimal deviations outside a set of probability
   $O(1/n)$. No grid outside the specified origin function enters this step.
3. [UpMain](../lean/RegularSecond/LineFormula/UpMain.lean) and
   [UpMean](../lean/RegularSecond/LineFormula/UpMean.lean),
   `value_upper_subset` and `upper_mean_subset`. The events being bounded
   concern only the subset of grids with origin $a_p(m)$. Use the full
   family to define the risk floor, to count the deterministic risk levels
   and to bound far deviations. Each restricted level occupies a subset
   of the full level's reciprocal-width indices. The upper bound therefore
   uses the full family's deterministic value $\Phi_n$. The mean argument
   integrates the crude and sharp probability bounds. It uses no upper
   deviation bound over the continuum near the optimum.
4. [PhaseFinite](../lean/RegularSecond/Aggregate/PhaseFinite.lean),
   `phase_upper`. Apply $\limsup\Phi_n\le1$ under half-smoothness.
   The single-phase infimum is measurable by countability and dominated
   by the loss at count one, so its expectation is well defined.

## From one phase to a finite union

Pointwise $(Z_P-1)_+\le\sum_p(Z_p-1)_+$. Hence the expected positive
part tends to zero. Let $A$ be the empirical anchored selector.
By [FreeGain](../lean/RegularSecond/Aggregate/FreeGain.lean),
$(R_f-\mathbb E L_A)/\gamma_n\to1$ with no tail assumption. The zero
phase is available, so $L_P\le L_A$ eventually on every sample. Consequently

$$
0\le \frac{\mathbb E[L_A-L_P]}{\gamma_n}
\le 1+\sum_p \mathbb E(Z_p-1)_+
    -\frac{R_f-\mathbb E L_A}{\gamma_n}\longrightarrow 0.
$$

The deterministic risk over the finite union lies between $R_f$ and the
anchored integer risk. Their difference is $o(\gamma_n)$ by the
half-smooth risk estimates. Thus finite-phase hindsight gains the full
leading constant against either deterministic benchmark. Restricting the
samplewise infimum to the experimental count menu gives the same conclusion
by the identical sandwich, since the anchored selector searches that menu.

For the empirical joint winner, the uniform score comparison and curvature
argument can use $L_P$ in place of the continuous best loss. The rounded
anchored reference grid is still available. This gives the same negligible
normalized expected regret relative to finite-phase hindsight.

For eight phases, Lean proves this transfer in [eight_phase_discrete](../lean/RegularSecond/Aggregate/PhaseNoMoment.lean). For any fixed finite family that contains the origin zero, Lean proves the conclusions above in [`finite_origins`](../lean/RegularSecond/Origins/Main.lean), [`anchor_regret`](../lean/RegularSecond/Origins/Main.lean) and [`family_gain`](../lean/RegularSecond/Origins/Main.lean). Only the variant with hindsight restricted to the experimental count menu is a paper argument.

The continuous **samplewise** benchmark remains separate. To conclude the
same regret relative to the infimum over all real widths and origins, the
existing theorem assumes `LogMoment f (1/4)`. No necessity claim follows
from this distinction.
