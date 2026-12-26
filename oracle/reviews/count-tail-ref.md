# Independent AI review of the microscopic count profile

**Verdict.** I accept [the note](../notes/count-short-tail.md) as a paper
argument conditional on the cited results in LC, CB and RF, including
the identification of $\kappa$. I found no blocking gap. This is genuine
progress on [issue 5, part 4](https://github.com/JonasMoss/phorogram/issues/5).
Existence and equality after rescaling of the two limiting total counts
remain open, as does transfer to a joint sample limit. Lean's
`phi_limit` concerns the cost. I did not formally verify these arguments.

* **Candidate sums.** The exponent $1/4$ leaves the return shells
  summable, with factor $(T/R)^{1/4}$. In both models the level cost
  $2^{-4b}$ absorbs $2^{5b/2}$. The alternative smaller base gives
  the count bound without circularity. The log of the polynomial
  prefactor divided by $J$ vanishes at each fixed resolution. The
  restriction to $T_M\le M^4$ is imposed only when bounding the optimum.
* **Gaussian tests.** CB's coarse local-time argument only needs
  $v\to0$ for the polynomial net of lines and predictable increment
  tests. LC's subdivision can use the one-sided deficit bounded by the
  target at large depths. For the split step, first fix the candidate
  times and condition on their values and the coarse skeleton. Each
  counted cell has no prescribed interior knot. The independent
  midpoint variances are $u$ and the list of trials is measurable
  under this conditioning. A missed positive window implies many
  trials pathwise, so conditioning on positivity or good leaves is
  unnecessary. The normalized loss is at most a constant times
  $\sqrt{u/w}/p$, giving $O(\sqrt{u/w}+D^{-2})$.
* **Returns.** The possible starts for the first middle return occupy
  at most the preceding truncated gap, independently of future gaps.
  At eligible returns $H'/A=1/(Dd^2)$ and
  $h'z(\eta A-H')^2\sim\eta^2D^2/d\to\infty$. This justifies the
  rotation test even for slowly growing $D$. The renewal bridge
  likelihood ratio applies to disjoint first-hit prefixes before
  the prescribed right end. Successive conditioning suffices. The
  bound on $\mathbb E Z/M$ after the chain limit is
  $\xi+O_\xi(1/d+1/h)$, giving the required error after fixing the
  middle-window parameters.
* **Absolute continuity.** The enlarged rational strips have measure
  $O_{a,F}(\delta+\delta^2)$ since $zaH=a/h^3$. Counting occupied
  boxes before conditioning on the phase avoids bias from selection.
  In each translated block of $q$ indices the accumulated error from
  the rational approximation is at most $2/h$ after absorbing the
  initial offset into the translation. The weighted transition bound
  follows, and it is important that each finite cover is fixed before
  taking the weak limit. The open-set inequality and inner regularity
  then exclude singular mass.

For the remaining comparison, the small-duration bound makes matching
on a sequence of fixed thresholds decreasing to zero sufficient.
The common leading tail alone leaves the mass on every bounded interval
undetermined. Even a smooth perturbation there changes the total while
preserving the two leading tail formulas.
