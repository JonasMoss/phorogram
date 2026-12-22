# Review of pilot-tail-upper.md

Scope: every step of [the note](../notes/pilot-tail-upper.md), the four points named in the [handoff](../notes/handoff.md), and the use of [attainment.md](../notes/attainment.md) (A), (5.1), §§6–8. A's own results are taken as refereed. One reader.

## Verdicts

| Claim | Verdict |
|---|---|
| 1. Unrestricted fit, $\alpha>1$, or $\alpha=1$ and $a>2$ | **Correct** |
| 2. Cauchy: upper bound $T^2(1+L^{1-a/2})$, threshold $a>2$, order $n^{2/3}\sqrt{\log n}$ at $a=1$ | **Correct**, with the lower bound of A, Theorem 5 |
| 3. Core $\pm\lceil\log(en)\rceil$, count, contents and risk | **Correct** |

No gap found. **The statements are much weaker than the argument.** [one-rule.md](../notes/one-rule.md) states what the same proof gives: every bandwidth with $nb^3\to\infty$ works if and only if $\int\sqrt f<\infty$.

## The points in the handoff

1. **All limiting fits at once.** Correct. The cells $J$ are deterministic, because the stopping rule uses $f$ and $\mathbb Eg$ only. $Y_J$ and $K_J$ in A (5.1) are functions of the Poisson increments in $J$ and serve every fit. The pilot enters through $\min_c\|g-f-c\|_{2,J}$ only, so its dependence on the sample does no harm.
2. **Conditioning on the sample size.** Correct. Only (2) is Poissonized. The cost $O(\sqrt n)$ is absorbed by $O(n^{-D})$. The noise (3) is estimated for the sample itself.
3. **The shell variance.** Correct. For $\|h\|_{L^2(S)}\le1$, $\mathbb E(\varphi_b*h)(X)^2\le\sup_{S^*}f\,\|h\|^2+$ Gaussian tail $\le CQ/r$. Using $\sup f$ over the whole line here would lose the factor $Q/r$. I recomputed the exponent: with $nt^2=Q/b$ the three ratios are $r/b$, $\sqrt{nQ}$ and $\sqrt{nQ}$.
4. **From local results to expanding intervals.** Correct. $n\to\infty$ first with $R$ fixed, then $R\to\infty$. The tail bound is uniform in the fit, and the lower half is local.

## Computations repeated

* *Stopping rule.* $n|J|V_J^2\le P(J)/|J|$ gives $n|J|V_J\le\sqrt{\lambda_J}$. This is the new idea. It moves the bias of the pilot into $Y_J$, so no smallness of $\|\mathbb Eg-f\|$ is needed.
* *Subdivision.* With the stated number $M$ of pieces, $\sqrt{Mnq}\le C(n^{7/12}\sqrt q+T^2(wqV)^{1/3})$ and $nwV/M\le T^2(wqV)^{1/3}$.
* *(4).* $(wqV)^{1/3}\le CQ^{2/3}$, and $T^{-2}n\sqrt r\sqrt{Q/(nb)}=L^{-a/2}r^{(1-\alpha)/2}$.
* *Cutoff.* $B^{1+\alpha}=nb$ gives $T^{-2}nB^{-\alpha}=L^{-a/2}B^{(1-\alpha)/2}$, the last term of the shell sum. $nB^{-\alpha}\ge n^{1/3}$ up to logarithms.
* *Tolerance.* $n^{3/2}\sqrt{\tau_n}\sqrt B=o(T^2)$, so the bounds hold for all of $\mathcal H_n$, not only for limiting fits.

## Minor

1. (3) as written needs $b$ to be a negative power of $n$ up to logarithms. If $b\to0$ more slowly, $\exp(-cr/b)$ is not summable, and $e^{-r^2/8b^2}$ is not negligible against $Q/r$. Neither matters for the bandwidths of the note. one-rule.md, (3.1), has the general form.
2. "For small cells the $p$th centered moment is $O_p(\lambda_J)$" uses $\lambda_J\le4$. Say so.
3. Claim 3 needs $M_n\le n^{1/6}$ for the outer cells. True for large $n$.
