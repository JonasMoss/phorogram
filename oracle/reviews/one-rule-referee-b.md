# Referee report B on one-rule.md: sections 3, 4, remarks 1 to 3

By a separate agent, condensed. Proposition 5 and the refereed parts of [attainment.md](../notes/attainment.md) (A) taken as given. The parts of [pilot-tail-upper.md](../notes/pilot-tail-upper.md) (PT) used here were checked too.

## Verdicts

| Claim | Verdict |
|---|---|
| PT (1), (2), noise bound, local limit passage | Correct |
| Choice of $Q$, for slow $b$, compact support and light tails | Correct |
| (3.1), (3.2), sum over shells, tolerance, net over $b$ | Correct |
| Proposition 6 for all $R\le B\le n^{2/3}$ | Correct. **Small gap** at a clipped shell (issue 1) |
| Theorem 3, $\int\sqrt f<\infty$, and Theorem 2(b) | Correct |
| $\int\sqrt f<\infty$ with monotone tails gives (T) | Correct |
| Proposition 7 | Correct. $c_0,\varepsilon_0,\lambda,B$ are absolute and free of $K$ |
| $\int\sqrt f=\infty$ forces $\int_{U_K}\sqrt f=\infty$ for every $K$ | Correct. It needs $f'\in L^1$ only |
| Theorem 3, $\int\sqrt f=\infty$ | Correct |
| Remarks 1 and 2 | Too strong as worded (issues 4, 5) |
| Remark 3 | Correct |

## Issues and what was done

1. **Clipped last shell. Minor gap, matters for Theorem 4.** Comparisons beyond $B$ are not allowed if knots are free only up to $B$. *Repaired:* the cells of the full shell and their envelopes serve every $B$.
2. **Free strengthening, adopted.** The minimum with $K^2$ in Proposition 7 was superfluous. So the dichotomy holds at **fixed** $K$, and the half with $\int\sqrt f=\infty$ needs no monotone tails, only $f'\in L^1$.
3. **$C$ against $C_D$ in (3.1).** Cosmetic. *Repaired.*
4. **"Extra bins".** Proposition 6 bounds the tail count, not the excess over $\kappa I(f)n^{2/3}$. The bias also moves the count, by $o(n^{2/3})$ without a rate. *Reworded.*
5. **$L^1$ noise** needs $\int\sqrt f<\infty$. *Repaired.*
6. **(8.3) in Proposition 7:** state the event for $\zeta-\beta$, choose $\delta$ before $n$, window radius $b\log^2n$. *Repaired.*
7. **Uniform global error over $[b_1,b_2]$,** as in report A, issue 2. *Repaired:* Proposition 5(c).

## Recomputed

* The subdivision sum, the stopping rule, Rosenthal, de-Poissonization, and the Bousquet exponents. The tolerance is tight at $B=n^{2/3}$.
* *The key step in Proposition 7.* The bias of $\zeta$ contributes $CK\omega^2/|R|$, and on $U_K$ the bound $Kf'^2\le\varepsilon_0f$ cancels $K$.
* Long bins, bins with the far end where $f$ is large or zero, step 5, the tiles and independence classes, the diagonal choice.
* Numerically: $\mathrm{TV}_S$, $P(S)$ and $\sigma^2$ stay below $0.6$ of their bounds (with $C_0=1$, without the floor $n^{-7/8}$) for the normal, triangular, $e^{-x^4}$ and Cauchy densities. $\sqrt{nb}\,\|g_b-\mathbb Eg_b\|_1$ at $n=10^3,10^4,10^5$ is $0.90,0.99,1.05$ for the normal and $2.5,2.8,3.3$ for the Cauchy, one sample each.

Bin counts were not simulated.

## Second reading

The strengthened Theorem 3 and all repairs in sections 3 and 4 were reread and found **correct**, with one exception. In Remark 1 the relation for the $L^1$ noise also needs monotone tails and $b\to0$.
*Example:* disjoint bumps at $x=k$ with mass $\asymp k^{-1.9}$ and width $\asymp k^{-0.9}$ have $\int\sqrt f<\infty$ and $f\in H^1$, but for $b\to0$ slowly the noise is much larger than $(nb)^{-1/2}$. *Repaired.* Three clarifications were also made. The equivalence of (T) and $\int f^{2/3}|x|^{-1/3}<\infty$ in Remark 3 was quoted, not rechecked.
A second attempt to break the dichotomy at $b=(K/n)^{1/3}$ failed.
