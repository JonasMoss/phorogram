# A taut string penalty for empirical histograms

This is a paper proof extending the [compact budget theorem](../INTRINSIC-LEAN.md#pilot-free-budget-theorem).
The unpenalized theorem and its projection estimates are verified in Lean.
The extension below has not been formalized.

## Rule

Keep the same count-selected affine space $P$, dyadic grid, mandatory
cuts, budget and singleton fallback. Identify a partition with its empirical
histogram $H$. Every final height is the bin count divided by sample size
and width. Minimize
$$
  R(H)+J_n(H),\qquad R(H)=\tfrac12\|(I-\Pi_P)H\|_2^2.
$$
Use any measurable minimizer. With fixed $c\ge0$, two choices are

* **Direct TV**. $J_n(H)=c n^{-3/4}\operatorname{TV}(H)$.
* **Taut string**. Set $\epsilon=n^{-1/2}$ and take
  $$
  J_n(H)=c n^{-1/6} E_\epsilon(H),\qquad
  E_\epsilon(H)=\inf_{g\in BV[0,1]}
     \{\tfrac12\|H-g\|_2^2+\epsilon\operatorname{TV}(g)\}.
  $$

TV counts interior jumps only. In the second case the penalty in the
joint optimization has coefficient $c n^{-2/3}$ on TV. The string is
pulled around the integral of **each candidate histogram**. Its slope
$g$ is an auxiliary variable. The returned histogram is $H$.
The usual string around the interpolated empirical CDF followed by a
refit has a different objective. This argument gives no guarantee for it.

To compute $E_\epsilon$, average $g$ on each candidate bin. This reduces
squared error and cannot increase variation (sample one uniform point
per bin in order and apply Jensen). For bin widths $w_i$ and heights
$h_i$, the resulting weighted TV problem has optimality conditions
$$
 D_j=\sum_{i\le j}w_i(g_i-h_i),\quad D_m=0,\quad
 D_j\in\epsilon\,\partial |g_{j+1}-g_j|\quad (j<m),
$$
where the subgradient is evaluated at the signed jump. These are the
tube and contact conditions for the taut string. Existence of a
measurable outer minimizer follows from the finite table of counts
and the finite menu at each sample size.

## Why the budget constant survives

Fix $f\in H^1[0,1]$ a density and $\lambda>0$. Write $T=n^{1/3}$,
$B=\max(1,\lfloor\lambda T\rfloor)$, and let $C$ be a true-loss
minimizer over the same menu. Write $x=T\|H-f\|_2$, $y=T\|C-f\|_2$.
The menu theorem gives $E y^2\to G_f(\lambda)$ and $\sup_n E y^4<\infty$.
In particular $x\ge y$.

Here is a useful general perturbation condition. Suppose
$$
 T^2[J_n(C)-J_n(H)]\le u_n(x+y)+v_n y^2
$$
for deterministic nonnegative $u_n,v_n\to0$. Optimality gives
$$
 T\|(I-\Pi_P)H\|\le T\|(I-\Pi_P)C\|
    +\sqrt{2u_n(x+y)+2v_n y^2}.
$$
On nonsingleton menus let $a,b,w$ be the angle, bias and projected
noise bounds of [Design.Control](../lean/IntrinsicBudget.lean).
The triangle inequality and $\|\Pi_P(H-f)\|\le w+a\|H-f\|$ give
$$
 0\le x-y\le r_n+2\sqrt{2u_n(x+y)+2v_n y^2},\qquad
 r_n=2ay+4Tb+2Tw.
$$
Here $a\le1/2$ and $E r_n^2\to0$ by Cauchy–Schwarz and the control
estimates. On a singleton menu $x=y$. Put $z=\|x-y\|_{L^2(\Pr)}$.
It is finite since the grid and possible heights are finite. Squaring
and taking expectations yields
$$
 z^2\le 2E r_n^2+16u_n(z+2E y)+16v_n E y^2.
$$
Absorb $16u_nz\le z^2/2+128u_n^2$. Thus $z\to0$, and Cauchy–Schwarz
gives $E(x^2-y^2)\to0$. Both rules attain $G_f(\lambda)$ and have
vanishing scaled expected excess over the unrestricted capped oracle.

**Direct TV.** On the common $G$-cell grid the difference $C-H$ jumps
at most $2B$ times. Cauchy–Schwarz on the jumps and the discrete
difference operator bound give
$$
 |\operatorname{TV}(C)-\operatorname{TV}(H)|
 \le 2\sqrt{2BG}\|C-H\|_2.
$$
Thus a coefficient $\eta_n$ works whenever $T\eta_n\sqrt{BG}\to0$.
Here $G=O(T^{5/4})$, so $\eta_n=o(n^{-17/24})$ suffices, including
the stated choice. This argument does not establish direct TV at
a fixed multiple of $n^{-2/3}$.

**Taut string.** More generally take $J_n=\rho_n E_{\epsilon_n}$.
The map $\sqrt{2E_\epsilon}$ is 1-Lipschitz in $L^2$ by taking the
infimum of $\|(H-g,\sqrt{2\epsilon\operatorname{TV}(g)})\|$ over $g$.
Also $E_\epsilon(f)\le\epsilon\operatorname{TV}(f)$, finite by the
Sobolev assumption. Comparing $C$ and $H$ separately to $f$ gives
$$
 T^2[J_n(C)-J_n(H)]\le
 \rho_n T\sqrt{2\epsilon_n\operatorname{TV}(f)}(x+y)+\tfrac12\rho_n y^2.
$$
For the lower bound at $H$, use $(s-t)_+^2\ge s^2-2st$ for $s,t\ge0$.
Hence $\rho_n\to0$ and $T\rho_n\sqrt{\epsilon_n}\to0$ suffice.
For the choices above the latter product is $c n^{-1/12}$.
The penalty itself can be of the same order as risk. Only its
difference between competing fits needs to be small.

## Small implementation check

Run `python3 oracle/sim/penalized/string_score.py` from the repository
root. The [reference](../sim/penalized/string_score.py) enumerates
partitions, breaking scale ties by the smallest index. It checks the
weighted TV optimality conditions on 400 random inputs. The restart
algorithm follows [string.R](https://github.com/JonasMoss/phorogram/blob/9f4592276c5c1701aa90faec4dc8968c8b2729a6/oracle/sim/tautstring/string.R)
with unequal bin widths and candidate masses.

For 100 paired samples from $f(x)=2x$, $n=125$, $\lambda=c=1$,
the scaled mean integrated squared errors were 0.803 (residual),
1.080 (direct TV), and 1.024 (string). The two penalties changed
90 and 83 partitions respectively. These weights hurt in this example.
The experiment checks a small implementation and offers no tuning
recommendation. Only the inner string problem has an efficient
standalone solver here. For the residual and direct TV criteria, the [exact dynamic program](../sim/penalized/README.md) avoids enumeration. The auxiliary string objective still uses exhaustive search.
