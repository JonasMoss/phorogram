# From a Brownian entrance to risk on a sample

This is a paper argument for the continuous-cut greedy rule in [the risk draft](greedy-risk.md). It uses the [new proof of entrance uniqueness](greedy-entrance-audit.md) in place of §6. The transfer works for two marks on the **same** sample. As a consequence it gives concentration of realized integrated squared error as well as the phase formula for its expectation. It does not settle constancy of the Brownian profile.

## Statement

Fix $\epsilon>0$. Allow $0<b=b_n\le 2-\epsilon$,
$$
 f_b(x)=1+b(x-1/2),\quad 0\le x\le1,\qquad T=(n b^2)^{1/3}\longrightarrow\infty.
$$
Run greedy splitting from the single root against $f_b$, or against $f_{\widehat b}$ with
$\widehat b=\operatorname{clip}_{[0,2]}(12(\bar X-1/2))$ estimated from the same observations. Always use empirical heights. Assume the Brownian entrance uniqueness claim of §6 for variance rates in compact subsets of $(0,\infty)$, which is also the unit-rate claim after a change of scale. Then for either output $H_n$ and every continuous weight $h$,
$$
\frac nT\int_0^1 h(x)(H_n(x)-f_b(x))^2\,dx -
\int_0^1 h(x) f_b(x)^{2/3}
P\left(\log_2 T-\tfrac13\log_2 f_b(x)\right)\,dx
\longrightarrow 0 \qquad\text{in }L^2. \tag{A}
$$
Here $P$ is the Brownian phase profile defined in §1. The same holds for any fixed interval indicator by continuous approximation from both sides and boundedness of $P$. In particular at $b=1$ the realized $n^{2/3}$-scaled squared error has variance $o(1)$.

If $b_n\to0$ while $n b_n^2\to\infty$, (A) with $h=1$ becomes
$$
\frac{n^{2/3}}{b_n^{2/3}}\|H_n-f_{b_n}\|_2^2=P(\log_2 T)+o_{L^2}(1).
$$
The variation of $f_b$ across the interval vanishes, exposing the profile without density averaging. For example, set $T=2^{\lfloor(\log_2 n)/6\rfloor+s}$ and $b_n=(T^3/n)^{1/2}$ to select any fixed phase $s$. This family provides a statistical characterization of constancy. For $b=1$ the same equivalence follows by the nonvanishing Fourier multipliers in §1 of the risk draft.

## Scaling and local convergence

Write $c=b$ for the true-target procedure. For the fitted one first use an auxiliary slope $c=\max(\widehat b,b/2)$. Then $b/c\le2$ and $K=\sqrt n|c-b|$ has all fixed moments bounded by Hoeffding's inequality, since the raw estimator has mean $b$. In particular $c/b\to1$ in every fixed $L^p$ because $\sqrt n b=T^{3/2}$. Put
$$
Z_0(t)=\sqrt{T/n}\{N[0,t/T)-n F_b(t/T)\},\qquad
Z(t)=\frac bc\{Z_0(t)+\sqrt{nT}(F_b-F_c)(t/T)\}.
$$
For each bin of length $l$ in $t=Tx$ coordinates, its cost in $n(b/c)^2\|H_n-f_c\|_2^2$ equals
$l^3/12+(\Delta Z)^2/l$. The positive scalar used for the total leaves all split choices unchanged. In particular the slope increment bound in §1 applies pathwise.

For every deterministic window of length $d\le T$ and every $p\ge2$, symmetrization and the maximal inequality for the signed partial sums give
$$
E\,\mathrm{osc}(Z_0)^p\le C_p\{d^{p/2}+d(T/n)^{(p-2)/2}\}.
$$
Indeed the number in the window has binomial mean at most $2nd/T$ and, conditional on that number $r$, the $p$th maximal moment after symmetrization costs at most $C_p r^{p/2}$ before rescaling. The drift inside braces in $Z$ has oscillation at most $Kd/(2\sqrt T)$, with $p$th moment bounded by $C_p d^{p/2}$. Since $T/n=b^2/T^2$, (3) of the draft holds with uniform constants, including on windows centered using independent marks.

Take a subsequence with $b\to b_*$ and $\log_2 T$ tending modulo one to $s$. Draw two independent uniform marks $U_1,U_2$ independent of the data and any tie randomness. Center the path separately at each mark by subtracting its value at $TU_i$. On fixed compact neighborhoods the joint limit consists, conditional on the macroscopic marks, of two independent two-sided Brownian motions of rates $v_i=f_{b_*}(U_i)$.

For the independence assertion, first condition on deterministic $u_{i,n}\to u_i$ with distinct interior limits. Disjoint windows of fixed lengths $d_i$ in the rescaled coordinate have masses $p_i\sim v_i d_i/T$. Their scaled centered counts have covariance $-Tp_1p_2=O(1/T)$ and variances tending to $v_i d_i$. The multivariate CLT applies since $\sqrt{T/n}\to0$. Conditional on both counts the two location samples are independent. Each conditional CDF on its window converges uniformly to the linear CDF and both counts diverge in probability. The uniform empirical bridge theorem therefore gives independent bridges independent of the limiting counts. Adding the count terms gives independent Brownian motions on those windows. Recenter at the marks and let the windows exhaust the line. The fitted drift vanishes on each fixed window in probability and $b/c\to1$.

This convergence along every pair of converging deterministic mark sequences implies uniform convergence of bounded continuous test expectations on compact sets of distinct interior pairs, by subsequence selection. For each mark, inside the nominal dyadic ancestor of length $2^{k+s_n}$ at any fixed largest index $k$, its relative position is uniform and becomes independent of its macroscopic location by Riemann sums. Finer offsets are obtained by iterated doubling, almost surely away from the discontinuities. The two offset grids are independent since the marks are independent. Thus the two limiting environments (macroscopic mark, grid and local path) are independent, with the path conditionally independent of the grid given its mark. No assertion of conditional independence given the observed splits is needed.

## From the environments to final marked outputs

For clarity the Brownian input needed here is the following. Given a two-sided path of positive variance rate and the independent nested grid, two limiting branches following the nominal halves at all sufficiently high indices, with the scaled errors supplied by §4, agree arbitrarily high almost surely under conditional coupling. The compactness and coupling in §§5–6 have to be used on the joint array including the path and grid. Equality of the marginal distributions of two branches alone would not justify the two-mark argument.

Here are details checking the use of §§2–5 under the rescaling.

* Each mark has the same large-ancestor estimates as in §4. In the microscopic bound for $M_k$, the smallest radius tested is $1/L\ge1/T$ at nominal length $L\le T$. Hence the second term in the oscillation bound is controlled by the first. The deterministic recursion (5) and the union bound over the two marks give tight successful-tail thresholds and tight scaled errors on those tails.
* Include the two thresholds, all fixed-index interval endpoints, local paths, grids and terminal outputs in the subsequence extraction. Allow a cemetery state after stopping, and use the right-continuous version of each counting path, retaining both one-sided limits for cuts. The almost sure representation can also include every finite branch history, so that the maximizing and stopping conditions are preserved. Convergence to a continuous limit gives convergence of both versions locally uniformly. The limiting intervals high in the successful tail inherit positive interior maximizers by midpoint comparison with strict slack. The scaled error bound $e_k\le L^{1/2}$ gives $O(L^{-1/2})$ location errors, also for their cuts by the same bound at the next level.
* Conditional on the mark and grid the normalized nominal midpoint bridge value has law $N(0,v_i/4)$. Its magnitude exceeds $L^{-1/4}$ eventually by summability. On the $O(L^{-1/2})$ neighborhoods of the three nominal locations the oscillations are at most $L^{1/8}$ eventually by Gaussian maximal bounds. The change of chord fraction is $O(L^{-3/2})$ and the whole nominal increment is $O(L)$ eventually. Dividing by $\sqrt L$, the residual perturbations are $o(L^{-1/4})$. Thus each high maximizing cut has nonzero residual and is a sharp extremum by §3. Each endpoint at sufficiently high indices is inherited from one of these cuts, because the two half choices recur infinitely often.
* The final output at the marked location is $Y=l^2/12+(\Delta Z/l)^2$ on its last bin, or its branch limit. The continuity argument below identifies the output uniquely from any sufficiently high limiting interval. Equality high in the tail thus forces equality of the outputs. Disintegrate a single limiting law given its environment and draw two independent copies conditionally. By the entrance claim these outputs agree almost surely, so the conditional law is a point mass. The same coupling with a Brownian comparison branch identifies the measurable output function with that of the Brownian comparison. Applying this to **each marginal** of the pair, the joint outputs are functions of the respective independent environments. A shared upper tree or fitted slope cannot supply an additional common variable in the limit.
* For any fixed $p<\infty$ the $Y$ have bounded $p$th moments. Follow the branch until a bad split or a length below 1 as in §2. At a bad length in $[d,2d)$ the oscillation $O$ on a deterministic window of radius $2d$ around the mark exceeds $c_0d^2$, and the final $Y$ is bounded by $C(d^2+O^2/d^2)$ by the telescoping slope inequality. The $q$th moment bound for $O$ gives probability $O_q(d^{-3q/2})$ conditional on the mark. Cauchy–Schwarz bounds the contribution to $E Y^p$ by $C_{p,q}d^{2p-3q/4}$, summable on dyadic scales for large $q$. On first reaching a length below 1 before such a failure the length is at least $1/4$, and the same slope bound on a fixed window gives every moment.

## Continuity audit at a stopped branch

The main issue at a stopping point is that small perturbations can create profitable cuts arbitrarily close to an endpoint. The following spells out the uniformity required in §3 of the draft.

The Brownian sharp-contact, uniqueness and no-positive-length infinite branch arguments of §3 apply simultaneously at all endpoints reached here. For the conditional bridge step in uniqueness, enumerate candidate endpoints by the argmin or argmax on rational intervals isolating them. Once these intervals are disjoint from a rational window around the candidate cut, the indexed endpoints and their values are exterior-measurable. One need not condition on their selection by the algorithm. On a compact interior subwindow the bridge law after subtracting the resulting chord is absolutely continuous relative to Brownian motion with an initial density. The reverse direction uses a reversed bridge. Hence the first-hit exclusion of zero residuals applies to this countable enumeration. For the two-sided pinned path one can subtract the value at a deterministic point to the left of all intervals and use increments as in the draft.

For a branch begun at two sharp endpoints with the mark strictly inside, positive maximizing cuts converge under uniform perturbations by uniqueness and the endpoint upper bound on gain. The mark is almost surely no extremum. If the limiting branch shrinks to a point, the slope change after reaching length $l$ is at most $l/2$, uniformly over all subsequent decisions. Otherwise the limiting branch stops at an interval $[a,d]$ between two sharp endpoints. Let $C$ bound the absolute chord slopes of every descendant of the approximating intervals plus half their original length. Such a common bound follows from convergence of the incoming slopes and telescoping. An endpoint moved by deleting a piece of size $r$ changes its path value by at most $Cr$. Because successive displacements of that endpoint have the same direction, its total change is bounded by $C$ times its net displacement.

Choose disjoint closed collars of radius $\rho$ around $a,d$ excluding the mark and so small that at either endpoint $e$,
$$
 |Z_\infty(y)-Z_\infty(e)|> (C+1)|y-e|,\qquad 0<|y-e|\le\rho .
$$
On $[a+\rho,d-\rho]$ there is a strict negative gain margin. Choose an arbitrarily small $\delta<\rho$ such that this margin persists for paths close to the limit and endpoints within $\delta$ of their limiting locations. For all sufficiently advanced approximations no endpoint can move into the closed annulus $\delta\le|y-e|\le\rho$, by uniform convergence, the net-displacement bound and convergence of its starting position. Starting within $\delta$, the only possible improving cuts are in the collars. The child containing the mark therefore still has both endpoints within $\delta$. Induction gives this for the entire remaining branch. Since $\delta$ can be arbitrarily small, the final averaged cost converges. This verification only needs continuity at intervals begun between sharp extrema, never at an arbitrary pair of random endpoints.

## Concentration and return to the true target

Let $\mathcal D$ include the data and tie randomness. For the unweighted case,
$$
 E(Y_1\mid\mathcal D)=\frac nT (b/c)^2\|H_n-f_c\|_2^2.
$$
For a continuous $h$ put $A_n=E[h(U_1)Y_1\mid\mathcal D]$. The second moment of $A_n$ is $E[h(U_1)Y_1 h(U_2)Y_2]$. The two-mark limit and uniform integrability show that this tends to the **square** of the limiting mean. The latter mean, by Brownian scaling and the comparison experiment with variance $v_i$, is
$$
 \int_0^1 h(x) f_{b_*}(x)^{2/3}P(s-\tfrac13\log_2 f_{b_*}(x))\,dx.
$$
Thus $A_n$ converges in $L^2$. The same argument gives this phase-tracking limit along the original sequence by continuity of $P$ and compactness. To see that the use of a bin average in $Y$ is harmless, the absolute discrepancy from integrating the weighted squared error directly with the same normalization is at most $E[\omega_h(l/T)Y\mid\mathcal D]$, with $\omega_h$ the modulus of continuity. Since $l^2/12\le Y$, the uniform moment bound and Jensen's inequality make this $o_{L^2}(1)$.

Multiplying by $(c/b)^2$ changes the result by $o_{L^2}(1)$ by Hölder and the moment estimates. Also
$$
 \frac nT\|f_c-f_b\|_2^2=\frac{n(c-b)^2}{12T}=o_{L^p}(1)
$$
for each finite $p$. Expanding the squared error and applying Cauchy–Schwarz handles its cross term even with the bounded weight. Finally the auxiliary and implemented slopes differ only on an event of probability at most $2\exp(-c_0 T^3)$. For either fitted slope $c'$ the achieved pilot error is bounded by the original one-bin error $c'^2/12$. Consequently the true error after scaling by $n/T$ is bounded by $C(T^2+n|\widehat b-b|^2/T)$, which has at most polynomial moment growth in $T$. This removes the auxiliary slope in $L^2$ and proves (A) under the stated entrance hypothesis.

## Reading off a Fourier coefficient with two ordinary fits

Return to $f=1/2+x$ and define $\widehat P_k=\int_0^1 e^{-2\pi i k u}P(u)\,du$. For $k\in\mathbb Z$ fixed let $m=\lfloor n/\sqrt{8}\rfloor$. Fit the greedy histogram to the first $n$ and the first $m$ observations of the same sample. Use either version of the method in (A), with the fitted version re-estimating its slope on each prefix. Then
$$
\boxed{
\sum_{j\in\{m,n\}}\frac{j^{2/3}}{\log 8}
\int_{0}^{\sqrt 2-1/2}
\frac{(H_j(x)-f(x))^2}{f(x)^{5/3}}
e^{-2\pi i k\log_8(j/f(x))}\,dx
\ \longrightarrow\ \widehat P_k \quad\text{in }L^2 .
}
$$
Indeed $e^{-2\pi i k\log_8 j}$ is a scalar of unit modulus. Apply (A) to the real and imaginary parts of the remaining weight, cut off on the indicated interval. For $s_j=\log_8 j$ and $y=\log_8 f(x)$ the resulting deterministic integral is
$$
\int_{-1/3}^{1/6} e^{-2\pi i k(s_j-y)}P(s_j-y)\,dy.
$$
This covers half a period. Since $s_m=s_n-1/2+o(1)$, the other fit covers the complementary half up to $o(1)$ in length. The triangle inequality in $L^2$ suffices regardless of the dependence between fits.

An alternative uses the three prefixes of lengths $n,\lfloor n/2\rfloor,\lfloor n/4\rfloor$ and the interior interval $[1/6,5/6]$ in every integral. Here $f(5/6)/f(1/6)=2$, so each fit covers one third of a period. With $b=14/9$ instead, a **single** fit on the whole support suffices, because $f_b(1)/f_b(0)=8$. Replace $j^{2/3}$ by $bn/T$ and $\log_8(j/f)$ by $\log_8(nb^2/f_b)$ in the formula, using $f_b$ throughout.

This identifies an observable for the exact ungridded rule in experiments with known $f$. Detecting a nonzero limiting coefficient at any $k\ne0$ would disprove constancy even for $b=1$. Consistency supplies neither a finite-sample error bound nor a test of exact zero. The finite-size bias and sampling noise still matter when the possible signal is very small.

## Recovering the whole AMISE curve with no smoothing parameter

A stronger diagnostic uses just those two ordinary fits and estimates **the actual range of the normalized leading coefficient**, with no truncation to a list of harmonics. Take $b=1$, $m=\lfloor n/\sqrt8\rfloor$, and $I=\int_0^1 f^{2/3}$. Use the circle $\mathbb R/\mathbb Z$. For $j=m,n$ push the positive measure
$$
\frac{j^{2/3}}{\log 8}\frac{(H_j(x)-f(x))^2}{f(x)^{5/3}}\,
\mathbf1_{[0,\sqrt2-1/2]}(x)\,dx
$$
forward under $u=\log_8(j/f(x))$ modulo one. Let $\mu_n$ be the **sum** of the two measures. Its limiting measure is $\mu(du)=P(u)\,du$. More precisely
$$
E\left[\sup_{A\ \mathrm{arc}}|\mu_n(A)-\mu(A)|^2\right]\to0. \tag{B}
$$
To prove this use the preceding Fourier convergence first for trigonometric polynomials, then all continuous functions by uniform approximation since the total masses are bounded in $L^2$. For each fixed arc sandwich its indicator between continuous approximations using positivity and the absence of atoms of $\mu$. Thus each discrepancy tends to zero in $L^2$. For a fixed fine grid there are only finitely many arcs with endpoints on it, so their maximum discrepancy does too. Enclose every arc between two such grid arcs, including empty and full if necessary. The deterministic difference in their $\mu$ masses is at most twice the mesh times $\|P\|_\infty$. This gives (B) by taking the grid fine **after** the limit. No independence of the two fits is required.

Put $a_0=\log_8(1/2)$ and $a_1=\log_8(3/2)$. Use the periodization of the following compactly supported kernel.
$$
K(y)=\frac{\log 8}{I}8^{5y/3}\mathbf1_{[a_0,a_1]}(y).
$$
Its support before periodization has length less than one and its integral is one. Then
$$
\widehat B_n(s)=\int K(s-u)\,\mu_n(du),\qquad
B(s)=\int K(s-u)P(u)\,du
=I^{-1}\int_0^1 f(x)^{2/3}P(s-\log_8 f(x))\,dx.
$$
Every positive superlevel set of a translate or reflection of $K$ is an arc, possibly empty. Integrating the indicator discrepancies over the levels bounds $\sup_s|\widehat B_n(s)-B(s)|$ by $\|K\|_\infty$ times the discrepancy in (B). Hence
$$
\boxed{\quad
\max_s\widehat B_n(s)-\min_s\widehat B_n(s)
\xrightarrow{L^2} \max_s B(s)-\min_s B(s).
\quad}
$$
The two fitted measures are atomless, so the curves are continuous. Computing the extrema on any grid with mesh tending to zero gives the same limit by uniform convergence and uniform continuity of $B$. The limit is exactly the difference between limsup and liminf of $n^{2/3}\operatorname{MISE}/I$ for **plain** greedy. It is zero if and only if there is a unique coefficient. Maximization can amplify finite-sample noise, and this consistency result does not give confidence limits.

For implementation use the kernel on the real interval before periodization. For each prefix and integer $k$ intersect the scoring interval with the arc preimage
$$
a_0\le s-\log_8 j+\log_8 f(x)+k\le a_1.
$$
Its contribution to $\widehat B_n(s)$ is simply
$$
\frac{8^{5(s+k)/3}}{I j}
\int_{\text{intersection}}(H_j-f)^2\,dx .
$$
The factors of $f$ cancel. Each bin contributes a difference of cubic primitives. For a fixed prefix at most two integers contribute. This uses two fits of the original continuous-cut estimator and no Brownian mesh.

One can also score against the fitted line in the numerator of the pushed measure. The total variation difference tends to zero in $L^2$ by Cauchy–Schwarz and the slope bound as in the transfer proof. The reference density in the weight and the coordinate transformation is still the specified linear density $1/2+x$.
