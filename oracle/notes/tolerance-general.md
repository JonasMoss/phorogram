# The number of bins within a tolerance, for general densities

$f$ is a density on $[0,1]$ with $f\in H^1$, not uniform. $L(B)=\int(H_B-f)^2$ is the loss of the histogram with partition $B$, and $L_*$ is the infimum over all partitions. $K_\tau$ is the least number of bins of a partition with $L\le L_*+\tau$. $T=n^{1/3}$. "With high probability" means with probability tending to one.

**Status.** Paper proof, and a Lean proof of (L) and of (U) in the form where the constant in (U) depends on the allowed probability of failure. A referee has confirmed (L), (U) and the remark on $Q=\infty$ ([report](../reviews/tolerance-general-referee.md)), and this version contains the repairs. The proof of (L) is the shorter one from section 7 of the report. It has been read by a second reader. Not simulated. (L) is formalized: `needed_small` in `Tolerance/Small.lean` (section 7). Both bounds together are `needed_small_order` in `Tolerance/Order.lean`. (U) as stated below, with one constant for all probabilities of failure, is not formalized. The case of linear $f$ is Theorem 1 of [tolerance.md](tolerance.md), by another method for the lower bound. The scale $\tau=\delta n^{-2/3}$ is formalized (`Tolerance/Needed.lean`).

## 1. Result

**Theorem.** Let $\tau_n>0$ with $\tau_nn^{2/3}\to0$.

* *(L) Lower bound, every $f$ that is not uniform.* For every $M>0$ there is $c=c(f,M)>0$ such that, with high probability,
$$K_{\tau_n}\ \ge\ c\,\min\{(n/\tau_n)^{1/5},\,n^{2/3}\}\ \text{ and, if }\tau_n\le Mn^{-7/3},\quad K_{\tau_n}\ge c\,n^{2/3}.$$
* *(U) Upper bound, $\inf f>0$.* There are $C$ and $M_0$, depending on $f$ only, such that, if $\tau_n\ge M_0n^{-7/3}$, with high probability
$$K_{\tau_n}\ \le\ C\,(n/\tau_n)^{1/5}.$$

So the conjecture in [next-plan.md](next-plan.md) is true as stated, and the range is slightly larger: a large multiple of $n^{-7/3}$ is enough, $\tau_n\gg n^{-7/3}$ is not needed. The derivative $f'$ need not be bounded.

**The condition in (U).** It cannot be dropped. Suppose $Q=\int|f'|^{2/3}f^{-1/6}=\infty$. Such densities exist (`exists_budgetQ_top`). Then there is a sequence with $\tau_nn^{2/3}\to0$ and $K_{\tau_n}(\tau_n/n)^{1/5}\to\infty$ in probability. Indeed, for $\tau=\delta n^{-2/3}$ the limit of $K_\tau(\tau/n)^{1/5}$ in probability is $\delta^{1/5}G^{-1}(O+\delta)$ by `needed_whp`, and this tends to infinity as $\delta\to0$ by `needL_slow`. 

*The choice of the sequence.* Let $\varphi(\delta)$ be this limit. For $\delta_k=1/k$ choose increasing $n_k\ge k^{15}$ such that for all $n\ge n_k$ the event $K_{\delta_kn^{-2/3}}(\delta_kn^{-5/3})^{1/5}\ge\frac12\varphi(\delta_k)$ has probability at least $1-\frac1k$. Put $\delta_n=\delta_k$ for $n_k\le n<n_{k+1}$ and $\tau_n=\delta_nn^{-2/3}$. Then $\tau_nn^{2/3}\to0$, $\tau_nn^{7/3}\to\infty$, and $K_{\tau_n}(\tau_n/n)^{1/5}\to\infty$ in probability.

So $Q<\infty$ is necessary for (U). I do not know whether it is sufficient. If $\inf f>0$ then $Q<\infty$.

**Notation.** $s=\tau n^{2/3}=n\tau/T$ is the tolerance per unit of natural length. Always $w$ is a number of the form $T2^{-N}$ and
$$X_w=Tw^{-1/2}.$$
With $w\asymp s^{2/5}$ we get $X_w\asymp Ts^{-1/5}=(n/\tau)^{1/5}$. The condition $w\ge MT^{-2}$ is $\tau\ge M'n^{-7/3}$, and $w\to0$ is $\tau n^{2/3}\to0$.

**The four questions of the plan.**

* *`curve_cells_all` is uniform in the depth.* It has one constant for all depths $i\le d+J$, and its condition on the depth is only $n2^{-i}\ge1$. So the depth may grow with $n$.
* *`ups_lower`, `unit_shift` and `grid_sum` are not needed with an error of order $wT^2$.* The error $\delta T^2$ with a fixed small $\delta$ is enough, because it is an error for each level. The levels in use are $|b|\le\sqrt w\to0$, so for every fixed $\delta$ they are in the allowed range when $n$ is large (Lemma 2).
* *Uneven cells.* With $\lambda=T^2w$ expected observations per window, a fixed large $\lambda$ has to be allowed. Then a fixed share $e^{-c\lambda}$ of all windows has too many observations, but the gap is small only in a share $\sqrt w$ of the time. So one has to exclude that the windows in use are the uneven ones. Windows that start at stopping times do this (Lemma 4).
* *The new observations in one cell are not used.* That proof gives a bound for the mean of a priced loss. For $s\le T^{-1/2}$ I see no way from there to a statement in probability. The proof below replaces it by a union bound over all partitions with few bins. It works because few bins are described by few bits (Lemma 3).

## 2. Setting

Events need not be measurable. "With high probability" means that the event contains a measurable event of probability tending to one, as in `WHP`.

$F(x)=\int_0^xf$ and $y=F(x)$ is the time. *Cells* are dyadic intervals in the variable $y$. A cell of level $i$ has length $2^{-i}$ in $y$, natural width $w_i=T2^{-i}$, and $\lambda_i=n2^{-i}=T^2w_i$ expected observations. Only levels with $\lambda_i\ge1$ are used. For $x\in[0,1]$ let
$$Z(x)=\#\{k:X_k<x\}-nF(x),\qquad U_B(x)=n\int_0^x(H_B-f),\qquad g_B=Z-U_B .$$
So $g_B$ is the empirical count before $x$ minus the fitted count. It is zero at the knots. Its only jumps are $+1$ at the observations and between them it is continuous and nonincreasing. So **it takes every value that it passes downward**.

$\Delta$ is a fixed dyadic interval of length at most $\frac12$ in $y$, and $S=F^{-1}(\Delta)$. We assume $f\ge\kappa>0$ on $S$, and $f\le K_1$ on $[0,1]$. For (U), $\Delta$ is each of the two halves of $[0,1]$. For (L), $\Delta$ is chosen in section 4.

**Poisson process.** Under a Poisson process of rate $n$ in the variable $y$, an event that depends on the points in $\Delta$ has a probability that is at least a constant times its probability for the sample, since $\Delta$ has length at most $\frac12$. So events of small probability may be computed for the Poisson process. The increments of $Z$ in different cells are then independent.

**Energy.** Let $A_1$ be a constant such that $nL_*\le(A_1-1)T$ with high probability. It exists by equal bins. All partitions of interest have $nL(B)\le A_1T$. With $u=U_B/T$ and the natural time $t=Ty$,
$$\int_{T\Delta}(du/dt)^2dt=n\int_S\frac{(H_B-f)^2}f\,dx\le\kappa^{-1}A_1T.\tag{2.1}$$
Let $z=Z/T$. In natural time $z$ is a compensated Poisson process with rate $T^2$ and jumps $1/T$. "Energy" of $B$ on an interval is the integral of $(du/dt)^2$. Constants $C$ depend on $\kappa,K_1,A_1$ only.

## 3. Time in a tube

**Lemma 1 (time in a tube).** Let $z$ be a compensated Poisson process on $[0,1]$ with rate $\varepsilon^{-2}$ and jumps $\varepsilon\le1$.

*(a)* There is a random $Q\ge1$ with all moments bounded uniformly in $\varepsilon$ such that $|\{t:|z-u|\le a\}|\le Qa$ for all $\varepsilon\le a\le1$ and all $u$ with $\int(u')^2\le1$.

*(b)* Let $0\le\beta<\frac29$. For each measurable $D\subseteq[0,1]$ of measure at most $\nu>0$ there is $Q_D\ge1$ with moments bounded uniformly in $\varepsilon,D,\nu$ such that $|\{t\in D:|z-u|\le a\}|\le Q_D\,\nu^\beta a$ for the same $a$ and $u$.

*Proof.* (a) is Lemma 1 of [count-growth.tex](../note/count-growth.tex). It is formalized. (b) for $\beta<\frac16$ is formalized (`MeshLaws.rare_envelope`). We use this for a number $\beta_0<\frac16$ to get the larger exponent. Only the bound of the variance changes.

*Reversed path.* All statements are used for the reversed path as well. This is allowed, since the law is the same up to the convention at the jumps.

*Trivial case.* The time in $D$ is at most $\nu$. This is at most $\nu^\beta a$ if $a\ge\nu^{1-\beta}$. So we may assume $\varepsilon\le\nu^{1-\beta}$.

*Reduction.* By `near_time_le` and `wide_tube_le` in `GridH1/RareTime.lean` it is enough to bound, for all $u$ at once, the compensated sums $M(1_D)$ and $M(1_D\,1\{z_--v_J>-\varepsilon/4\})$, and the same for the reversed path, by $R\nu^\beta$. Here $v_J$ is the step function for $u$ at the scale $a_J\asymp\varepsilon$ and $R$ stands for variables with bounded moments. $M(1_D)$ has variance $\nu$.

*Chain.* Compare the tests at the scales $a_j=2^{-j}$ and $a_{j-1}$. By (a) the difference lives on at most $R(1+j)^2a_j^{-2/3}$ cells, and the number of their lists has logarithm at most $R(1+j)^3a_j^{-2/3}$. The variance is at most the time in $D$ within distance $Ca_j$ of $u$, so by (b) for $\beta_0$ it is at most
$$V_j\le\min\{\nu,\ R\,\nu^{\beta_0}a_j\}.$$
Bernstein's inequality for all lists at once, with a floor $\nu a_j$ for the variance as in `RareEvent`, bounds the difference of the sums by
$$R(1+j)^C\Big(\min\{\nu,\nu^{\beta_0}a_j\}^{1/2}a_j^{-1/3}+\nu^{1/2}a_j^{1/6}+\varepsilon a_j^{-2/3}\Big).$$
The first term is largest at $a_j=\nu^{1-\beta_0}$, where it is $\nu^{1/6+\beta_0/3}$, and it falls geometrically on both sides. The sum of the last terms is at most $R\,\varepsilon^{1/3}\log^C(2/\varepsilon)$. With $\varepsilon\le\nu^{1-\beta}$ this is at most $R\nu^{(1-\beta)/3}$ up to logarithms, and $(1-\beta)/3>\frac{7}{27}>\frac29$. The test at the coarsest scale has variance at most $\nu$ and boundedly many cells. So the total is at most $R\nu^\beta$, if $\beta_0$ is so close to $\frac16$ that $\frac16+\frac{\beta_0}3>\beta$. $\square$

*Remark.* The step $\beta\mapsto\frac16+\frac\beta3$ can be repeated. Its fixed point is $\frac14$, and the last term allows the same range. So (b) holds for every $\beta<\frac14$. One step is enough here. The lower bound uses (b) for $\beta=\frac17$ only, so it uses only what is formalized.

*Remark for Lean.* `rare_bernstein` and `boundary_rare` assume $\varepsilon^2\le\mu$. For an exponent above $\frac16$ the hypothesis has to be $\varepsilon\le\mu^{1-\beta}$, and the trivial case $\varepsilon>\mu^{1-\beta}$ has to be split off first. This is done in `wide_rare` (`Tolerance/RareAll.lean`) with $\beta=\frac{11}{50}$, from $\beta_0=\frac{33}{200}$ and $\varepsilon\le\mu^{39/50}$. The theorem itself still has the hypothesis $\varepsilon^2\le\mu$ only.

## 4. Lower bound

**Choice of $S$.** Since $f$ is not uniform there is a dyadic $\Delta$ of length at most $\frac12$ such that $f$ is positive on the closure of $S=F^{-1}(\Delta)$ and $f'$ does not vanish almost everywhere on $S$. Indeed $f$ is positive on an open set that contains almost all points with $f'\ne0$. Let $\kappa=\min_{\bar S}f$, $D=\kappa^{-1}A_1$ and
$$c_S=\tfrac14C_1\int_S(f|f'|)^{1/3}>0,$$
where $C_1$ is the constant `countC` of the sharp count theorem. Choose $\alpha>0$ such that $\int_{S\cap\{|f'|<\alpha\}}(f|f'|)^{1/3}\le\frac14\int_S(f|f'|)^{1/3}$. The numbers $\kappa,D,c_S,\alpha$ depend on $f$ only.

Let $\varrho>0$ be small. Take a finite union $K_\varrho$ of disjoint closed intervals in $S$ with $|K_\varrho\triangle(S\cap\{|f'|\ge\alpha\})|\le\varrho$, and with $\int_{K_\varrho}(f|f'|)^{1/3}\ge\frac12\int_S(f|f'|)^{1/3}$.

**The width.** From now on $w=w_n=T2^{-N}\to0$ and $\lambda=T^2w\ge\lambda_0$, where $\lambda_0$ is a constant with $\lambda_0\ge16$. We write $X=X_w$. Note that $\sqrt wT=\sqrt\lambda$ and $\lambda X=\sqrt wT^3$. Let $o$ be the left end of $\Delta$, and
$$Z^0=Z-Z(o),\qquad U^0=U_B-Z(o),\qquad\text{so}\quad g_B=Z^0-U^0 .$$
On $\Delta$ the function $Z^0$ depends on the observations in $\Delta$ only.

**Lemma 2 (observations in the tube).** Let $\tau_nn^{2/3}\to0$. For fixed $\varrho$, with high probability, every $B$ with $L(B)\le L_*+\tau_n$ has at least $\frac{c_S}2\lambda X$ observations $X_k\in K_\varrho$ with $|g_B(X_k)|\le\sqrt w\,T$.

*Proof.* `ups_piece` holds for each interval of $K_\varrho$. For given $\vartheta,\delta>0$ there is $e>0$ such that with probability at least $1-\delta$, for large $n$, every $B$ with $nL(B)\le nL_*+eT$ has a number of observations in the interval with $g_B\in(-1,0]$ that differs from $C_1T^2\int(f|f'|)^{1/3}$ by at most $\vartheta T^2$. Here $n\tau_n/T\to0$. So with high probability at least $\frac32c_ST^2$ observations in $K_\varrho$ have $g_B\in(-1,0]$, for all $B$ in question.

Let $\delta>0$. Let $[l_i,r_i]$, $i\le I$, be the intervals of $K_\varrho$. Apply `unit_shift` and `grid_sum` to each of them, with $t_0=F(l_i)$, $t_1=F(r_i)$ and $\delta/I$ in place of $\delta$. This is the proof of `level_sum` in `Budget/SmallTube.lean`. It needs $f\ge\kappa$ on $[l_i,r_i]$ only, and `grid_sum` bounds the observations in $[l_i,r_i]$ itself, so nothing has to be said about the cells at the ends. Let $b_1$ be the least of the $I$ bounds for the shift and let $R$ be the sum of the $I$ remainders. Then $ER\le\delta T^2$, and for all these $B$ and all $|b|\le b_1$ at once the number of observations in $K_\varrho$ with $g_B\in(-1,0]$ is at most the number with $g_B\in(bT-1,bT]$ plus $R$. By Markov's inequality every level $|b|\le b_1$ has at least $c_ST^2$ observations, outside an event of probability $2\delta/c_S+o(1)$.

Since $w\to0$ we have $\sqrt w\le b_1$ for large $n$. Sum over the integers $bT$ with $-\sqrt wT+1\le bT\le\sqrt wT$. There are at least $\sqrt wT$ of them, as $\sqrt wT\ge4$. So there are at least $c_S\sqrt wT^3$ observations. Finally $\delta$ is arbitrary, and the constant does not depend on it. $\square$

**Lemma 3 (net).** Let $0<\theta\le\frac12$. For $n\ge n(\theta)$ there is a fixed family $\mathcal F$ of functions on $\Delta$ with
$$\log|\mathcal F|\le C\theta\log^2(1/\theta)\,X+C\log n$$
such that for every sample and every $B$ with $nL(B)\le A_1T$ and $|B|\le\theta X$ there is $V\in\mathcal F$ with $|U^0-V|\le\frac32\sqrt wT$ on $\Delta$. Here $C$ depends on $D$ and $A_1$ only.

*Proof.* The statement is deterministic. Start with the dyadic windows in $\Delta$ of one natural length $b_0\in[\sqrt w/\theta,2\sqrt w/\theta)$. This is possible for $n\ge n(\theta)$ since $w\to0$. Bisect a window of length $b$ if it contains a knot of $B$ in its interior and its energy is above $w/b$. Go on with the halves.

*Number of windows.* There are at most $T/b_0\le\theta X$ first windows. The bisected windows of length $b$ are disjoint. So their number is at most $\min\{\theta X+1,\,DTb/w\}$, by (2.1). For $b=b_02^{-j}$ the second number is at most $2D\theta^{-1}2^{-j}X$. A window with $b<w/(DT)$ is never bisected, because its energy is at most $DT$. So there are at most $C\log n$ values of $j$, and the sum over $j$ is at most $C\theta\log(1/\theta)X+C\log n$. The number $m$ of final windows is at most the sum of the two bounds, so $m\le C\theta\log(1/\theta)X$ for $n\ge n(\theta)$, since $\log n=o(X)$. The bisections are described by at most $2m$ bits.

*Final windows without a knot in the interior.* There $H_B$ is constant, so $U^0+nF$ is affine in $x$. Let $V+nF$ be affine with the end values of $U^0$ rounded to multiples of $\sqrt wT$ in place of $U^0$. The error is at most $\frac12\sqrt wT$.

*Final windows with a knot in the interior.* The energy is at most $w/b$. By the Cauchy-Schwarz inequality $U^0$ varies by at most $\sqrt wT$ in the window. Let $V$ be constant, equal to the rounded value at the left end. The error is at most $\frac32\sqrt wT$.

*Number of functions.* $V$ is determined by the final windows, by one bit for each of them, and by the rounded values at their ends. These form a sequence of $m+1$ integers. The total variation of $U$ is at most $n\int|H_B-f|\le n(A_1T/n)^{1/2}=\sqrt{A_1}T^2$, and in units of $\sqrt wT$ this is $\sqrt{A_1}X$. Rounding adds at most $m$. The first integer has at most $Cn$ values, since $|U^0|\le2n$. So there are at most $Cn\,2^{m}\binom{2m+\lceil\sqrt{A_1}X\rceil}m\le Cn\exp\{Cm\log(CX/m)\}$ sequences. $\square$

**Fine mesh.** Divide $\Delta$ into dyadic *fine cells* of one length at most $n^{-3}$ in $y$. With high probability none of them contains two observations. Let $l_j$ be the left end of the fine cell $j$. A *window* is a union of $M$ successive fine cells with natural length $w$. The number $M$ is a power of two and at least $8$. For $V\in\mathcal F$ let $D_j=D_j(V)$ be the event
$$|Z^0(l_j)-V(x)|\le3\sqrt wT\quad\text{for some point }x\text{ of the fine cell }j .$$
It depends on the observations in $\Delta$ before $l_j$ only, since $V$ is fixed.

**Good windows.** Let $\varepsilon_1=(\kappa/32K_1)^2$. A window $J$, with length $\ell$ in $x$, is *good* if there is a number $a_J$ with $|a_J|\ge\alpha$ and
$$\int_J(f'-a_J)^2\,dx\le\varepsilon_1a_J^2\,\ell .$$
The index $j$ is *good* if the window that starts at $l_j$ lies in $\Delta$ and is good. The index is *bad* if it is not good and the fine cell $j$ meets $K_\varrho$. By Lebesgue's theorem, for almost every $x\in S$ with $|f'(x)|\ge\alpha$ all windows that contain $x$ are good for large $n$, with $a_J=f'(x)$. The window that starts at $l_j$ contains the fine cell $j$. So for $n\ge n(\varrho)$ the bad fine cells have a share of at most $C\varrho$. They are a fixed set for each $n$. The good windows need not have the same slope. The point is that $\varrho$ can be sent to zero while $c_S$, $\alpha$ and $\varepsilon_1$ stay fixed.

**The pattern.** For a window $J$ with left end $l_J$ let $y_1<\dots<y_6$ be the points of $J$ that lie $\frac18,\dots,\frac68$ of its length in $y$ from the left end. Let $E_J$ be the event
$$Z(y_i)-Z(l_J)\ \ge\tfrac{15}2\sqrt\lambda\ (i=1,3,5),\qquad\le-\tfrac{15}2\sqrt\lambda\ (i=2,4,6).$$
For the Poisson process the increments of $Z$ over the eighths are independent with variance $\lambda/8$. By the central limit theorem $P(E_J)\ge p_0$ for $\lambda\ge\lambda_0$, with absolute constants $p_0>0$ and $\lambda_0$.

**Lemma 4 (stopping windows).** Consider the Poisson process and fix $V\in\mathcal F$. Let $\tau_1$ be the first good $j$ with $D_j$, and $\tau_{i+1}$ the first good $j\ge\tau_i+M$ with $D_j$. Let $\nu$ be the number of these indices. Let $N_i$ be the number of observations in the window that starts at $l_{\tau_i}$, and let $E_i$ be the event $E_J$ for this window. For all $\zeta,m>0$
$$P\Big(\sum_iN_i\ge\zeta,\ \nu\le\frac\zeta{4\lambda}\Big)\le e^{-\zeta/2},\qquad P\Big(\nu\ge m,\ \#\{i:E_i\}\le\frac{p_0}2\nu\Big)\le e^{-p_0m/7}.$$

*Proof.* For every window $J$ let $\xi_J\ge0$ be a function of the increments of $Z$ in $J$ with $E\xi_J\le1$. Write $\xi_j$ for the window that starts at $l_j$. Put $\Pi_j=1$ if this window is not in $\Delta$. Otherwise put
$$\Pi_j=\xi_j\Pi_{j+M}\ \text{ if }j\text{ is good and }D_j\text{ holds},\qquad\Pi_j=\Pi_{j+1}\ \text{ if not.}$$
Then $E(\Pi_j\mid\text{the observations before }l_j)\le1$, by induction from the right. In the first case the condition is known at $l_j$. First take the mean given the observations before $l_{j+M}$. This leaves $\xi_j$ times a number that is at most one, and $\xi_j$ is independent of the observations before $l_j$. For the first index $j_0$ of $\Delta$ the product $\Pi_{j_0}$ is the product of the $\xi$ over the stopping windows.

Take $\xi=e^{N-(e-1)\lambda}$. In the first event the product is at least $e^{\zeta-(e-1)\zeta/4}\ge e^{\zeta/2}$. Take $\xi=e^{p_0/2}2^{-1_E}$. Its mean is at most $e^{p_0/2}(1-\frac{p_0}2)\le1$. In the second event the product is at least $\exp\{\frac{p_0}2(1-\log2)\nu\}\ge e^{p_0m/7}$. Use Markov's inequality. $\square$

**Lemma 5 (rare time).** Let $D'\subseteq\Delta$ be a fixed set of share at most $\mu\le1$. For all $u$ on $T\Delta$ with energy at most $DT$ at once, the natural time in $D'$ with $|z-z(o)-u|\le5\sqrt w$ is at most a variable with mean at most $C\mu^{1/7}\sqrt wT$.

*Proof.* Start with the dyadic windows of natural length in $(\frac12,1]$. Bisect a window as long as its energy is above one and its length above $w$. The final windows are the leaves. For each length $b$ at most $CT$ leaves have this length, since their parents have energy above one and are disjoint.

Consider a leaf of length $b$ and energy at most one, and let $\nu$ be the share of $D'$ in it. Rescale it to length one and space by $b^{-1/2}$. This keeps the energy. The jumps become $\varepsilon=1/(T\sqrt b)$ and the radius $a=5\sqrt{w/b}\ge\varepsilon$. The time in question is at most
$$b\,Q\,\nu^{1/7}\,5\sqrt{w/b},\qquad Q\ge1,$$
where $Q$ belongs to the fixed window and has bounded moments. There are three cases. If $a>1$ the time is at most $\nu b\le\nu^{1/7}ba$. If $\nu<\varepsilon^2$ it is at most $\nu b$ as well, and $\nu^{6/7}\le\varepsilon^{12/7}\le\varepsilon\le a$. In all other cases use Lemma 1(b) with the exponent $\frac17<\frac16$, that is, `rare_envelope`.

Sum over the at most $CT$ leaves of length $b$. By Hölder's inequality with the exponents $\frac43$ and $4$, and by Jensen's inequality for the shares over all windows of length $b$, which have the mean at most $\mu$, the sum of $Q\nu^{1/7}$ is in mean at most $(CT)^{3/4}(C\frac Tb\mu^{4/7})^{1/4}$. So these leaves contribute at most $CT\mu^{1/7}\sqrt w\,b^{1/4}$, and this can be summed over $b$. The leaves of length $w$ with energy above one contribute at most $\min\{CTw,\mu T\}\le C\mu^{1/7}w^{6/7}T\le C\mu^{1/7}\sqrt wT$. $\square$

**Lemma 6 (gain).** Let $J$ be a good window without a knot of $B$ in its interior, such that $E_J$ holds, $|g_B(l_J)|\le\frac{11}2\sqrt\lambda$, and $U_B$ varies by at most $\sqrt\lambda$ in $J$. If $w\le w_0(f)$, then three new knots in $J$ lower $nL$ by at least $c_5w^3$, where $c_5>0$ depends on $\alpha,K_1$ only. The gains of disjoint windows of this kind add up.

*Proof.* Write $g=g_B$. Then $g\ge\sqrt wT$ at $y_1,y_3,y_5$ and $g\le-\sqrt wT$ at $y_2,y_4,y_6$. The gap passes downward three times. So there is a zero $p\in(y_1,y_2)$ and a zero $q\in(y_5,y_6)$. Let $\ell_1=w/(8K_1T)$. This is a lower bound for the length in $x$ of an eighth of $J$. Let $a=a_J$ and let $\sigma$ be its sign. Put $\nu=n\ell_1^2\alpha/16$. This is of order $Tw^2$, so it is smaller than $\sqrt wT$ for small $w$. The second downward passage gives $x\in(y_3,y_4)$ with $g(x)=-\sigma\nu$ exactly. New knots at the zeros $p$ and $q$ do not change the histogram. The knot $x$ changes the height on $(p,x)$ by $-\sigma\nu/(n(x-p))$ and on $(x,q)$ by $\sigma\nu/(n(q-x))$. So it lowers $nL$ by exactly
$$2\sigma\nu(\bar f_{(x,q)}-\bar f_{(p,x)})-\frac{\nu^2}n\Big(\frac1{x-p}+\frac1{q-x}\Big).$$
The difference of the means is $\int\psi f'$ with $0\le\psi\le1$ and $\int\psi=\frac{q-p}2$. It differs from $a\frac{q-p}2$ by at most $\int_J|f'-a|\le\sqrt{\varepsilon_1}|a|\ell$. Here $\ell\le w/(\kappa T)$ and $q-p\ge\ell_1$, so this error is at most $|a|\frac{q-p}4$ by the choice of $\varepsilon_1$. Hence the gain is at least
$$\nu\Big(\frac{|a|(q-p)}2-\frac{2\nu}{n\ell_1}\Big)\ge\nu\Big(\frac{\alpha\ell_1}2-\frac{\alpha\ell_1}8\Big)\ge\frac{n\alpha^2\ell_1^3}{64}=c_5w^3 .$$
Now take several disjoint windows. Add all zeros $p,q$ first. This does not change the histogram. Then each knot $x$ changes the histogram between its own $p$ and $q$ only. So the gains add up, also if several windows lie in one bin. $\square$

**Proof of (L).** Replace $\tau_n$ by $\max\{\tau_n,M_1n^{-7/3}\}$, where $M_1=M_1(f)$ is a large constant. This makes $K_{\tau_n}$ smaller, and for the bounds in (L) it changes only the constant, which may depend on $M$. So let $\tau_n\ge M_1n^{-7/3}$, and it is enough to prove $K_{\tau_n}\ge c(n/\tau_n)^{1/5}$. The constants are chosen in the order
$$c_S,\alpha,\kappa,p_0,\lambda_0\ \to\ c_5\ \to\ C_6\ \to\ \theta\ \to\ M_1 .$$
Then a probability $\eta>0$ is given, and $\varrho$ depends on $\eta$. No other constant depends on $\varrho$ or $\eta$. Put
$$c_4=\frac{c_S}{16},\qquad C_6=\frac8{p_0c_4c_5}.$$
Let $s=\tau_nn^{2/3}$ and let $w=T2^{-N}$ be the smallest number of this form with $w^{5/2}\ge C_6s$. Then $w\le2(C_6s)^{2/5}\to0$, and $\lambda=T^2w\ge(C_6M_1)^{2/5}\ge\lambda_0$ if $M_1$ is large. We show that with high probability **no $B$ with $L(B)\le L_*+\tau_n$ has at most $\theta X$ bins**. This proves (L), since $X\ge c\,Ts^{-1/5}=c(n/\tau_n)^{1/5}$.

Let $B$ be a partition with $L(B)\le L_*+\tau_n$ and $|B|\le\theta X$. Let $V\in\mathcal F$ belong to $B$ as in Lemma 3. The events in steps 2 to 4 depend, for each fixed $V$, on the observations in $\Delta$ only. So their probabilities may be bounded for the Poisson process.

*Step 1. Observations have $D_j$.* By Lemma 2 at least $\frac{c_S}2\lambda X$ observations in $K_\varrho$ have $|g_B|\le\sqrt wT$. Let $X_k$ be one of them, in the fine cell $j$. It is the only observation in this cell. So $|Z^0(l_j)-Z^0(X_k)|\le1$, and
$$|Z^0(l_j)-V(X_k)|\le(1+\tfrac32)\sqrt\lambda+1\le3\sqrt\lambda .$$
Hence $D_j$ holds.

*Step 2. Bad indices.* Let $Y_j$ be the number of observations in the fine cell $j$ and $q$ its Poisson mean. For fixed $V$ and $\zeta>0$, outside probability $e^{-\zeta}$,
$$\sum_{j\text{ bad}}1_{D_j}Y_j\le2q\,\#\{j\text{ bad}:D_j\}+\zeta .$$
This holds since $Ee^{Y_j}\le e^{2q}$ and $D_j$ is known before $Y_j$. Take $\zeta=\frac{c_S}{16}\lambda X$ and sum over $V\in\mathcal F$. If $D_j$ holds for the $V$ of $B$, then $|Z^0(l_j)-U^0(x)|\le\frac92\sqrt\lambda$ for some $x$ in the fine cell $j$. In this cell $Z^0$ varies by at most $2$, and $U^0$ varies by at most $\frac12$ for large $n$. So $|g_B|\le5\sqrt\lambda$ on the whole cell, if $\lambda_0\ge25$. Hence $q\,\#\{j\text{ bad}:D_j\}$ is at most $T^2$ times the natural time of Lemma 5 for the union of the bad fine cells. Its mean is at most $C\varrho^{1/7}\lambda X$. So if $\varrho\le\varrho(\eta)$, then at most $\frac{c_S}4\lambda X$ observations of step 1 are in a bad fine cell, outside an event of probability $\eta+o(1)$.

*Step 3. Many stopping windows.* So at least $\frac{c_S}4\lambda X$ observations are in fine cells $j$ with a good index and $D_j$. The stopping windows for $V$ cover all these cells. Take $\zeta=\frac{c_S}4\lambda X$ in Lemma 4 and sum over $\mathcal F$. Since $\lambda\ge1$, for small $\theta$ the sum of the probabilities tends to zero. So with high probability $\nu\ge c_4X$, for the $V$ of every such $B$.

*Step 4. Many patterns.* Take $m=c_4X$ in Lemma 4 and sum over $\mathcal F$. If $\theta$ is small then with high probability at least $\frac{p_0c_4}2X$ stopping windows have $E_i$.

*Step 5. End.* The stopping windows are disjoint. At most $\theta X+1\le\frac{p_0c_4}8X$ of them contain a knot of $B$ in the interior, if $\theta$ is small. In at most $DT=D\sqrt wX=o(X)$ of them the energy is above one. In the others $U_B$ varies by at most $\sqrt\lambda$. For the index $j=\tau_i$ of a window, $D_j$ gives $|g_B(l_j)|\le(3+\frac32)\sqrt\lambda+\frac12\le\frac{11}2\sqrt\lambda$. So Lemma 6 applies to at least $\frac{p_0c_4}4X$ windows. The new loss is at least $L_*$. Therefore
$$\frac{p_0c_4c_5}4\,w^3\,X\le n\tau_n=sT,\qquad\text{so}\qquad w^{5/2}\le\frac{4s}{p_0c_4c_5}=\frac{C_6s}2 .$$
This contradicts $w^{5/2}\ge C_6s$. Finally $\eta\to0$. $\square$

**Remark.** The proof does not use that $B$ is best among partitions with the same number of bins, and it needs no lower bound on $\inf f$, since it works on $S$ only. For $\tau_n\le Mn^{-7/3}$ it improves `count_many`, which has a tolerance that tends to zero faster.

**Remark (source).** Lemmas 3, 4 and 5 and their use are due to the referee, section 7 of [the report](../reviews/tolerance-general-referee.md). An earlier version of this note counted the cells near the gap with a tree lemma. That proof is also correct, but it is longer and needs Lemma 7 and Lemma 8 below.

## 5. Upper bound

Cells are dyadic intervals in $y$ as in section 2. In this section $\Delta$ is one of the two halves of $[0,1]$, and $f\ge\kappa>0$ on $[0,1]$.

**Lemma 7 (trees).** For a finite set $\mathcal A$ of cells of level $i$ let $\operatorname{nodes}(\mathcal A)$ be the number of cells of all levels up to $i$ inside $\Delta$ that contain a member of $\mathcal A$. For each cell $J$ of level $i$ let $\varphi_J\ge0$ be a function of the increments of $Z$ in $J$ with $Ee^{\varphi_J}\le2$ for the Poisson process. Then, with probability at least $1-Cn^{-3/2}$, for all $\mathcal A$ at once,
$$\sum_{J\in\mathcal A}\varphi_J\le4\operatorname{nodes}(\mathcal A)+2\log n .$$
*Proof.* There are at most $4^k$ sets with $k$ nodes, since they are subtrees of a binary tree with the root $\Delta$. For one of them $P(\sum\varphi_J>4k+2\log n)\le2^ke^{-4k}n^{-2}$ by Markov's inequality. Sum over $k$ and use a factor $C\sqrt n$ or less for the sample. $\square$

There are at most $C\log n$ levels, so this holds for all levels at once.

**Lemma 8 (visited cells).** Let $\mathcal U$ be the set of continuous functions $u$ on $T\Delta$ with energy at most $\kappa^{-1}A_1T$, and let $o$ be the left end of $\Delta$. A cell $J$ of level $i$ is *visited* by $u\in\mathcal U$ if it contains a point with $|z-z(o)-u|\le2\sqrt{w_i}$. For a partition $B$ with $nL(B)\le A_1T$ take $u=(U_B-Z(o))/T$. By (2.1) it is in $\mathcal U$, and $J$ is visited if and only if it contains a point with $|g_B|\le2\sqrt{w_i}\,T$. For example, all cells that contain knots of $B$ are visited. The class $\mathcal U$ is fixed, so the largest number of visited cells is a function of the observations in $\Delta$. This is needed for the comparison with the Poisson process.

*(a)* There is $C$ such that, with high probability, for every $u\in\mathcal U$ and every level $i$ with $\lambda_i\ge1$, at most $C\,X_{w_i}$ cells of level $i$ are visited.

*(b)* Let $\mathcal S$ be a fixed set of cells of level $i$, at most $\mu2^i$ in number, with $0<\mu\le1$ and $w_i\le1$. The number of visited cells in $\mathcal S$ is at most $V$ for every $u\in\mathcal U$, where
$$EV\le C\big(\mu^{1/5}X_{w_i}+\log n\big).$$
For fixed $\mu$, if the levels and sets vary with $n$, also $P(V>C\mu^{1/5}X_{w_i})\to0$, with the same $C$ for all $\mu$.

*Proof.* If $w_i\ge1$ then (a) is trivial, since there are at most $T/w_i\le X_{w_i}$ cells. Let $w=w_i\le1$.

*Leaves.* Start with the dyadic windows of natural length in $(\frac12,1]$. Bisect a window as long as its energy is above one and its length above $w$. The final windows are the leaves. For each length $b$ at most $CT$ leaves have this length, since the parents have energy above one and are disjoint. At most $CT$ leaves have length $w$ and energy above one. All other leaves have energy at most one.

*Quiet cells.* Let $\rho\ge1$. A cell $J$ is quiet if $z$ varies by at most $\rho\sqrt w$ in $J$. Let a quiet cell $J$ be visited and lie in a leaf of length $b$ with energy at most one. There $u$ varies by at most $\sqrt w$ in $J$. So $|z-u|\le(\rho+3)\sqrt w$ in all of $J$. Rescale the leaf to length one and space by $b^{-1/2}$. This keeps the energy. Jumps become $\varepsilon=1/(T\sqrt b)\le\sqrt{w/b}$, a cell has length $w/b$, and the radius is $a=(\rho+3)\sqrt{w/b}$. By Lemma 1(a) the leaf has at most
$$(\rho+3)\,Q\,\sqrt{b/w}\tag{5.1}$$
visited quiet cells. (If $a>1$ this holds since there are only $b/w$ cells.) The variables $Q$ belong to fixed windows, they are independent for disjoint windows and have bounded moments. By Hölder's inequality, for the at most $CT$ leaves of length $b$,
$$\sum Q\le(CT)^{3/4}\Big(\sum_{\text{all windows of length }b}Q^4\Big)^{1/4}.$$
The last sum has at most $2T/b$ terms. By Chebyshev's inequality it is at most $CT/b$ outside an event of probability $Cb/T$. This can be summed over the dyadic $b\le1$. So the leaves of length $b$ contribute at most $C(\rho+3)Tw^{-1/2}b^{1/4}$, and all leaves together at most $C(\rho+3)X_w+CT\le C(\rho+4)X_w$.

*Other cells.* The variance of $z$ over a cell is $w$ and the jumps are at most $\sqrt w$. So a cell is not quiet with probability at most $Ce^{-c\rho}$. For $\rho\ge\rho_0$ Lemma 7 applies to $\varphi_J=\frac c2\rho\,1\{J\text{ not quiet}\}$. Let $V_i$ be the largest number of visited cells of level $i$ over $u\in\mathcal U$. A cell that contains a visited cell of level $i$ is visited, because $w_j\ge w_i$ for $j\le i$. So the number of cells that are visited and not quiet is at most $\frac{C}{\rho}\big(\sum_{j\le i}V_j+\log n\big)$. Hence, for all $u$ at once,
$$V_i\le C(\rho+4)X_{w_i}+\frac C\rho\sum_{j\le i}V_j+C\log n .$$
Since $X_{w_j}=2^{-(i-j)/2}X_{w_i}$, a fixed large $\rho$ and induction over $i$ give (a).

*(b)* Let $W$ be the set of visited cells in $\mathcal S$. Repeat the count with Lemma 1(b) for $\beta=0.21$ and for the union of the cells of $\mathcal S$ in the leaf. If $\nu$ is their share in the window, then (5.1) gets the factor $\nu^\beta$. Since $4\beta<1$, Jensen's inequality gives $E\sum Q_D^4\nu^{4\beta}\le C\frac Tb\mu^{4\beta}$. The at most $CT$ leaves of length $w$ and energy above one contribute at most
$$\min\{CT,\mu T/w\}\le CT\mu^{1/5}w^{-1/5}\le C\mu^{1/5}X_w .$$
So there are in mean at most $C\rho\mu^\beta X_w+C\mu^{1/5}X_w$ quiet cells in $W$. For the other cells use (a) for the upper levels. For every $r\ge1$
$$\operatorname{nodes}(W)\le r|W|+\sum_{j\le i-r}V_j\le r|W|+C2^{-r/2}X_w .\tag{5.2}$$
Take $r=\lceil2\log_2(1/\mu)\rceil+1$ and $\rho=C'r$ with a large $C'$. By Lemma 7 at most $\frac12|W|+C\mu X_w+C\log n$ cells of $W$ are not quiet. Solve for $|W|$. The factor $\rho\le C\log(2/\mu)$ is absorbed by the difference between $0.21$ and $\frac15$. The exceptional events have probability $O(n^{-3/2}\log n)$ and there $|W|\le n$. In the mean, (a) is used with its bound in mean, which follows from the same proof.

If $\mu$ is fixed, Chebyshev's inequality gives $\sum Q_D^4\nu^{4\beta}\le C\frac Tb\mu^{4\beta}$ outside an event of probability $Cb\mu^{-8\beta}/T$. This tends to zero, also after the sum over $b$. $\square$

**Remark.** The exponent in (b) matters only in the upper bound. There it has to exceed $\frac16$. The Lean theorem `visited_in` has the exponent $\frac18$, from $\beta<\frac16$ in Lemma 1(b). This is not enough if only $f'\in L^2$ is known. The theorem `wide_visit` in `Tolerance/WideVisit.lean` has the exponent $\frac{17}{100}$, and this is enough.

Let $f\ge\kappa>0$ on $[0,1]$ and $\Gamma=\int(f')^2$. Let $s=\tau_nn^{2/3}\le1$, and let $w=T2^{-i_0}$ be the largest number of this form with $w^{5/2}\le c_7s$. The constant $c_7\le1$ is chosen at the end. If $M_0$ is large then $w\ge T^{-2}$. Write $X=X_w$.

**Cells of different size.** For a cell $J$ let $w_J$ be its natural width and $G_J=\int_J(f')^2$. Start with the cells of level $i_0$. Call $J$ *fine* if
$$T\,w_J^2\,G_J\le w^3 .$$
Bisect a cell as long as it is not fine and its level is below $N$, the largest level with $n2^{-N}\ge1$. Let $\mathcal S_m$ be the set of the fine final cells of level $i_0+m$, and let $\mathcal R$ be the set of the final cells of level $N=i_0+m_1$ that are not fine. All these sets are fixed.

A cell of level $i_0+m$ with $m\ge1$ in $\mathcal S_m$ or $\mathcal R$ has a parent that is not fine. The parents $J'$ are disjoint and have $G_{J'}\ge w^3/(4T\,w^24^{-m})$. So there are at most $8\Gamma4^{-m}T/w$ such cells. All $2^{i_0+m}=2^mT/w$ cells of this level have the share one. Hence the share is
$$\mu_m\le\min\{1,8\Gamma2^{-3m}\}.\tag{5.3}$$

**The new partition.** Take $B$ with $nL(B)\le nL_*+\frac12sT$. Adjacent bins without observations can be merged without a change of the histogram, so assume there are none. In each final cell in $\bigcup\mathcal S_m$ that contains knots, keep the first and the last one, and delete the others. In the cells of $\mathcal R$ keep all knots. Keep $0$ and $1$.

*Loss.* Let $p<q$ be the two knots in $J$. One bin on $(p,q)$ in place of the old ones raises $L$ by at most $\int_p^q(f-\bar f)^2$. Indeed the old heights $H_i$ have the mean $\bar H$, and $(q-p)(\bar H-\bar f)^2\le\int_p^q(H-f)^2$ by Jensen's inequality. Further $\int_p^q(f-\bar f)^2\le(q-p)^2G_J$ and $q-p\le w_J/(\kappa T)$. So $nL$ grows by at most $Tw_J^2G_J/\kappa^2\le w^3/\kappa^2$ for each cell.

*Number of cells.* Let $V_m$ be the number of cells of $\mathcal S_m$ with knots. They are visited. By Lemma 8(b), on each half of $[0,1]$, and by (5.3)
$$EV_m\le C\Big(2^{m/2}X\,(\Gamma2^{-3m})^{1/5}+\log n\Big)\le C_\Gamma\big(2^{-m/10}X+\log n\big).\tag{5.4}$$
For $m=0$ use Lemma 8(a). There are at most $C\log n$ values of $m$ and $\log^2n=o(X)$. So the sum over all $m>m_0$ is in mean at most $C_\Gamma2^{-m_0/10}X+o(X)$. For each fixed $m\le m_0$ the bound (5.4) holds with high probability with a constant that does not depend on $m$, by the last part of Lemma 8(b). Let first $n\to\infty$ and then $m_0\to\infty$. With high probability
$$V=\sum_mV_m\le C_\Gamma X .$$

*Knots in $\mathcal R$.* Let $W$ be the set of cells of $\mathcal R$ with knots. As in (5.4), $|W|\le C_\Gamma(2^{-m_1/10}X+\log n)$ in mean. No two adjacent bins are empty, so a cell with $k$ knots has at least $\frac{k-2}2$ observations. The number $N_J$ of observations in a cell of level $N$ has Poisson mean below $2$, so $Ee^{N_J/4}\le2$. By Lemma 7 and (5.2) with $r=2m_1+1$
$$\sum_{J\in W}N_J\le16\operatorname{nodes}(W)+8\log n\le C\big(m_1|W|+2^{-m_1}X_{w_N}+\log n\big).$$
Here $X_{w_N}=2^{m_1/2}X$ and $m_1\le C\log n$. So the right side is in mean at most $C_\Gamma(m_12^{-m_1/10}+2^{-m_1/2})X+C\log^2n$. For $n$ with $m_1\le m_0$ use Lemma 8(b) with high probability as before. For $n$ with $m_1>m_0$ use Markov's inequality, where the mean is small if $m_0$ is large. Let again first $n\to\infty$ and then $m_0\to\infty$. So $\mathcal R$ contains at most $C_\Gamma X$ knots with high probability.

**End.** With high probability the new partition has at most $C_\Gamma X$ bins, and $nL$ is at most
$$nL_*+\tfrac12sT+\kappa^{-2}C_\Gamma X\,w^3=nL_*+\tfrac12sT+\kappa^{-2}C_\Gamma Tw^{5/2}.$$
For $c_7=\min\{1,\kappa^2/(2C_\Gamma)\}$ this is at most $nL_*+sT=nL_*+n\tau_n$. Since $w^{5/2}\ge2^{-5/2}c_7s$, we get $K_{\tau_n}\le C_\Gamma X\le C\,Ts^{-1/5}=C(n/\tau_n)^{1/5}$. $\square$

**Remark (a middle step).** Let $f'\in L^p$ with $2\le p<\infty$. A cell of level $i_0+m-1$ that is not fine has mean of $(f')^2$ at least $c8^m$, with $c$ depending on $\kappa$ only. By Jensen's inequality the mean of $|f'|^p$ in it is at least $(c8^m)^{p/2}$. These cells are disjoint, so their share is at most $C2^{-3pm/2}$, and
$$\mu_m\le C\,2^{-3pm/2}.$$
With an exponent $\beta$ in Lemma 8(b) the exponent of $2^m$ in (5.4) becomes $\frac12-\frac{3p\beta}2$. It is negative if $\beta>\frac1{3p}$. So

* `visited_in` with $\beta=\frac18$ is enough for $p>\frac83$,
* `rare_envelope` with $\beta<\frac16$ is enough for $p>2$,
* only $p=2$ needs Lemma 1(b) with an exponent above $\frac16$.

If $f'$ is bounded then all cells of level $i_0$ are fine up to a constant, and Lemma 8(a) alone is enough.

**Remark (mean and probability).** A bound for the mean of the number of visited cells gives $V\le C_\eta X$ with probability at least $1-\eta$. Then the constant in (U) depends on $\eta$. So one gets that $K_{\tau_n}(\tau_n/n)^{1/5}$ is bounded in probability. For (U) as stated one needs Lemma 8 with high probability, by Chebyshev's inequality for $\sum Q^4$, as in the proof above. The Lean proof uses the mean, so its constant depends on $\eta$.

## 6. The table

For every $f\in H^1$ that is not uniform, with the upper bound in the second row for $\inf f>0$:

| $\tau$ | $K_\tau$ | source |
|---|---|---|
| at most of order $n^{-7/3}$ | order $n^{2/3}$ | (L), and the upper bound for the count of near minimizers |
| $M_0n^{-7/3}\le\tau\ll n^{-2/3}$ | order $(n/\tau)^{1/5}$ | this note |
| $\delta n^{-2/3}$ | $\sim T\,G^{-1}(O+\delta)$ | `needed_whp` |
| $n^{-2/3}\ll\tau\ll1$ | $\sim(I^3/12\tau)^{1/2}$ | task A in next-plan.md |

## 7. Lean

**(L) is proved in Lean**, for every density in $H^1$ that is not uniform. The final theorem is `needed_small` in `oracle/lean/Tolerance/Small.lean`:

> For every $M$ there is $c>0$ such that for all $\tau$ with $\tau_n>0$ for all $n$ and $n^{2/3}\tau_n\to0$, with probability tending to one, $K_{\tau_n}\ge c\min\{(n/\tau_n)^{1/5},n^{2/3}\}$, and $K_{\tau_n}\ge c\,n^{2/3}$ if $\tau_n\le Mn^{-7/3}$.

The constant $c$ depends on $f$ and $M$ only. Neither the sequence nor the allowed probability of failure enters. $K_\tau$ is `leastBins f X τ`. The proof uses the standard axioms only.

| Step | Files in `oracle/lean/Tolerance` | Main theorems |
|---|---|---|
| Lemma 2 | `Regions`, `Steep`, `Tube`, `Levels` | `steep_ups`, `tube_small`, `near_many` |
| Lemma 3 | `NetSum`, `NetTree`, `NetCount`, `Net`, `NetFit` | `net_exists`, `net_fit` |
| Fine mesh and good windows | `Regions`, `Levels` | `bad_set`, `good_near`, `spread_event` |
| The pattern and Lemma 4 | `Stop`, `PoissonShift`, `Pattern`, `Union` | `stopProd_mean`, `pattern_exists`, `union_bound` |
| Lemma 6 | `Local`, `Gain`, `Moves` | `gap_path`, `near_count`, `gain_windows`, `pattern_gain` |
| Proof of (L) | `Windows`, `Step`, `Small` | `window_step`, `few_bins_small`, `needed_small` |

The Lean proof differs from section 4 in five points.

* Lemma 5 (rare time) and step 2 are not needed. `tube_small` bounds the up-crossings by the observations at a shifted level outside a small set, for all shifts and with one remainder.
* The net is a countable family with weights of sum at most one. `dens_envelope` is applied to the weighted sum of the products of Lemma 4. So one variable with mean $O(\log n)$ serves all curves.
* Instead of one interval $S$ there are finitely many intervals where $f>0$, and one of them has its share of the up-crossings.
* The good windows come from finitely many pieces on which $f'$ is close to a constant in $L^1$, and from the maximal function, not from Lebesgue's theorem.
* The window length need not be dyadic.

**Library results from before (L).** The last column says where the note uses them. The Lean proof of (L) does not use all of them.

| Name | What it says | Use |
|---|---|---|
| `ups_piece` | one interval with $l<r$ and $f>0$ on $[l,r]$, all $B$ with excess $eT$ | Lemma 2 |
| `unit_shift` | energy one, all $\lvert b\rvert\le\beta$ at once | Lemma 2 |
| `grid_sum` | every density in $H^1$, any $[t_0,t_1]$, remainder with mean $C(1+L)wT^2$ | Lemma 2 |
| `level_cell` | every density, $f(X_i)>0$ | Lemma 2 |
| `level_sum` in `Budget/SmallTube.lean` | the linear density only, on $[0,1]$ | the proof carries over, the theorem does not |
| `rare_envelope`, `rare_window` | any set, $\beta<\frac16$, $\varepsilon^2\le\mu\le1$ | Lemma 5 |
| `near_time_le`, `wide_tube_le` | reduction to compensated sums | Lemma 1(b) |
| `good_cells_in`, `rare_leaves_at` | every density. The second is for events of probability at least $1-2e^{-21s}$ | Lemma 7 for indicators only |
| `nodes_split_le` | (5.2), for cells that contain knots | (U) |
| `curve_cells_all` | Lemma 8(a) for zeros of the gap, one constant for all depths, `PosDens`, a bound in mean only | (U) |
| `visited_in` | Lemma 8(b) for zeros, exponent $\frac18$, `PosDens`, a bound in mean only | (U) |
| `thin_out` | any increasing cell ends, $2V+1$ bins | (U) |
| `needed_whp`, `needL_slow`, `exists_budgetQ_top` | the scale $\delta n^{-2/3}$ | the condition in (U) |

`PosDens` means $f\ge\text{const}>0$ on $[0,1]$. This is no loss for (U). It would be one for (L), but the proof of (L) does not use these two theorems.

**(U) is proved in Lean** with a constant that depends on the allowed probability of failure, for every density in $H^1$ with $f>0$ on $[0,1]$. The final theorem has both bounds. It is `needed_small_order` in `oracle/lean/Tolerance/Order.lean`, for $f$ not uniform:

> There is $c>0$ such that for every $\delta>0$ there is $K$ such that for all $\tau$ with $\tau_n>0$ for all $n$ and $n^{2/3}\tau_n\to0$, for all large $n$, with probability at least $1-\delta$,
> $$c\min\{(n/\tau_n)^{1/5},n^{2/3}\}\le K_{\tau_n}\le K\min\{(n/\tau_n)^{1/5},n^{2/3}\}.$$

The constant $c$ depends on $f$ only, and $K$ on $f$ and $\delta$. There is no lower limit for $\tau_n$. The upper bound alone (`needed_upper_at`) also holds for uniform $f$, for all $\tau$ with $0<\tau\le n^{-2/3}$, and from one $n$ on for all these $\tau$. The event depends on $\tau$.

| Step | Files in `oracle/lean/Tolerance` | Main theorems |
|---|---|---|
| Lemma 1(b), exponent $\frac{11}{50}$ | `RareStep`, `RareTwice`, `RareEvent`, `RareAll` | `second_bernstein`, `wide_rare` |
| Lemma 8(b), exponent $\frac{17}{100}$ | `WideWindow`, `WideGood`, `WideVisit` | `wide_good`, `wide_visit` |
| Observations in the last cells | `TreeTally` | `tree_tally` |
| The new partition | `CalmThin`, `CalmCells`, `CalmCount` | `calm_thin`, `rough_knots`, `thin_count` |
| The means and the end | `CalmScales`, `CalmMean`, `Order` | `few_mean`, `needed_upper`, `needed_small_order` |

The Lean proof of (U) differs from section 5 in four points.

* The cells are dyadic in $x$, not in $y$. A cell of length $w$ is calm if $w\le h$ and $w^2\int(f')^2\le h^3$ over the cell. The share of the cells of depth $m$ that are not calm is at most $\min\{1,Ch^{-3}8^{-m}\}$.
* Bins are merged as long as two adjacent bins lie in one calm cell. So each calm cell has at most two knots, and a new bin costs at most $h^3$ more. The knots are then counted by the visited cells that are not calm.
* All depths are treated in the mean at once, and Markov's inequality is used one time at the end. There is no limit $m_0\to\infty$.
* The length is $h=(\tau/(2s\sqrt T))^{2/5}$, where $s$ depends on $\delta$. The number of bins is at most $s\sqrt T\min\{h^{-1/2},n^{1/2}\}$. The second number gives the part $n^{2/3}$, so `budget_tight` is not needed.

**Open in Lean.** One constant in (U) for all probabilities of failure. This needs Lemma 8 with high probability.
