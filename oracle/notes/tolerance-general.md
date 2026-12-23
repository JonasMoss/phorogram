# The number of bins within a tolerance, for general densities

$f$ is a density on $[0,1]$ with $f\in H^1$, not uniform. $L(B)=\int(H_B-f)^2$ is the loss of the histogram with partition $B$, and $L_*$ is the infimum over all partitions. $K_\tau$ is the least number of bins of a partition with $L\le L_*+\tau$. $T=n^{1/3}$. "With high probability" means with probability tending to one.

**Status.** Paper proof, not reviewed, not formalized, not simulated. The case of linear $f$ is Theorem 1 of [tolerance.md](tolerance.md), by another method for the lower bound. The scale $\tau=\delta n^{-2/3}$ is formalized (`Tolerance/Needed.lean`).

## 1. Result

**Theorem.** Let $\tau_n>0$ with $\tau_nn^{2/3}\to0$.

* *(L) Lower bound, every $f$ that is not uniform.* For every $M>0$ there is $c=c(f,M)>0$ such that, with high probability,
$$K_{\tau_n}\ \ge\ c\,\min\{(n/\tau_n)^{1/5},\,n^{2/3}\}\ \text{ and, if }\tau_n\le Mn^{-7/3},\quad K_{\tau_n}\ge c\,n^{2/3}.$$
* *(U) Upper bound, $\inf f>0$.* There are $C$ and $M_0$, depending on $f$ only, such that, if $\tau_n\ge M_0n^{-7/3}$, with high probability
$$K_{\tau_n}\ \le\ C\,(n/\tau_n)^{1/5}.$$

So the conjecture in [next-plan.md](next-plan.md) is true as stated, and the range is slightly larger: a large multiple of $n^{-7/3}$ is enough, $\tau_n\gg n^{-7/3}$ is not needed. The derivative $f'$ need not be bounded.

**The condition in (U).** It cannot be dropped. Suppose $Q=\int|f'|^{2/3}f^{-1/6}=\infty$. Such densities exist (`exists_budgetQ_top`). Then there is a sequence with $\tau_nn^{2/3}\to0$ and $K_{\tau_n}(\tau_n/n)^{1/5}\to\infty$ in probability. Indeed, for $\tau=\delta n^{-2/3}$ the limit of $K_\tau(\tau/n)^{1/5}$ is $\delta^{1/5}G^{-1}(O+\delta)$ by `needed_whp`, and this tends to infinity as $\delta\to0$ by `needL_slow`. Let $\delta=\delta_n$ tend to zero slowly. So $Q<\infty$ is necessary for (U). I do not know whether it is sufficient. If $\inf f>0$ then $Q<\infty$.

**Notation.** $s=\tau n^{2/3}=n\tau/T$ is the tolerance per unit of natural length. Always $w$ is a number of the form $T2^{-N}$ and
$$X_w=Tw^{-1/2}.$$
With $w\asymp s^{2/5}$ we get $X_w\asymp Ts^{-1/5}=(n/\tau)^{1/5}$. The condition $w\ge MT^{-2}$ is $\tau\ge M'n^{-7/3}$, and $w\to0$ is $\tau n^{2/3}\to0$.

**The four questions of the plan.**

* *`curve_cells_all` is uniform in the depth.* It has one constant for all depths $i\le d+J$, and its condition on the depth is only $n2^{-i}\ge1$. So the depth may grow with $n$.
* *`ups_lower`, `unit_shift` and `grid_sum` are not needed with an error of order $wT^2$.* The error $\delta T^2$ with a fixed small $\delta$ is enough, because it is an error for each level. The levels in use are $|b|\le\sqrt w\to0$, so for every fixed $\delta$ they are in the allowed range when $n$ is large (Lemma 5).
* *Uneven cells.* With $\lambda=T^2w$ expected observations per cell, a fixed large $\lambda$ has to be allowed. Then a fixed share $e^{-c\lambda}$ of all cells has too many observations, but only a share $\sqrt w$ of the cells is visited. So one has to exclude that the visited cells are the uneven ones. The tree lemma does this (Lemma 2).
* *The new observations in one cell are not used.* That proof gives a bound for the mean of a priced loss. For $s\le T^{-1/2}$ I see no way from there to a statement in probability. The proof below replaces it by a union bound over all partitions with few bins. It works because few bins are described by few bits.

## 2. Setting

Events need not be measurable. "With high probability" means that the event contains a measurable event of probability tending to one, as in `WHP`.

$F(x)=\int_0^xf$ and $y=F(x)$ is the time. *Cells* are dyadic intervals in the variable $y$. A cell of level $i$ has length $2^{-i}$ in $y$, natural width $w_i=T2^{-i}$, and $\lambda_i=n2^{-i}=T^2w_i$ expected observations. Only levels with $\lambda_i\ge1$ are used. For $x\in[0,1]$ let
$$Z(x)=\#\{k:X_k<x\}-nF(x),\qquad U_B(x)=n\int_0^x(H_B-f),\qquad g_B=Z-U_B .$$
So $g_B$ is the empirical count before $x$ minus the fitted count. It is zero at the knots. Its only jumps are $+1$ at the observations and between them it is continuous and nonincreasing. So **it takes every value that it passes downward**.

$\Delta$ is a fixed dyadic interval of length at most $\frac12$ in $y$, and $S=F^{-1}(\Delta)$. We assume $f\ge\kappa>0$ on $S$, and $f\le K_1$ on $[0,1]$. Only cells inside $\Delta$ are considered from now on. For (U), $\Delta$ is each of the two halves of $[0,1]$. For (L), $\Delta$ is chosen in section 4.

**Poisson process.** Under a Poisson process of rate $n$ in the variable $y$, an event that depends on the points in $\Delta$ has a probability that is at least a constant times its probability for the sample, since $\Delta$ has length at most $\frac12$. So events of small probability may be computed for the Poisson process. The increments of $Z$ in different cells are then independent.

**Energy.** Let $A_1$ be a constant such that $nL_*\le(A_1-1)T$ with high probability. It exists by equal bins. All partitions of interest have $nL(B)\le A_1T$. With $u=U_B/T$ and the natural time $t=Ty$,
$$\int_{T\Delta}(du/dt)^2dt=n\int_S\frac{(H_B-f)^2}f\,dx\le\kappa^{-1}A_1T.\tag{2.1}$$
Let $z=Z/T$. In natural time $z$ is a compensated Poisson process with rate $T^2$ and jumps $1/T$. "Energy" of $B$ on an interval is the integral of $(du/dt)^2$. Constants $C$ depend on $\kappa,K_1,A_1$ only.

## 3. Four lemmas

**Lemma 1 (time in a tube).** Let $z$ be a compensated Poisson process on $[0,1]$ with rate $\varepsilon^{-2}$ and jumps $\varepsilon\le1$.

*(a)* There is a random $Q\ge1$ with all moments bounded uniformly in $\varepsilon$ such that $|\{t:|z-u|\le a\}|\le Qa$ for all $\varepsilon\le a\le1$ and all $u$ with $\int(u')^2\le1$.

*(b)* Let $0\le\beta<\frac29$. For each measurable $D\subseteq[0,1]$ of measure at most $\nu>0$ there is $Q_D\ge1$ with moments bounded uniformly in $\varepsilon,D,\nu$ such that $|\{t\in D:|z-u|\le a\}|\le Q_D\,\nu^\beta a$ for the same $a$ and $u$.

*Proof.* (a) is Lemma 1 of [count-growth.tex](../note/count-growth.tex). It is formalized. (b) for $\beta<\frac16$ is formalized (`MeshLaws.rare_envelope`). We use this for a number $\beta_0<\frac16$ to get the larger exponent. Only the bound of the variance changes.

*Trivial case.* The time in $D$ is at most $\nu$. This is at most $\nu^\beta a$ if $a\ge\nu^{1-\beta}$. So we may assume $\varepsilon\le\nu^{1-\beta}$.

*Reduction.* By `near_time_le` and `wide_tube_le` in `GridH1/RareTime.lean` it is enough to bound, for all $u$ at once, the compensated sums $M(1_D)$ and $M(1_D\,1\{z_--v_J>-\varepsilon/4\})$, and the same for the reversed path, by $R\nu^\beta$. Here $v_J$ is the step function for $u$ at the scale $a_J\asymp\varepsilon$ and $R$ stands for variables with bounded moments. $M(1_D)$ has variance $\nu$.

*Chain.* Compare the tests at the scales $a_j=2^{-j}$ and $a_{j-1}$. By (a) the difference lives on at most $R(1+j)^2a_j^{-2/3}$ cells, and the number of their lists has logarithm at most $R(1+j)^3a_j^{-2/3}$. The variance is at most the time in $D$ within distance $Ca_j$ of $u$, so by (b) for $\beta_0$ it is at most
$$V_j\le\min\{\nu,\ R\,\nu^{\beta_0}a_j\}.$$
Bernstein's inequality for all lists at once, with a floor $\nu a_j$ for the variance as in `RareEvent`, bounds the difference of the sums by
$$R(1+j)^C\Big(\min\{\nu,\nu^{\beta_0}a_j\}^{1/2}a_j^{-1/3}+\nu^{1/2}a_j^{1/6}+\varepsilon a_j^{-2/3}\Big).$$
The first term is largest at $a_j=\nu^{1-\beta_0}$, where it is $\nu^{1/6+\beta_0/3}$, and it falls geometrically on both sides. The sum of the last terms is at most $R\,\varepsilon^{1/3}\log^C(2/\varepsilon)$. With $\varepsilon\le\nu^{1-\beta}$ this is at most $R\nu^{(1-\beta)/3}$ up to logarithms, and $(1-\beta)/3>\frac{7}{27}>\frac29$. The test at the coarsest scale has variance at most $\nu$ and boundedly many cells. So the total is at most $R\nu^\beta$, if $\beta_0$ is so close to $\frac16$ that $\frac16+\frac{\beta_0}3>\beta$. $\square$

**Lemma 2 (trees).** For a finite set $\mathcal A$ of cells of level $i$ let $\operatorname{nodes}(\mathcal A)$ be the number of cells of all levels up to $i$ inside $\Delta$ that contain a member of $\mathcal A$. For each cell $J$ of level $i$ let $\varphi_J\ge0$ be a function of the increments of $Z$ in $J$ with $Ee^{\varphi_J}\le2$ for the Poisson process. Then, with probability at least $1-Cn^{-3/2}$, for all $\mathcal A$ at once,
$$\sum_{J\in\mathcal A}\varphi_J\le4\operatorname{nodes}(\mathcal A)+2\log n .$$
*Proof.* There are at most $4^k$ sets with $k$ nodes, since they are subtrees of a binary tree with the root $\Delta$. For one of them $P(\sum\varphi_J>4k+2\log n)\le2^ke^{-4k}n^{-2}$ by Markov's inequality. Sum over $k$ and use a factor $C\sqrt n$ or less for the sample. $\square$

There are at most $C\log n$ levels, so this holds for all levels at once.

**Lemma 3 (visited cells).** Call a cell $J$ of level $i$ *visited* by $B$ if it contains a point with $|g_B|\le2\sqrt{w_i}\,T$. For example, all cells that contain knots are visited.

*(a)* There is $C$ such that, with high probability, for every $B$ with $nL(B)\le A_1T$ and every level $i$ with $\lambda_i\ge1$, at most $C\,X_{w_i}$ cells of level $i$ are visited.

*(b)* Let $\mathcal S$ be a fixed set of cells of level $i$, at most $\mu2^i$ in number, with $0<\mu\le1$ and $w_i\le1$. The number of visited cells in $\mathcal S$ is at most $V$ for every $B$ with $nL(B)\le A_1T$, where
$$EV\le C\big(\mu^{1/5}X_{w_i}+\log n\big).$$
For fixed $\mu$, if the levels and sets vary with $n$, also $P(V>C\mu^{1/5}X_{w_i})\to0$, with the same $C$ for all $\mu$.

*Proof.* If $w_i\ge1$ then (a) is trivial, since there are at most $T/w_i\le X_{w_i}$ cells. Let $w=w_i\le1$.

*Leaves.* Start with the dyadic windows of natural length in $(\frac12,1]$. Bisect a window as long as its energy is above one and its length above $w$. The final windows are the leaves. For each length $b$ at most $CT$ leaves have this length, by (2.1), since the parents have energy above one and are disjoint. At most $CT$ leaves have length $w$ and energy above one. All other leaves have energy at most one.

*Quiet cells.* Let $\rho\ge1$. A cell $J$ is quiet if $z$ varies by at most $\rho\sqrt w$ in $J$. Let a quiet cell $J$ be visited and lie in a leaf of length $b$ with energy at most one. There $u$ varies by at most $\sqrt w$ in $J$. So $|z-u|\le(\rho+3)\sqrt w$ in all of $J$. Rescale the leaf to length one and space by $b^{-1/2}$. This keeps the energy. Jumps become $\varepsilon=1/(T\sqrt b)\le\sqrt{w/b}$, a cell has length $w/b$, and the radius is $a=(\rho+3)\sqrt{w/b}$. By Lemma 1(a) the leaf has at most
$$(\rho+3)\,Q\,\sqrt{b/w}\tag{3.1}$$
visited quiet cells. (If $a>1$ this holds since there are only $b/w$ cells.) The variables $Q$ belong to fixed windows, they are independent for disjoint windows and have bounded moments. By Hölder's inequality, for the at most $CT$ leaves of length $b$,
$$\sum Q\le(CT)^{3/4}\Big(\sum_{\text{all windows of length }b}Q^4\Big)^{1/4}.$$
The last sum has at most $2T/b$ terms. By Chebyshev's inequality it is at most $CT/b$ outside an event of probability $Cb/T$. This can be summed over the dyadic $b\le1$. So the leaves of length $b$ contribute at most $C(\rho+3)Tw^{-1/2}b^{1/4}$, and all leaves together at most $C(\rho+3)X_w+CT\le C(\rho+4)X_w$.

*Other cells.* The variance of $z$ over a cell is $w$ and the jumps are at most $\sqrt w$. So a cell is not quiet with probability at most $Ce^{-c\rho}$. For $\rho\ge\rho_0$ Lemma 2 applies to $\varphi_J=\frac c2\rho\,1\{J\text{ not quiet}\}$. Let $V_i$ be the largest number of visited cells of level $i$. A cell that contains a visited cell of level $i$ is visited, because $w_j\ge w_i$ for $j\le i$. So the number of cells that are visited and not quiet is at most $\frac{C}{\rho}\big(\sum_{j\le i}V_j+\log n\big)$. Hence
$$V_i\le C(\rho+4)X_{w_i}+\frac C\rho\sum_{j\le i}V_j+C\log n .$$
Since $X_{w_j}=2^{-(i-j)/2}X_{w_i}$, a fixed large $\rho$ and induction over $i$ give (a).

*(b)* Let $W$ be the set of visited cells in $\mathcal S$. Repeat the count with Lemma 1(b) for $\beta=0.21$ and for the union of the cells of $\mathcal S$ in the leaf. If $\nu$ is their share in the window, then (3.1) gets the factor $\nu^\beta$. Since $4\beta<1$, Jensen's inequality gives $E\sum Q_D^4\nu^{4\beta}\le C\frac Tb\mu^{4\beta}$. The at most $CT$ leaves of length $w$ and energy above one contribute at most
$$\min\{CT,\mu T/w\}\le CT\mu^{1/5}w^{-1/5}\le C\mu^{1/5}X_w .$$
So there are in mean at most $C\rho\mu^\beta X_w+C\mu^{1/5}X_w$ quiet cells in $W$. For the other cells use (a) for the upper levels. For every $r\ge1$
$$\operatorname{nodes}(W)\le r|W|+\sum_{j\le i-r}V_j\le r|W|+C2^{-r/2}X_w .\tag{3.2}$$
Take $r=\lceil2\log_2(1/\mu)\rceil+1$ and $\rho=C'r$ with a large $C'$. By Lemma 2 at most $\frac12|W|+C\mu X_w+C\log n$ cells of $W$ are not quiet. Solve for $|W|$. The factor $\rho\le C\log(2/\mu)$ is absorbed by the difference between $0.21$ and $\frac15$. The exceptional events have probability $O(n^{-3/2}\log n)$ and there $|W|\le n$. In the mean, (a) is used with its bound in mean, which follows from the same proof.

If $\mu$ is fixed, Chebyshev's inequality gives $\sum Q_D^4\nu^{4\beta}\le C\frac Tb\mu^{4\beta}$ outside an event of probability $Cb\mu^{-8\beta}/T$. This tends to zero, also after the sum over $b$. $\square$

**Remark.** The exponent in (b) matters only in the upper bound. There it has to exceed $\frac16$. The Lean theorem `visited_in` has the exponent $\frac18$, from $\beta<\frac16$ in Lemma 1(b). This is not enough if only $f'\in L^2$ is known. For the lower bound any positive exponent is enough.

**Lemma 4 (few knots have few nodes).** On the event of Lemma 3(a): let $\mathcal A$ be a set of visited cells of level $N$, with $w=w_N$ and $|\mathcal A|\le\theta X_w$, $0<\theta\le\frac12$. Then $\operatorname{nodes}(\mathcal A)\le C\theta\log(1/\theta)X_w$.

*Proof.* (3.2) with $r=\lceil2\log_2(1/\theta)\rceil$. $\square$

## 4. Lower bound

**Choice of $S$.** Since $f$ is not uniform there is a dyadic $\Delta$ of length at most $\frac12$ such that $f$ is positive on the closure of $S=F^{-1}(\Delta)$ and $f'$ does not vanish almost everywhere on $S$. Indeed $f$ is positive on an open set that contains almost all points with $f'\ne0$. Let $\kappa=\min_{\bar S}f$ and
$$c_S=\tfrac14C_1\int_S(f|f'|)^{1/3}>0,$$
where $C_1$ is the constant `countC` of the sharp count theorem. Choose $\alpha>0$ such that $\int_{S\cap\{|f'|<\alpha\}}(f|f'|)^{1/3}\le\frac14\int_S(f|f'|)^{1/3}$. The numbers $\kappa,c_S,\alpha$ depend on $f$ only.

**Good cells.** Let $\varrho>0$ be small. Take a finite union $K_\varrho$ of closed intervals in $S$ with $|K_\varrho\triangle(S\cap\{|f'|\ge\alpha\})|\le\varrho$, and with $\int_{K_\varrho}(f|f'|)^{1/3}\ge\frac12\int_S(f|f'|)^{1/3}$. Let $\varepsilon_1=(\kappa/32K_1)^2$. A cell $J$, with length $\ell$ in $x$, is *good* if there is a number $a_J$ with $|a_J|\ge\alpha$ and
$$\int_J(f'-a_J)^2\,dx\le\varepsilon_1a_J^2\,\ell .$$
By Lebesgue's theorem, for almost every $x\in K_\varrho$ with $|f'(x)|\ge\alpha$ the cell of level $N$ that contains $x$ is good for all large $N$, with $a_J=f'(x)$. So for all $N\ge N_0(\varrho)$ the cells of level $N$ that meet $K_\varrho$ and are not good have a share of at most $C\varrho$. These are the *bad* cells. They are a fixed set for each $N$.

The good cells need not have the same slope. The point is that $\varrho$ can be sent to zero while $c_S$, $\alpha$ and $\varepsilon_1$ stay fixed.

**Lemma 5 (observations in the tube).** Let $w=w_n\to0$ with $T^2w\ge16$ and let $\tau_nn^{2/3}\to0$. For fixed $\varrho$, with high probability, every $B$ with $L(B)\le L_*+\tau_n$ has at least $\frac{c_S}2\sqrt w\,T^3$ observations $X_k\in K_\varrho$ with $|g_B(X_k)|\le\sqrt w\,T$.

*Proof.* `ups_piece` holds for each interval of $K_\varrho$. For given $\vartheta,\delta>0$ there is $e>0$ such that with probability at least $1-\delta$, for large $n$, every $B$ with $nL(B)\le nL_*+eT$ has a number of observations in the interval with $g_B\in(-1,0]$ that differs from $C_1T^2\int(f|f'|)^{1/3}$ by at most $\vartheta T^2$. Here $n\tau_n/T\to0$. So with high probability at least $\frac32c_ST^2$ observations in $K_\varrho$ have $g_B\in(-1,0]$, for all $B$ in question.

Let $\delta>0$. By `unit_shift` and `grid_sum` there are $b_1>0$ and $R\ge0$ with $ER\le\delta T^2$ such that, for all these $B$ and all $|b|\le b_1$ at once, the numbers of observations in $K_\varrho$ with $g_B\in(-1,0]$ and with $g_B\in(bT-1,bT]$ satisfy: the first is at most the second plus $R$. This is the proof of `level_sum` in `Budget/SmallTube.lean`. It uses the sum over cells in time and holds on every set that is a union of cells, for every density that is bounded below there. The cells at the ends of the intervals of $K_\varrho$ are finitely many and contain $o(T^2)$ observations if they are fine enough. By Markov's inequality every level $|b|\le b_1$ has at least $c_ST^2$ observations, outside an event of probability $2\delta/c_S+o(1)$.

Since $w\to0$ we have $\sqrt w\le b_1$ for large $n$. Sum over the integers $bT$ with $-\sqrt wT+1\le bT\le\sqrt wT$. There are at least $\sqrt wT$ of them, as $\sqrt wT\ge4$. So there are at least $c_S\sqrt wT^3$ observations. Finally $\delta$ is arbitrary, and the constant does not depend on it. $\square$

**Proof of (L).** By monotonicity of $K_\tau$ in $\tau$ it is enough to prove $K_{\tau_n}\ge c(n/\tau_n)^{1/5}$ if $\tau_n\ge M_1n^{-7/3}$ for one large $M_1=M_1(f)$. The constants are chosen in the order
$$c_S,\alpha,\kappa\ \to\ c_4\ \to\ R\ \to\ p_0\ \to\ c_5\ \to\ C_6\ \to\ \theta\ \to\ \lambda_0 .$$
Then a probability $\eta>0$ is given, and $\varrho$ may depend on $\eta$. Let $s=\tau_nn^{2/3}$ and let $w=T2^{-N}$ be the smallest number of this form with $w^{5/2}\ge C_6s$. Then $w\le2(C_6s)^{2/5}\to0$, and $\lambda=T^2w\ge\lambda_0$ if $M_1$ is large. Write $X=X_w$. From now on *cell* means a cell of level $N$. We show that with high probability **no $B$ with $L(B)\le L_*+\tau_n$ has at most $\theta X$ bins**. This proves (L), since $X\ge c\,Ts^{-1/5}=c(n/\tau_n)^{1/5}$.

Let $B$ be a partition with $L(B)\le L_*+\tau_n$ and $|B|\le\theta X$, and write $g=g_B$, $U=U_B$.

*Step 1. Many cells meet the tube.* Let $\mathcal T$ be the set of cells that contain an observation $X_k\in K_\varrho$ with $|g(X_k)|\le\sqrt wT$. They are visited, so $\operatorname{nodes}(\mathcal T)\le\sum_{i\le N}CX_{w_i}\le C_2X$ by Lemma 3(a). Let $N_J$ be the number of observations in $J$. It has the Poisson mean $\lambda$. For $\varphi_J=N_J1\{N_J>8\lambda\}$ we have $Ee^{\varphi_J}\le1+e^{-8\lambda}Ee^{2N_J}\le2$. Lemma 2 gives
$$\sum_{J\in\mathcal T}N_J\le8\lambda|\mathcal T|+4C_2X+2\log n .$$
By Lemma 5 the left side is at least $\frac{c_S}2\sqrt wT^3=\frac{c_S}2\lambda X$. So for $\lambda\ge\lambda_0$
$$|\mathcal T|\ge c_4X,\qquad c_4=c_S/32 .$$

*Step 2. Cells to use.* Delete from $\mathcal T$ the following cells.

* Cells in which $z$ varies by more than $R\sqrt w$. By Lemma 2 there are at most $\frac CR(4C_2X+2\log n)\le\frac{c_4}8X$, if $R$ is large.
* Cells in which $u$ varies by more than $\sqrt w$. They have energy above one, so there are at most $CT=C\sqrt wX=o(X)$.
* Cells that contain a knot of $B$. There are at most $\theta X+1\le\frac{c_4}{8}X$, if $\theta\le c_4/16$.
* Bad cells. By Lemma 3(b) with $\mu=C\varrho$ there are at most $C\varrho^{1/5}X\le\frac{c_4}8X$ with high probability, if $\varrho$ is small.
* The first and the last cell of $\Delta$.

At least $\frac{c_4}2X$ cells $J$ are left. They contain no knot, are good, $u$ varies by at most $\sqrt w$ in $J$, and at the left end $l_J$
$$|g(l_J)|\le(R+2)\sqrt w\,T .\tag{4.1}$$

*Step 3. The pattern.* Let $y_1<\dots<y_6$ be the points of $J$ that lie $\frac18,\dots,\frac68$ of its length in $y$ from the left end. Let $E_J$ be the event
$$Z(y_i)-Z(l_J)\ \ge(R+6)\sqrt wT\ (i=1,3,5),\qquad\le-(R+6)\sqrt wT\ (i=2,4,6).$$
The increments of $Z$ over the eighths are independent with variance $\lambda/8$, and $\sqrt wT=\sqrt\lambda$. By the central limit theorem $P(E_J)\ge p_0(R)>0$ for $\lambda\ge\lambda_0$.

*Step 4. The gain.* Call $J$ *ready* if it contains no knot of $B$, it is good, $u$ varies by at most $\sqrt w$ in $J$, and $|g(l_J)|\le(R+4)\sqrt wT$. The cells of step 2 are ready. Let $J$ be ready and let $E_J$ hold. Then $g\ge\sqrt wT$ at $y_1,y_3,y_5$ and $g\le-\sqrt wT$ at $y_2,y_4,y_6$. We claim that three new knots in $J$ lower $nL$ by at least $c_5w^3$, where $c_5>0$ depends on $\alpha,K_1$ only.

The gap passes downward three times. So there is a zero $p\in(y_1,y_2)$ and a zero $q\in(y_5,y_6)$. Let $\ell_1=w/(8K_1T)$. This is a lower bound for the length in $x$ of an eighth of $J$. Let $a=a_J$ and let $\sigma$ be its sign. Put $\nu=n\ell_1^2\alpha/16$. This is of order $Tw^2$, so it is smaller than $\sqrt wT$ for large $n$. The second downward passage gives $x\in(y_3,y_4)$ with $g(x)=-\sigma\nu$ exactly. New knots at the zeros $p$ and $q$ do not change the histogram. The knot $x$ changes the height on $(p,x)$ by $-\sigma\nu/(n(x-p))$ and on $(x,q)$ by $\sigma\nu/(n(q-x))$. So it lowers $nL$ by exactly
$$2\sigma\nu(\bar f_{(x,q)}-\bar f_{(p,x)})-\frac{\nu^2}n\Big(\frac1{x-p}+\frac1{q-x}\Big).$$
The difference of the means is $\int\psi f'$ with $0\le\psi\le1$ and $\int\psi=\frac{q-p}2$. It differs from $a\frac{q-p}2$ by at most $\int_J|f'-a|\le\sqrt{\varepsilon_1}|a|\ell$. Here $\ell\le w/(\kappa T)$ and $q-p\ge\ell_1$, so this error is at most $|a|\frac{q-p}4$ by the choice of $\varepsilon_1$. Hence the gain is at least
$$\nu\Big(\frac{|a|(q-p)}2-\frac{2\nu}{n\ell_1}\Big)\ge\nu\Big(\frac{\alpha\ell_1}2-\frac{\alpha\ell_1}8\Big)\ge\frac{n\alpha^2\ell_1^3}{64}=c_5w^3 .$$

*Step 5. Gains add up.* Do this in all ready cells in which $E_J$ holds. The knots $p,q$ are free, and between $p$ and $q$ only the split at $x$ changes the histogram. So the gains add up, also if several of the cells lie in one bin. The new loss is at least $L_*$. Therefore
$$c_5w^3\,\#\{J\text{ ready}:E_J\}\le n\tau_n=sT .\tag{4.2}$$

*Step 6. Few bins are described by few bits.* The set of ready cells depends on $B$, and $B$ depends on the sample. We replace $B$ by a member of a small fixed family. Let $\mathcal A$ be the set of cells that contain a knot of $B$, together with the first and the last cell of $\Delta$. Then $|\mathcal A|\le\theta X+3$. For two consecutive cells $J<J'$ of $\mathcal A$ there is no knot between the right end $r$ of $J$ and the left end $l'$ of $J'$. So $n\int_0^xH_B$ is linear in $x$ on $[r,l']$. Let $o$ be the left end of $\Delta$ and $U^0=U-Z(o)$, $Z^0=Z-Z(o)$. Let $v(r)$ and $v(l')$ be the integers next to $U^0(r)/(\sqrt wT)$ and $U^0(l')/(\sqrt wT)$. Let $U_{\mathcal A,v}$ be the function on $[r,l']$ with the values $\sqrt wT\,v$ at $r$ and $l'$ for which $U_{\mathcal A,v}+nF$ is linear in $x$. Then
$$|U^0-U_{\mathcal A,v}|\le\sqrt wT\quad\text{on }[r,l'].$$

*Number of pairs $(\mathcal A,v)$.*

* $\operatorname{nodes}(\mathcal A)\le C\theta\log(1/\theta)X$ by Lemma 4. (The two extra cells add at most $C\log n$ nodes.) So there are at most $\exp\{C\theta\log(1/\theta)X+C\log n\}$ sets $\mathcal A$.
* The total variation of $U$ is at most $n\int|H-f|\le n(A_1T/n)^{1/2}=\sqrt{A_1}\,T^2$. Here $\int|H_B-f|\le(\int(H_B-f)^2)^{1/2}$. In units of $\sqrt wT$ this is $\sqrt{A_1}X$. So the $m\le2|\mathcal A|$ integers $v$ have total variation at most $CX$. The first one is one of at most $Cn$ numbers. The number of such sequences is at most $Cn\,2^m\binom{m+\lceil CX\rceil}m\le Cn\exp\{C\theta\log(C/\theta)X\}$.

So the number of pairs is at most $\exp\{\epsilon(\theta)X+C\log n\}$ with $\epsilon(\theta)\to0$ as $\theta\to0$.

*Step 7. One pair.* Let $\mathcal G$ be the fixed set of all good cells. Fix $(\mathcal A,v)$ and let $J$ run through $\mathcal G\setminus\mathcal A$. Let $D_J$ be the event $|Z^0(l_J)-U_{\mathcal A,v}(l_J)|\le(R+3)\sqrt wT$. It depends on the observations to the left of $J$ only, and $E_J$ depends on the increments in $J$ only. In the Poisson process, go through the cells from left to right. The products of the factors
$$\exp\Big\{1_{D_J}\Big(\frac{p_0}2-(\log2)1_{E_J}\Big)\Big\}$$
form a supermartingale, since $E2^{-1_{E_J}}=1-\frac12P(E_J)\le e^{-p_0/2}$. If at most the share $\frac{p_0}2$ of the cells with $D_J$ has $E_J$, then the product is at least $\exp\{\frac{p_0}2(1-\log2)\sum1_{D_J}\}$. Therefore, for every $m$,
$$P\Big(\sum1_{D_J}\ge m,\ \sum1_{D_J}1_{E_J}\le\tfrac{p_0}2\sum1_{D_J}\Big)\le Ce^{-p_0m/7}.$$

*Step 8. End.* Let $(\mathcal A,v)$ be the pair of $B$. By (4.1) and step 6 the cells of step 2 have $D_J$. So $\sum1_{D_J}\ge\frac{c_4}2X$. Conversely, if $J\in\mathcal G\setminus\mathcal A$ has $D_J$, then $|g(l_J)|\le(R+4)\sqrt wT$ by step 6. So $J$ is ready, unless $u$ varies by more than $\sqrt w$ in $J$, and there are at most $CT=o(X)$ such cells.

Take $m=\frac{c_4}2X$ in step 7 and sum over all pairs. If $\theta$ is so small that $\epsilon(\theta)\le\frac{p_0c_4}{28}$, then the sum is at most $\exp\{-\frac{p_0c_4}{28}X+C\log n\}$. This tends to zero because $X\ge T$. So with high probability every $B$ as above has at least $\frac{p_0c_4}4X-o(X)\ge\frac{p_0c_4}8X$ ready cells with $E_J$. By (4.2)
$$\tfrac{p_0c_4c_5}8\,w^3\,Tw^{-1/2}\le sT,\qquad\text{so}\quad w^{5/2}\le\frac{8s}{p_0c_4c_5}.$$
Choose $C_6=16/(p_0c_4c_5)$. This contradicts $w^{5/2}\ge C_6s$. Finally $\eta\to0$. The constants $\theta$, $C_6$, $\lambda_0$ do not depend on $\varrho$ or $\eta$. $\square$

**Remark.** The proof does not use that $B$ is best among partitions with the same number of bins, and it needs no lower bound on $\inf f$, since it works on $S$ only. For $\tau_n\le Mn^{-7/3}$ it improves `count_many`, which has a tolerance that tends to zero faster.

## 5. Upper bound

Let $f\ge\kappa>0$ on $[0,1]$ and $\Gamma=\int(f')^2$. Let $s=\tau_nn^{2/3}\le1$, and let $w=T2^{-i_0}$ be the largest number of this form with $w^{5/2}\le c_7s$. The constant $c_7\le1$ is chosen at the end. If $M_0$ is large then $w\ge T^{-2}$. Write $X=X_w$.

**Cells of different size.** For a cell $J$ let $w_J$ be its natural width and $G_J=\int_J(f')^2$. Start with the cells of level $i_0$. Call $J$ *fine* if
$$T\,w_J^2\,G_J\le w^3 .$$
Bisect a cell as long as it is not fine and its level is below $N$, the largest level with $n2^{-N}\ge1$. Let $\mathcal S_m$ be the set of the fine final cells of level $i_0+m$, and let $\mathcal R$ be the set of the final cells of level $N=i_0+m_1$ that are not fine. All these sets are fixed.

A cell of level $i_0+m$ with $m\ge1$ in $\mathcal S_m$ or $\mathcal R$ has a parent that is not fine. The parents $J'$ are disjoint and have $G_{J'}\ge w^3/(4T\,w^24^{-m})$. So there are at most $8\Gamma4^{-m}T/w$ such cells. All $2^{i_0+m}=2^mT/w$ cells of this level have the share one. Hence the share is
$$\mu_m\le8\Gamma2^{-3m}.\tag{5.1}$$

**The new partition.** Take $B$ with $nL(B)\le nL_*+\frac12sT$. Adjacent bins without observations can be merged without a change of the histogram, so assume there are none. In each final cell in $\bigcup\mathcal S_m$ that contains knots, keep the first and the last one, and delete the others. In the cells of $\mathcal R$ keep all knots. Keep $0$ and $1$.

*Loss.* Let $p<q$ be the two knots in $J$. One bin on $(p,q)$ in place of the old ones raises $L$ by at most $\int_p^q(f-\bar f)^2$. Indeed the old heights $H_i$ have the mean $\bar H$, and $(q-p)(\bar H-\bar f)^2\le\int_p^q(H-f)^2$ by Jensen's inequality. Further $\int_p^q(f-\bar f)^2\le(q-p)^2G_J$ and $q-p\le w_J/(\kappa T)$. So $nL$ grows by at most $Tw_J^2G_J/\kappa^2\le w^3/\kappa^2$ for each cell.

*Number of cells.* Let $V_m$ be the number of cells of $\mathcal S_m$ with knots. They are visited. By Lemma 3(b), on each half of $[0,1]$, and by (5.1)
$$EV_m\le C\Big(2^{m/2}X\,(\Gamma2^{-3m})^{1/5}+\log n\Big)\le C_\Gamma\big(2^{-m/10}X+\log n\big).\tag{5.2}$$
For $m=0$ use Lemma 3(a). There are at most $C\log n$ values of $m$ and $\log^2n=o(X)$. So the sum over all $m>m_0$ is in mean at most $C_\Gamma2^{-m_0/10}X+o(X)$. For each fixed $m\le m_0$ the bound (5.2) holds with high probability with a constant that does not depend on $m$, by the last part of Lemma 3(b). Let first $n\to\infty$ and then $m_0\to\infty$. With high probability
$$V=\sum_mV_m\le C_\Gamma X .$$

*Knots in $\mathcal R$.* Let $W$ be the set of cells of $\mathcal R$ with knots. As in (5.2), $|W|\le C_\Gamma(2^{-m_1/10}X+\log n)$ in mean. No two adjacent bins are empty, so a cell with $k$ knots has at least $\frac{k-2}2$ observations. The number $N_J$ of observations in a cell of level $N$ has Poisson mean below $2$, so $Ee^{N_J/4}\le2$. By Lemma 2 and (3.2) with $r=2m_1+1$
$$\sum_{J\in W}N_J\le16\operatorname{nodes}(W)+8\log n\le C\big(m_1|W|+2^{-m_1}X_{w_N}+\log n\big).$$
Here $X_{w_N}=2^{m_1/2}X$ and $m_1\le C\log n$. So the right side is in mean at most $C_\Gamma(m_12^{-m_1/10}+2^{-m_1/2})X+C\log^2n$. If $m_1$ stays bounded, use Lemma 3(b) with high probability as before. If $m_1\to\infty$, use Markov's inequality. In both cases $\mathcal R$ contains at most $C_\Gamma X$ knots with high probability.

**End.** With high probability the new partition has at most $C_\Gamma X$ bins, and $nL$ is at most
$$nL_*+\tfrac12sT+\kappa^{-2}C_\Gamma X\,w^3=nL_*+\tfrac12sT+\kappa^{-2}C_\Gamma Tw^{5/2}.$$
For $c_7=\min\{1,\kappa^2/(2C_\Gamma)\}$ this is at most $nL_*+sT=nL_*+n\tau_n$. Since $w^{5/2}\ge2^{-5/2}c_7s$, we get $K_{\tau_n}\le C_\Gamma X\le C\,Ts^{-1/5}=C(n/\tau_n)^{1/5}$. $\square$

**Remark (bounded $f'$).** If $|f'|\le A$ then all cells of level $i_0$ are fine up to a constant, no smaller cells are needed, and `curve_cells_all` alone gives the bound in mean. So for bounded $f'$ the upper bound needs no new lemma. For general $f'\in L^2$ one needs Lemma 3(b) with an exponent above $\frac16$, since the exponent of $2^m$ in (5.2) is $\frac12-3\cdot\frac15<0$.

## 6. The table

For every $f\in H^1$ that is not uniform, with the upper bound in the second row for $\inf f>0$:

| $\tau$ | $K_\tau$ | source |
|---|---|---|
| at most of order $n^{-7/3}$ | order $n^{2/3}$ | (L), and the upper bound for the count of near minimizers |
| $M_0n^{-7/3}\le\tau\ll n^{-2/3}$ | order $(n/\tau)^{1/5}$ | this note |
| $\delta n^{-2/3}$ | $\sim T\,G^{-1}(O+\delta)$ | `needed_whp` |
| $n^{-2/3}\ll\tau\ll1$ | $\sim(I^3/12\tau)^{1/2}$ | task A in next-plan.md |

## 7. Plan for Lean

**In Lean already.** `ups_piece`, `unit_shift`, `grid_sum`, `level_cell`, `rare_leaves_at` (Lemma 2 for rare events), `nodes_split_le` (3.2), `curve_cells_all` (Lemma 3(a) for knots, in mean), `visited_in` (Lemma 3(b) for knots with the exponent $\frac18$), the split gain, `thin_out`.

**New for (L).**

1. Lemma 2 for general $\varphi_J$. The proof of `rare_leaves_at` should give it. About 100 lines.
2. Lemma 3 for the band $|g|\le2\sqrt wT$ in place of knots, on $S$. `good_cells_in` counts cells with a zero. The leaf lemma `quiet_in_tube` has to be changed from a zero to a point of the band. About 300 lines.
3. Good cells and $K_\varrho$. About 150 lines.
4. Lemma 5. `level_sum` for a finite union of intervals. About 150 lines.
5. Steps 6 to 8: the family of curves, its number, and the supermartingale over cells of a Poisson process. About 500 lines. This is the main new part.
6. Steps 1 to 5. About 300 lines, partly as in `Budget/SmallCell.lean`.

**New for (U).** For bounded $f'$ about 150 lines, as in `Budget/SmallThin.lean`, with a constant that depends on the probability. For all $f'\in L^2$ also Lemma 1(b) up to an exponent above $\frac16$, which changes `GridH1/RarePower.lean` and `RareTube.lean` in new files, and the cells of different size. About 700 lines.

**Suggested order.** (L) first, since it holds for every $f$ and is the new part. Then (U) for bounded $f'$. Then (U) in general.
