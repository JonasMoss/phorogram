# Theorem P in Lean: a plan

Goal: `∃ c, PriceLaw c`, with `PriceLaw` from [Slope.lean](../lean/PriceLaw/Slope.lean): $A(s)=s^{-5/6}(P(s)-C)\to c$ as $s\to0+$. Corollaries B and C are already in Lean with this hypothesis. The proof is section 6.1 of [limit-constants.md](limit-constants.md) on a fixed mesh, with sums only. There are no stochastic integrals, no local times, no moments of suprema and no measurable choice of a curve.

**Status.** Proof on paper by one agent. A second agent [refereed it](../reviews/price-law-referee.md): the proof is correct. The repairs E1 to E3 and the points L1 to L10 of the report are included. The deterministic Lemmas A1, A4, A5 and the choice of $n$ in section 5 were also tested by a program on random examples, with no violation. No human has read it. In Lean, without `sorry`: A1 to A3, Lemma G and the limit, from Lemma C, Lemma F and a bound for the constants $a_N(\rho)$ as hypotheses (`priceLaw_of_two` in [Main.lean](../lean/PriceLimit/Main.lean)). The other statements are elaborated in Lean, but not proved. They are the contract in section 8.

**Lengths in Lean (L3).** All lengths are numbers of cells: $\sigma$ has $pj$ cells, $J'$ has $Npj$, $J$ has $RNpj$, and a tree interval has $4^iRNpj$. So divisibility is part of the notation. The number $m$ of cells runs through the multiples of some $D$.

**Bad events (L1).** In Lemmas B, C, E and F the bad event is a measurable set that is defined before the curves are quantified. In B it is the union over the finite set of lists of the events of B1, and the event of B3. In C it is a finite union over the scales. In F it is the union of the events of C and of three events of B. The statement is always: for each path outside the set, for all curves, the bound holds. The set is never defined by "the bound holds for all curves".

**Constants (L10).** Only these must be explicit or uniform: $A_0$ depends on $\Lambda$ only, the $28$ in (4.1), the bound for $a_N(\rho)$, and the exponents. All others may be existential in Lean.

**Order of the choices.** Given $\varepsilon$ and $Q$: $N,R$, then $\eta$, then $p_*$, then $\delta$, then $\rho_0$ and $p_0$, then $s_0$. They depend on nothing else. Then $s\le s_0$ and $s'<s$ are fixed, then the mesh $d$, and $\ell\to\infty$ comes first of all limits. The numerical constants are not optimized. In Lean most of them can be existential.

## 1. Notation and the function $h$

$W=$ `path d g`, with $m$ cells of width $d$, and $\ell=md$. $\sigma=s^{1/3}$. A *curve* is a function $u$ on the mesh points with $\sum(\Delta u)^2/d\le\Lambda\ell$. We take $\Lambda=4$. Adding a constant gives a curve again.

$$h(x)=\mathbb E|x+g|-|x|=\mathbb E(|g|-|x|)_+ .$$
The second form holds since $\frac12(|x+g|+|x-g|)=\max(|x|,|g|)$. It gives:

* $0\le h(x)\le h(0)e^{-x^2/2}\le e^{-x^2/2}$, since $h(x)=2\int_0^\infty t\varphi(x+t)dt$ for $x\ge0$ and $\varphi(x+t)\le e^{-x^2/2}\varphi(t)$. So $h(x)\le2e^{-|x|}$, because $x^2/2\ge|x|-\frac12$. This weak form is enough. Also $h(1)>\frac17$ and $\int h=\mathbb Eg^2=1$.
* In fact $h(x)\le e^{-|x|}$. Let $k(x)=(1+x)\bar\Phi(x)-\varphi(x)$ for $x\ge0$. Then $k'=\bar\Phi-\varphi$ and $k''=(x-1)\varphi$. So $k'$ is first positive and then negative. Since $k(0)>0$ and $k(\infty)=0$, $k\ge0$. This is $h'+h\le0$, so $h(x)\le h(0)e^{-x}$. It is not used.
* $|h(x)-h(x')|\le|x-x'|\,\mathbb P(|g|>\min(|x|,|x'|))\le|x-x'|\,e^{1/2+|x-x'|}e^{-|x|}$.
* For a Gaussian walk $S$ from $0$ whose steps have variance $v$: $\sum_{i<q}\mathbb E\sqrt v\,h((z+S_i)/\sqrt v)=\sqrt{qv}\,h(z/\sqrt{qv})$. The sum of $\mathbb E|z+S_{i+1}|-\mathbb E|z+S_i|$ telescopes. (1.1)

For blocks $J$ of length $\tau$ with left ends $t_J$ let $x_J(u)=(W-u)(t_J)/\sqrt\tau$ and $T_\tau(u)=\sum_J\sqrt\tau\,h(x_J(u))$.

**Counting.** Suppose $T_\tau(u)\le A_0\ell$ for all curves. Then for all curves and $r\ge0$
$$\#\{J:|x_J(u)|\le r\}\le7(r+1)A_0\ell\tau^{-1/2},\qquad\sum_Je^{-|x_J(u)|}\le25A_0\ell\tau^{-1/2}.\tag{1.2}$$
Use the curves $u+y\sqrt\tau$. For the first bound cover $[-r,r]$ by at most $r+1$ intervals of length $2$. For the second round $x_J$ to an integer.

**Two facts on walks.** Let $S$ be a Gaussian walk with $w$ the variance of its last position. *(Maximum)* $\mathbb P(\max|S_j|>y)\le2e^{-y^2/2w}$. Cut at the first passage. After it the walk ends on the outer side with probability at least $\frac12$. *(Glue)* The increments before and after a fixed index are independent: the image of `gaussLaw.prod gaussLaw` under gluing is `gaussLaw`. `gaussLaw_fine` in `GridGeneral/BestSplit` is a model.

## 2. The sandwich on the mesh

For a finite set $Z$ of mesh points with first point $p$ and last point $q$ let $\mathrm{cub}\,Z=\frac1{12}\sum_{\text{gaps}}|g|^3=\sum_xd\,w_Z(x)^2/12$, with $w_Z(x)$ the width of the gap that contains the cell $x$. Let
$$M_s(Z)=\min_{p,q\in K\subset Z}\bigl(\mathrm{cub}\,K+s\cdot\#\text{bins of }K\bigr)-\mathrm{cub}\,Z .$$
If $K\subset Y$ then $w_K\ge w_Y$ in each cell.

**Lemma A1 (separation).** Let $0<\beta\le1$ and $q-p\ge\beta$. $Z$ has a subset $K$ with the same ends, all bins at least $\beta$, and $\mathrm{cub}\,K\le(1+6\beta)\,\mathrm{cub}\,Z+3\beta(q-p)$.

*Proof.* From the current point go to the first point of $Z$ at distance at least $\beta$. If the last chosen point is not $q$, replace it by $q$. Each bin contains a gap $g$ with $|B|\le|g|+2\beta$, and these gaps are different. Expand $(|g|+2\beta)^3$, use $|g|^2\le|g|+|g|^3$, and that there are at most $(q-p)/\beta$ bins. $\square$

Now let $\pi'$ be an optimum for the price $s'$, $c'$ its interpolation `Itp`, and $e=W-c'$. The cell $x$ is a *contact* if $e_xe_{x+1}\le0$. Let $Z'$ be the set of contacts with $0$ and $m$. It contains $\pi'$. We write $\mathrm{opt}_s$ for the least cost with price $s$. So $\mathrm{energy}(c')+\mathrm{cub}\,Z'\le F(\pi')\le\mathrm{opt}_{s'}$. At a contact $|e_x|\le|\Delta W_x|+|\Delta c'_x|$. For $\zeta,\theta\in(0,1]$ let
$$r=50\zeta(\mathrm{opt}_{s'}+\ell)+\frac{16}{\zeta^2}\Bigl[\Bigl(\frac\ell\zeta+1\Bigr)\theta+\frac1\theta\sum_x(\Delta W_x)^4+d\,\mathrm{opt}_{s'}\Bigr].$$

**Lemma A2 (above).** $\mathrm{opt}_s\le F(\pi')+M_s(Z')+r$ for $s\le1\le\ell$.

**Lemma A3 (below).** $\mathrm{opt}_0\le\mathrm{opt}_{s'}-M_{s'}(Z')+r$.

*Proof.* For A2 apply A1 with $\beta=\zeta$ to an optimal $K$ in $M_s(Z')$. The noise terms are at most
$$(1+\zeta)\,\mathrm{energy}(c')+\Bigl(1+\frac1\zeta\Bigr)\sum_B\frac{(\Delta e)^2}{|B|}\le(1+\zeta)\,\mathrm{energy}(c')+\frac8{\zeta^2}\sum_{x\in K_\zeta}e_x^2 .$$
Then use $e_x^2\le2(\Delta W_x)^2+2(\Delta c'_x)^2$, $\sum_x(\Delta c'_x)^2\le d\,\mathrm{energy}(c')$ and $(\Delta W)^2\le\theta+(\Delta W)^4/\theta$. There are at most $\ell/\zeta+1$ points. For the cubes use $\mathrm{cub}\,K\le\mathrm{cub}\,Z'+M_s(Z')$ and $M_s(Z')\le6\,\mathrm{cub}\,Z'+3\ell$, which is A1 with $\beta=1$. For A3 apply A1 in each bin of $\pi'$, and take only the ends if the bin is shorter than $\zeta$. The same bound for the noise holds there. So the new set costs at most $\mathrm{energy}(c')+\mathrm{cub}\,Z'+r=F(\pi')-\mathrm{cub}\,\pi'+\mathrm{cub}\,Z'+r$. $\square$

This is proved in [Sandwich.lean](../lean/PriceLimit/Sandwich.lean), for each partition $\pi'$. In A1 take there a separated subset with the largest number of points.

*The error.* $r$ is an explicit measurable function of $g$. $\mathbb E\sum(\Delta W)^4=3d\ell$. Choose $\zeta$, then $\theta$, then $d$: $\limsup_{\ell}\mathbb Er/\ell$ is as small as we like, for given $s'$.

**Lemma A4 (blocks).** Cut $[p,q]$ into blocks $J=[p_J,q_J]$. Let $Z_0$ be a set of mesh points in $[p,q)$, $Z=Z_0\cup\{p,q\}$, $M_J=M_s((Z_0\cap[p_J,q_J))\cup\{p_J,q_J\})-s$, and $V$ the number of blocks with a point of $Z_0$ (*visited* blocks). Then $M_J\ge0$, $M_J=0$ for the other blocks, and
$$0\le M_s(Z)-s-\sum_JM_J\le2sV.\tag{2.1}$$

*Proof.* Let $f_J,l_J$ be the first and the last point of $Z_0$ in a visited block. *Above.* Take the optimal sets $K_J$ of the visited blocks without $p_J,q_J$, all $f_J,l_J$, and $p,q$. In cells between $f_J$ and $l_J$ the new widths are at most those of $K_J$, and the gaps are those of $Z$. In all other cells the bin is a gap of $Z$. There are at most $2$ extra bins for each visited block. *Below* (this proof is from the referee). For an optimal $K\subset Z$ take $(K\cap J)\cup\{p_J,q_J\}$ in each block. The inner points of these sets are together at most those of $K$. For the cubes compare cell by cell: if $g\subset I$ are intervals, then $|I\cap J|^2-|g\cap J|^2\le|I|^2-|g|^2$, since both the difference and the sum of the lengths become smaller. $\square$

With blocks of length $\sigma$ each $M_J$ is at most $s/12$, the cost of one bin less $s$. So with $V_1$ the number of visited blocks of length $\sigma$
$$0\le M_s(Z)-s\le3sV_1,\qquad M_s(Z)\le3s\Bigl(\frac\ell\sigma+2\Bigr).\tag{2.2}$$

**Lemma A5 (stability).** Let $Y,Y'$ be subsets of a block of length $N\sigma$ with the same ends, of Hausdorff distance at most $\eta\sigma$, $\eta\le1\le N$. Then $|M_s(Y)-M_s(Y')|\le4N^3\eta s$.

*Proof.* Let $c=2\eta\sigma$. In the cells of a gap $g$ of $Y'$ that are farther than $\eta\sigma$ from its ends we have $w_Y\ge|g|-c$. So $\sum_{Y'}(|g|-c)_+^3\le\sum_Y|g|^3$. With $x^3\le(x-c)_+^3+3cx^2$ this gives $\mathrm{cub}\,Y'\le\mathrm{cub}\,Y+\frac12N^2\eta s$. An optimal $K\subset Y$ has at most $N^3/12+1$ bins. Move its points to the nearest points of $Y'$, and in a tie to the left one. This map is monotone and keeps the ends. The image can have fewer points, which only helps. Each bin grows by at most $c$. $\square$

The ends of the block are always in the sets. So a contact near the end of a block needs no extra estimate later.

## 3. One scale for all curves

**Trees.** For a length $\tau$ the tree $\mathcal T_\tau$ has the intervals of length $w=4^i\tau$, $i\ge0$, up to the first length $w_{\rm top}\ge\frac14$. So $\tau\le\frac14\le w_{\rm top}<1$. $\ell$ is a multiple of $w_{\rm top}$. Let $L=\log(e/\tau)$ and $a=4L$. The tree has at most $L$ scales and at most $2\ell/\tau$ intervals.

**Lemma B1 (one list).** For each block $k$ let $X_k=X(\omega_k,z_k)\in[0,b]$, where $\omega_k$ are the increments in the block and $z_k$ is a function of the earlier increments. Let $\mu_k=\mathbb EX(\cdot,z)|_{z=z_k}$. $X$ is jointly measurable in $(\omega,z)$. This is a hypothesis, and then $\mu$ is measurable. If $H>0$ and $0<\theta b\le1$, then
$$\mathbb P\Bigl(\Bigl|\sum_k(X_k-\mu_k)\Bigr|>\theta b\sum_k\mu_k+\frac H\theta\Bigr)\le2e^{-H}.$$

*Proof.* $e^{y}\le1+y+y^2$ for $|y|\le1$, and $X^2\le bX$. So $\mathbb Ee^{\pm\theta X}\le1\pm\theta\mu+\theta^2b\mu\le e^{\pm\theta\mu+\theta^2b\mu}$. By (Glue) and induction $\mathbb E\exp(\sum\pm\theta(X_k-\mu_k)-\theta^2b\mu_k)\le1$. Use Markov. $\square$

**Lemma B2 (lists).** A *list* is a set of at most $n_*$ disjoint tree intervals, each with an integer $z$, $|z|\le Z$. Their number is at most $e^{2\ell}((2Z+1)/\tau)^{n_*}$.

*Proof.* With $M\le2\ell/\tau$ it is at most $(2Z+1)^{n_*}\sum_{i\le n_*}\binom Mi\le(2Z+1)^{n_*}\tau^{-n_*}\sum_i\binom Mi\tau^i\le(2Z+1)^{n_*}\tau^{-n_*}(1+\tau)^M$. $\square$

**Lemma B3 (wild intervals).** A tree interval $I$ of length $w$ is *wild* if $\max_I|W-W(t_I)|>a\sqrt w$. The others are *tame*. Outside an event of probability at most $2e^{-\ell\tau^2/2L}$, the wild intervals contain together at most $\ell\tau$ blocks, counted with multiplicity.

*Proof.* $\mathbb P(I\text{ wild})\le2e^{-a^2/2}\le2(\tau/e)^8$. So the mean number is at most $2L\frac\ell\tau(\tau/e)^8\le\frac14\ell\tau$. The parts in the top intervals are independent and at most $b_0=L/\tau$. Use B1 with the top intervals as blocks, $\theta=1/b_0$ and $H=\ell\tau/2b_0$. $\square$

**Leaves.** Let $\delta\in[\tau,\frac12]$ and $\varrho=\delta\sqrt\tau$. Let $\mathcal E_I$ be the energy of $u$ on $I$. Start with the top intervals and cut $I$ into four as long as $|I|\mathcal E_I>\varrho^2$ and $|I|>\tau$. The final intervals are the leaves. A leaf is *bad* if $|I|\mathcal E_I>\varrho^2$. Then $|I|=\tau$ and $\mathcal E_I>\delta^2$. So there are at most $\Lambda\ell/\delta^2$ bad leaves. On a good leaf let $z_I$ be the integer next to $(u(t_I)-W(t_I))/\varrho$, and
$$v_u=W(t_I)+z_I\varrho\ \text{ on }I .\qquad\text{Then }|u-v_u|\le2\varrho\ \text{ on }I,$$
also at the right end of $I$, since $|u-u(t_I)|\le\sqrt{|I|\mathcal E_I}\le\varrho$. For given $z_I$ the level $v_u$ is known at the start of $I$.

**Lemma B (one scale).** Let $B\ge1$ and let $X(\omega,z)$ be a jointly measurable functional of the path in a block of length $\tau$ that starts at height $z$, with mean $\mu(z)$. Suppose

* (i) $0\le X\le B\sqrt\tau$ and $\mu(z)\le B\sqrt\tau\,e^{-|z|/\sqrt\tau}$,
* (ii) $X\le B\sqrt\tau\,e^{-a}$ if $|z|>2a\sqrt\tau$ and the path moves by at most $a\sqrt\tau$ in the block,
* (iii) $5\Lambda L^3\tau^{1/6}\delta^{-2/3}\le1$.

Let $A_0\ge1$. There is a measurable set $\mathcal B$ with $\mathbb P(\mathcal B)\le2e^{-\ell}+2e^{-\ell\tau^2/2L}$ such that for each path outside $\mathcal B$ with $T_w(u)\le A_0\ell$ for all curves and all lengths $w$ of the tree, all curves satisfy
$$\Bigl|\sum_{J\text{ in good leaves}}\bigl(X_J-\mu_J\bigr)(v_u)\Bigr|\le\mathcal R\,\ell,\qquad\mathcal R=800\,\Lambda A_0B\,L^2\,\tau^{1/12}\delta^{-1/3}+2B\tau^{3/2}.$$
Here $X_J(v)$ is $X$ for the increments of $J$ and the height $W(t_J)-v$. The leaves and $v_u$ do not depend on $X$. The condition on $T_w$ stands inside, after the path is fixed. Lemma C needs this for its induction. The lemma is used four times: for the chain, and for $X^M$, $X^V$, $X^E$ in Lemma F.

*Proof. Leaves that are not active.* A good leaf is *active* if it is tame and contains a block with $|W(t_J)-v_u|\le2a\sqrt\tau$. Take a block in a good leaf that is not active. If the leaf or the block is wild, B3 counts the block, and $|X_J-\mu_J|\le B\sqrt\tau$. All these blocks give at most $B\sqrt\tau\cdot\ell\tau$. If both are tame, (i) and (ii) give $|X_J-\mu_J|\le B\sqrt\tau e^{-a}$. These blocks give at most $\frac\ell\tau B\sqrt\tau(\tau/e)^4\le B\ell\tau^{3/2}$.

*Number of active leaves.* Let $n_w$ be the number of length $w$. (1) If $w<w_{\rm top}$, the parent has length $4w$ and energy above $\varrho^2/4w$. Parents of one length are disjoint. So $n_w\le16\Lambda\ell w/\varrho^2$. For $w=w_{\rm top}\ge\frac14$ we have $n_w\le\ell/w\le16\ell w$. So $n_w\le17\Lambda\ell w/(\delta^2\tau)$ in both cases. (2) For an active leaf $|W(t_I)-u(t_I)|\le a\sqrt w+2a\sqrt\tau+\frac12\varrho\le4a\sqrt w$. By (1.2) at the scale $w$, $n_w\le7(4a+1)A_0\ell w^{-1/2}\le35aA_0\ell w^{-1/2}$. Since $\min(\alpha w,\alpha'w^{-1/2})\le\alpha^{1/3}\alpha'^{2/3}$, each $n_w$ is at most $28\Lambda aA_0(\delta^2\tau)^{-1/3}\ell$. There are at most $L$ lengths. So the number of active leaves is at most
$$n_*=112\,\Lambda A_0L^2(\delta^2\tau)^{-1/3}\,\ell .$$

*Lists.* For an active leaf $|z_I|\le4a\sqrt w/\varrho+1$. So $Z$ can be chosen with $2Z+1\le12a/\varrho\le48L\tau^{-3/2}$, and $\log((2Z+1)/\tau)\le4L$. By B2 there are at most $e^{2\ell+4Ln_*}$ lists. Put $H=3\ell+4Ln_*\le7Ln_*$. For each list use B1 for the blocks in its intervals. The heights are $W(t_J)-W(t_I)-z_I\varrho$. They are functions of the earlier increments. The probability that B1 fails for some list is at most $2e^{-\ell}$.

*The deviation.* If the list comes from $u$, then by (i), $|u-v_u|\le2\delta\sqrt\tau\le\sqrt\tau$ and (1.2)
$$\sum\mu_J\le B\sqrt\tau\,e\cdot25A_0\ell\tau^{-1/2}\le q:=185\,BA_0\ell .$$
Take $b=B\sqrt\tau$ and $\theta=\sqrt{H/bq}$. $q$ is not random, so $\theta$ may be fixed in advance. $\theta b\le1$ means $Hb\le q$, and this follows from (iii). The bound of B1 is $2\sqrt{Hbq}\le2\sqrt{784\cdot185\,\Lambda}\,A_0BL^{3/2}\tau^{1/4}(\delta^2\tau)^{-1/6}\ell\le800\Lambda A_0BL^2\tau^{1/12}\delta^{-1/3}\ell$. $\square$

The gain is that the entropy counts only $(\delta^2\tau)^{-1/3}$ leaves per unit length, while $\tau^{-1/2}$ blocks are visited.

**Lemma C (chain).** There are $\tau_1\le2^{-20}$, $A_0=2\tau_1^{-1/2}$ and $C_\Lambda$ that depend only on $\Lambda$, and $C_{\Lambda,q}$, with the following property. They are chosen before $q,\tau,d,\ell$ (and $C_{\Lambda,q}$ after $q$). Let $\tau\le\tau_1$. Outside a measurable set of probability at most $\sum_w(2e^{-\ell}+2e^{-\ell w^2/2L_w})$, with the sum over the lengths used and $L_w=\log(e/w)$, for all curves

* (a) $T_w(u)\le A_0\ell$ for all lengths $w$ of $\mathcal T_\tau$,
* (b) $|T_{w'}(u)-T_w(u)|\le C_\Lambda w^{1/20}\ell$ for all lengths $w'\le w$ of $\mathcal T_\tau$,
* (c) $|T_{\tau/q}(u)-T_\tau(u)|\le C_{\Lambda,q}\tau^{1/20}\ell$ for a given integer $q\ge2$, if $\tau$ is small for $q$ and $\tau/q$ is a multiple of $d$.

*Proof.* Consider the step from $\tau$ to $\tau/q$. Let $X=\sum_{i<q}\sqrt{\tau/q}\,h((z+S_i)/\sqrt{\tau/q})$. By (1.1) $\mu(z)=\sqrt\tau h(z/\sqrt\tau)$, and $X$ satisfies (i) and (ii) with $B=2\sqrt q$. $X$ is continuous in the path and in $z$. Use Lemma B with $\delta=\tau^{1/20}$. $\delta\le\frac12$ holds since $\tau\le2^{-20}$. (iii) holds for small $\tau$. Let $A(w)=\sup_uT_w(u)/\ell\le w^{-1/2}$. Going from $v_u$ to $u$ costs at most

* $610\,\delta A(\tau)\ell$ in $T_\tau$, by the bound for $h(x)-h(x')$ and (1.2),
* $C\sqrt q\,\delta A(\tau/q)\ell$ in $T_{\tau/q}$, if $2\delta\sqrt q\le1$. For $q=4$ the factor is $448\delta$,
* $(1+\sqrt q)\sqrt\tau\,\Lambda\ell/\delta^2$ for the bad leaves.

$A(\tau/q)$ is finite. So the second term can be moved to the left side if its factor is at most $\frac12$. All other terms are at most $C_q\Lambda A_0\tau^{1/20}$, because $L^2\tau^{1/60}$ is bounded. So $A(\tau/q)\le A(\tau)+C_q\Lambda A_0\tau^{1/20}$, and the difference of $T_{\tau/q}$ and $T_\tau$ has the same bound. This is (c), given (a).

For lengths $w\ge\tau_1$ nothing is to prove: $A(w)\le w^{-1/2}\le\frac12A_0$. Let $w_*\in[\tau_1,4\tau_1)$ be the last of them. From there on use the step with $q=4$. The tree in Lemma B still goes up to $w_{\rm top}\ge\frac14$. (If the tree stopped at $w_*$, there would be too many leaves of the top length.) Suppose (a) holds down to $w\le w_*$. Then the bound at $w/4$ is at most $\frac12A_0+C_4\Lambda A_0\sum_{w\le w'\le w_*}w'^{1/20}\le A_0(\frac12+15C_4\Lambda(4\tau_1)^{1/20})$. Choose $\tau_1$ so small that this is at most $A_0$. This gives (a), and (b) for $w\le w_*$ by summing. For $w\ge\tau_1$ (a) gives $|T_{w'}-T_w|\le A_0\ell\le A_0\tau_1^{-1/20}w^{1/20}\ell$. So take $C_\Lambda\ge A_0\tau_1^{-1/20}$. For fixed $\tau$ there are finitely many scales, and each fails with a probability that tends to $0$ as $\ell\to\infty$. $\square$

## 4. Thinning for all curves

**The two meshes.** The price is $s$, and $\rho=1/p$ with an integer $p$. The fine mesh is $d=\rho\sigma/j$ with an integer $j\ge1$, and every $j$-th point is a point of the *coarse* mesh $\rho\sigma$. All bounds must be uniform in $j$. $\tau=RN\sigma$ with integers $N,R\geq1$. A block $J$ of length $\tau$ consists of $R$ blocks $J'$ of length $N\sigma$. For a curve $u$ let $Z(u)$ be the set of *fine* contacts of $W-u$ with $0,m$. $M_{J'}(u)$ is defined from it as in A4. For a constant level $v$ let $M^c_{J'}(v)$ be the same with the *coarse* contacts of $W-v$: coarse points $y$ in $J'$ with $(W_y-v)(W_{y+j}-v)\le0$.

### 4.1 The mean at a constant level

$m_N(x)=N^{-1/2}s^{-1}\mathbb EM^c_{J'}$ for the start $x\sqrt{N\sigma}$. By scaling it depends only on $N$ and $\rho$, not on $s$ or $j$. Let $a_N(\rho)=\int m_N$.

**Lemma D.** (a) For a walk from $z\sqrt\sigma$, the block $[i\sigma,(i+1)\sigma]$ is visited with probability at most $2(i+1)^{-1/2}e^{-z^2/2(i+1)}$. (b) $m_N(x)\le12e^{-x^2/2}$ and $a_N(\rho)\le31$. (c) With $X^M=\sigma^{-5/2}\sum_{J'\subset J}M^c_{J'}$ and $\varepsilon_R=(R^{-1/2}(1+\log R))^{1/2}$
$$\bigl|\mathbb EX^M-a_N(\rho)\sqrt\tau\,h(x)\bigr|\le123\,\varepsilon_R\sqrt\tau\,e^{-|x|},\qquad x=\frac z{\sqrt\tau}.$$

*Proof.* (a) If the block is visited, the path moves in it at least by its height at the start. So by (Maximum) the probability is at most $\int\varphi_i(w-z)\,2e^{-w^2/2}dw$, and this is the stated number. (b) By (2.2) and (a) $\mathbb EM^c_{J'}\le3s\sum_{i<N}2(i+1)^{-1/2}e^{-z^2/2(i+1)}\le12s\sqrt Ne^{-z^2/2N}$. Integrate. (c) Work in units of $\sqrt{N\sigma}$, with the start $y=x\sqrt R$. The mean is $\sqrt{N\sigma}\sum_{i<R}\mathbb Em_N(y+\sqrt i\,g)$. Let $\psi=m_N-a_Nh$. Then $\int\psi=0$ and $|\psi|\le43e^{-x^2/2}$. So for $i\ge1$
$$|\mathbb E\psi(y+\sqrt i\,g)|=\Bigl|\int\psi(z)\bigl(\varphi_i(z-y)-\varphi_i(y)\bigr)dz\Bigr|\le\sup|\varphi_i'|\int|z\psi|\le\frac{21}i .$$
With (1.1) for $h$ the error is at most $64(1+\log R)\sqrt{N\sigma}$. Both sides are also at most $31\sqrt\tau e^{-x^2/2}$. Take the geometric mean, and $x^2/4\ge|x|-1$. $\square$

### 4.2 Constant levels in place of curves

Let $b=2\delta\sqrt\tau$. A fine cell $x$ is *near* $v$ if the interval between $W_x-v$ and $W_{x+1}-v$ meets $[-b,b]$.

**Lemma E.** For $N,R\ge1$, $\eta\le1$ and $p_*>0$ there are $\delta_0>0$ and, for $\delta\le\delta_0$, a number $\rho_0$, and an integer $p_0$ such that for $1/\rho$ a multiple of $p_0$, $\rho\le\rho_0$, all $j$, all $\sigma$ and each level $v$ there is an event $E'_J$ that depends on the path in $J$ and on $v$ and is jointly measurable, with the properties below. In the proof $1/\eta$ is an integer (else make $\eta$ smaller), $p_0=8q_0^k/\eta$, and $\rho_0$ is a function of $\delta$ and $p_*$.

* (a) $\mathbb P(E'_J)\le p_*$ for each start, and $E'_J$ contains only paths with a near cell in $J$. So $\mathbb P(E'_J)\le15\sqrt{p_*}\,e^{-|x|}$ with $x$ as in Lemma D.
* (b) Let $u$ be a function with $|u-v|\le b$ on all mesh points of $J$, also at the right end. Outside $E'_J$, in each block $J'\subset J$ the fine contacts of $W-u$ and the coarse contacts of $W-v$, both with the ends of $J'$, have Hausdorff distance at most $\eta\sigma$.
* (c) In a block $J'$ without near cells there are no such contacts at all.

*Proof. (c).* If both $W_x-v$ and $W_{x+1}-v$ are above $b$, then $W-u>0$ at both points. In the same way below $-b$. So a fine contact of $W-u$ is a near cell. Between $y$ and $y+j$ with $W-v$ of different signs there is a fine cell where $W-v$ changes sign or is $0$. It is near, and at distance at most $\rho\sigma$ from $y$.

*The event.* Let $\kappa=\eta\sigma/4$. Cut $J$ into intervals $G$ of length $\kappa$. Let $x_G$ be the first near cell in $G$, if there is one. $E'_J$ occurs if there is a near cell in $J$ and one of these holds:

* (1) for some $G$ the interval $U=[x_G+1,x_G+1+\kappa]$ is inside $J$, and $W-v$ does not take both a value above $b$ and a value below $-b$ at coarse points of $U$,
* (2) some fine step in $J$ is larger than $b$ in absolute value.

*Proof of (b).* Suppose $E'_J$ does not occur. Let $x\in J'$ be a near cell, in $G$. Then $x_G\le x$, and $x-x_G\le\kappa$. *If $U\subset J$*, there are two coarse points in $U$ where $W-v$ is above $b$ and below $-b$. Between them $W-v$ has a coarse contact. $W-u$ has different signs there too, so it has a fine contact between them. Both are within $2\kappa$ of $x$. If such a contact is not in $J'$, an end of $J'$ lies between it and $x$. *If $U\not\subset J$*, the right end of $J$ is within $2\kappa$ of $x$, and the right end of $J'$ is not farther. So $x$ has a point of each of the two sets within $2\kappa$. Each contact is within $\rho\sigma$ of a near cell in $J'$ by (c). So the Hausdorff distance is at most $2\kappa+\rho\sigma\le\eta\sigma$.

*Proof of (a), large steps.* By the fourth moment (2) has probability at most $\frac\tau d\cdot\frac{3d^2}{b^4}=\frac{3d}{16\delta^4\tau}\le\frac\rho{4\delta^4}$.

*Restart.* Without (2), $|W_{x_G+1}-v|\le2b$. The event that $x$ is the first near cell of $G$ depends on the steps before $x+1$. Let $D_x$ be the event that the later steps, from a start in $[-2b,2b]$, fail to reach both sides at coarse points within time $\kappa$. By monotonicity in the start it is enough to take the worst start for each side. Then $D_x$ depends only on later steps. So $\mathbb P(\exists x:x=x_G,D_x)=\sum_x\mathbb P(x=x_G)\mathbb P(D_x)\le p_0$ if $\mathbb P(D_x)\le p_0$ for all $x$. There are $4RN/\eta$ intervals $G$.

*Bound for $p_0$.* Let $k\ge1$ and $q_0\ge4$ be integers and $\theta_i=\frac\kappa2q_0^{-i}$ for $0\le i\le k$. Let $1/\rho$ be a multiple of $8q_0^k/\eta$, with $1/\eta$ an integer. Then all $\theta_i$ are multiples of $\rho\sigma$. Let $y_0$ be the first coarse point from $x+1$ on. It is at distance less than $\rho\sigma\le\theta_k$. The points $y_0+\theta_i$ are coarse and in $U$. For $i<k$ let

* $U_i$: $W(y_0+\theta_i)-W(y_0+\theta_{i+1})\ge\sqrt{\theta_i}$. The variance is at least $\frac34\theta_i$, so $\mathbb P(U_i)\ge\frac19$. These events are independent.
* $V_i$: $|W(y_0+\theta_{i+1})-W(x+1)|\le\frac12\sqrt{\theta_i}$. The variance is at most $2\theta_{i+1}=2\theta_i/q_0$. So $\mathbb P(V_i^c)\le8/q_0$ by Chebyshev.

On $U_i\cap V_i$ the height above $v$ at $y_0+\theta_i$ is at least $\frac12\sqrt{\theta_i}-2b>b$, if $\sqrt{\theta_k}\ge6b$. All $U_i$ fail with probability at most $(\frac89)^k$. The other side is the same. So $p_0\le2(\frac89)^k+16k/q_0$, and
$$\mathbb P(E'_J)\le\frac{4RN}\eta\Bigl(2\bigl(\tfrac89\bigr)^k+\frac{16k}{q_0}\Bigr)+\frac\rho{4\delta^4}.$$
Choose $k$, then $q_0$, so that each of the first two terms is at most $p_*/3$. $\sqrt{\theta_k}\ge6b$ means $\delta^2\le\eta/(1152\,RNq_0^k)$. This is $\delta_0$, together with $\delta_0\le\frac12$. Then $\rho_0=\frac43\delta^4p_*$. None of these depends on $\sigma$ or $j$.

*The decay.* If there is a near cell in $J$, the path moves in $J$ by at least $|z|-b$. With $b\le\sqrt\tau$ the probability is at most $2e^{-(|x|-1)_+^2/2}\le3.3\,e^{-x^2/4}$. Take the geometric mean with $p_*$, and $x^2/8\ge|x|-2$. $\square$

**Visited blocks.** Let $X^V(v)=\sqrt{N\sigma}\cdot\#\{J'\subset J:J'\text{ has a near cell}\}$. Let $\delta\le\frac1{2\sqrt R}$, so that $b\le\sqrt{N\sigma}$. As in Lemma D(a), $J'_i$ has a near cell with probability at most $5(i+2)^{-1/2}\exp(-x^2R/2(i+2))$. Sum over $i<R$:
$$\mathbb EX^V\le10\sqrt\tau\,e^{-x^2/4}\le28\sqrt\tau\,e^{-|x|},\qquad X^V\le\sqrt R\sqrt\tau .\tag{4.1}$$
The factor $28$ does not depend on $N$ or $R$. This matters below.

### 4.3 The main lemma

**Lemma F.** For each $\varepsilon>0$ there are $N,R$, a $\rho_0>0$, an integer $p_0$ and $s_0>0$, all chosen before $\rho,s,j$, with the following property. Let $1/\rho$ be a multiple of $p_0$, $\rho\le\rho_0$, $s\le s_0$ and $j\ge1$. Outside an event whose probability tends to $0$ as $\ell\to\infty$, for all curves
$$\bigl|\sigma^{-5/2}M_s(Z(u))-a_N(\rho)\,T_\tau(u)\bigr|\le\varepsilon\ell,\qquad\tau=RN\sigma .$$

*Proof.* Use Lemma C for $\mathcal T_\tau$, and Lemma B for $X^M$, $X^V$ and $X^{E}=\sqrt\tau1_{E'_J}$, with one fixed $\delta$ and $B=28+\sqrt RN^{5/2}$ (and $B\ge40$). $X^M$ is a minimum over finitely many subsets, with finitely many cases for the set of contacts. So it is jointly measurable. $X^V$ and $X^E$ are so too. Conditions (i): $M^c_{J'}\le N^3s/12$ gives $X^M\le\sqrt RN^{5/2}\sqrt\tau$, and $\mathbb EX^M\le24\sqrt\tau e^{-x^2/2}\le40\sqrt\tau e^{-|x|}$. (ii): if the path starts above $2a\sqrt\tau$ and moves by at most $a\sqrt\tau$, there is no near cell, since $a\ge4$, and all three functionals are $0$. (iii) holds for small $\tau$. The steps, each divided by $\ell$:

1. *Blocks.* By (2.1) $\sigma^{-5/2}M_s(Z(u))$ differs from $\sigma^{-5/2}\sum M_{J'}(u)$ by $2\sqrt\sigma\,V(u)+\sqrt\sigma$. On good leaves a visited block has a near cell for $v_u$. In a bad leaf at most $R$ blocks are visited for each $J$. Step 5 covers them. So $\sqrt{N\sigma}\,V(u)\le\sum X^V_J(v_u)$ there. By (4.1), (1.2) and Lemma B this is at most $(2000A_0+\mathcal R)\ell$. The error is at most $2N^{-1/2}(2000A_0+\mathcal R)$.
2. *From $u$ to $v_u$.* Outside $E'_J$ use Lemma E and A5: $\sigma^{-5/2}\cdot4N^3\eta s=4N^{5/2}\eta\sqrt{N\sigma}$ for each block with a near cell. This gives $4N^{5/2}\eta(2000A_0+\mathcal R)$. On $E'_J$ the difference in $J$ is at most $\sqrt RN^{5/2}\sqrt\tau$. By Lemmas E(a) and B this gives $\sqrt RN^{5/2}(15\sqrt{p_*}\cdot70A_0+\mathcal R)$.
3. *The mean.* Lemma B for $X^M$ gives $\mathcal R$. Lemma D(c) gives $123\varepsilon_R\cdot70A_0$.
4. *From $T_\tau(v_u)$ to $T_\tau(u)$:* at most $31\cdot610\,\delta A_0$, as in Lemma C.
5. *Bad leaves.* At most $C\sqrt\tau\,(\sqrt RN^{5/2}+31)\Lambda/\delta^2$.

$\mathcal R$, the bad leaves and $\sqrt\sigma/\ell$ tend to $0$ as $s\to0$ for fixed $N,R,\eta,p_*,\delta$, and they do not depend on $\rho$ or $j$. So choose $N$ and $R$ for 1 and 3, then $\eta$, then $p_*$ for 2, then $\delta\le\min(\delta_0,1/(2\sqrt R))$ for 4 and (4.1), then $\rho_0,p_0$ by Lemma E, then $s_0$. $\square$

## 5. The end of the proof

**Two prices with the ratio $n^3$.** Let $s=n^3s'$, so $\sigma=n\sigma'$. Take the mesh $d=\rho\sigma'$. For the price $s'$ use Lemma F with $j=1$, for the price $s$ with $j=n$. The coarse mesh for $s$ is $nd=\rho\sigma$. So both prices have the same $N,R,\rho$, and the constants are the same number $a_N(\rho)$, exactly. It is not necessary that $a_N(\rho)$ has a limit for $\rho\to0$ or $N\to\infty$. So the comparison of two meshes, S5 of the [second reading](../reviews/limit-constants-referee.md), is not needed. The passage from the fine to the coarse mesh is inside Lemma E.

**The numbers $n=q4^k$.** Let $Q\ge2$ be an integer, $n=q4^k$, $k\ge0$, $Q\le q\le4Q$. Then $\tau=RN\sigma=q4^k\tau'$. The two trees $\mathcal T_\tau$ and $\mathcal T_{\tau'}$ have no common length in general. But $\tau/q=4^k\tau'$ is a length of $\mathcal T_{\tau'}$, since it is below $\frac14$. So Lemma C(c) for $\mathcal T_\tau$ and C(b) for $\mathcal T_{\tau'}$ give
$$|T_\tau(u)-T_{\tau'}(u)|\le(C_{\Lambda,Q}+C_\Lambda)\tau^{1/20}\ell,\qquad C_{\Lambda,Q}=\max_{q\le4Q}C_{\Lambda,q}.\tag{5.1}$$

**Lemma G.** For $\varepsilon>0$ and $Q\ge2$ there is $s_0$ such that for $s\le s_0$ and $s=n^3s'$ with $n$ as above
$$A(s)\le(1+n^{-5/2})\,A(s')+\varepsilon .$$

*Proof.* Let $\mathcal G$ be the event that $\mathrm{opt}_{s'}\le\Lambda\ell$ and that Lemma F for both prices holds with $\frac\varepsilon4$ and (5.1) with $\varepsilon/(4\cdot31)$, for small $s$. More exactly, let $\mathcal G$ be the complement of the measurable bad sets, intersected with $\{\mathrm{opt}_{s'}\le\Lambda\ell\}$ (`optP_measurable`). Its probability tends to $1$ as $\ell\to\infty$ for fixed $s,s',d$. For $\mathrm{opt}_{s'}$ compare with bins of $\lceil1/d\rceil$ cells, of length in $[1,2)$. Their cost has mean below $3\ell$ and variance at most $C\ell$. So $\Lambda=4$ is enough. On $\mathcal G$ the curve $c'$ is allowed, with $Z'=Z(c')$ for both prices, and
$$\sigma^{-5/2}M_s(Z')\le\sigma'^{-5/2}M_{s'}(Z')+\varepsilon\ell .$$
Insert this into A2 and use A3 for $M_{s'}(Z')$. On $\mathcal G$, pathwise,
$$\mathrm{opt}_s\le\mathrm{opt}_{s'}+n^{5/2}\bigl(\mathrm{opt}_{s'}-\mathrm{opt}_0+r\bigr)+r+s^{5/6}\varepsilon\ell .$$
For every path A2 gives $\mathrm{opt}_s\le\mathrm{opt}_{s'}+sm+r$, since one can keep all points of $Z'$. The factor $m=\ell/d$ does no harm, because $\ell\to\infty$ for fixed $d$. In both bounds the optimum $\pi'$ has disappeared. So no measurable choice of $\pi'$ is needed. Take means, with the set $\mathcal G$. Note $r\ge0$ and $\mathrm{opt}_{s'}\ge\mathrm{opt}_0$. Now

* $\mathbb E\,\mathrm{opt}_s\ge P(s)\ell$ and $\mathbb E\,\mathrm{opt}_0\ge C\ell$ by `priceP_mul_le` and `priceP_zero`,
* $\mathbb E\,\mathrm{opt}_{s'}\le(P(s')+\varepsilon')\ell$ for small $d$ and large $\ell$ by `priceRisk_near`.

Let $\ell\to\infty$ through common multiples of the top lengths and of $\lceil1/d\rceil d$. Then let $1/\rho\to\infty$ through multiples of $p_0$, so $d\to0$, for fixed $s,s'$. This gives $P(s)\le P(s')+n^{5/2}(P(s')-C)+s^{5/6}\varepsilon$. Subtract $C$ and divide by $s^{5/6}=n^{5/2}s'^{5/6}$. $\square$

**All pairs of prices.** Let $s\le s_0/8$ and $s'<s$ with $r_0=(s/s')^{1/3}\ge Q$. Choose $k\ge0$ with $4^kQ\le r_0<4^{k+1}Q$, and $q=\lceil r_0/4^k\rceil$, $n=q4^k$. Then $Q\le q\le4Q$ and
$$r_0\le n<r_0+4^k\le\Bigl(1+\frac1Q\Bigr)r_0 .$$
So $\bar s=n^3s'$ satisfies $s\le\bar s\le(1+\frac1Q)^3s\le s_0$. $P$ is increasing (`priceP_mono`). Hence
$$A(s)\le\Bigl(\frac{\bar s}s\Bigr)^{5/6}A(\bar s)\le\Bigl(1+\frac1Q\Bigr)^{5/2}\Bigl[\bigl(1+n^{-5/2}\bigr)A(s')+\varepsilon\Bigr].$$
Fix $s$ and let $s'\to0$ along a sequence with $A(s')\to\liminf_0A$. Then $n\to\infty$. So $A(s)\le(1+\frac1Q)^{5/2}(\liminf_0A+\varepsilon)$ for all $s\le s_0(\varepsilon,Q)/8$. Therefore $\limsup_0A\le(1+\frac1Q)^{5/2}(\liminf_0A+\varepsilon)$ for all $Q$ and $\varepsilon$. By `priceP_order` $A$ is bounded on $(0,1]$. So $A$ converges. The limit is positive by `PriceLaw.pos`. $\square$

## 6. Lemmas, lines and risk

| Part | Needs | Lines | Risk | State, and what is in `oracle/lean` |
|---|---|--:|---|---|
| A1 to A3, the error $r$ | | 640 | | **Done**: `Thin`, `Sandwich` |
| G and the limit | A2, A3, F, C | 765 | | **Done**: `Sure`, `Step`, `Limit`, `Main` |
| A4, A5 | | 450 | medium | `Thin` has `exists_mrg`, `mrg_le_of`, `wid_mono`, `cub_mono` |
| $h$, (1.1), (1.2), (Maximum), (Glue) | | 400 | low | `gaussLaw_sum`, `path_group`, `sig_indep`. `block_max` has only fourth moments, too weak for B3 |
| B1, B2, B3 | (Glue), (Maximum) | 450 | medium | `Count/Entropy`, `Count/Bernstein` are for Poisson paths on $[0,1]$. Models only |
| B | B1 to B3, (1.2) | 700 | **high** | `Count/Active`, `Count/Coding` as models |
| C | B, (1.1), (1.2) | 350 | medium | |
| $m_N$: measurable, integrable, $0\le m_N\le12e^{-x^2/2}$ | (2.2), (Maximum) | 100 | low | $m_N$ and $h$ are functions on $\mathbb R$, and $a_N(\rho)$ is an integral over $\mathbb R$ |
| D | $m_N$, (1.1) | 300 | medium | Gaussian convolution, densities $\varphi_i$ |
| E, (4.1) | (Maximum) | 450 | medium | `sig_indep`, `cell_pow`. `no_pin` as a model |
| F | A4, A5, B, C, D, E | 500 | medium | |

The first two numbers are real (the files have 1400 lines). The others are guesses, together 3700 lines. The formula $c_P=c^*\kappa_{\rm bin}$ is not included.

*In parallel now:* A4 with A5; the facts on $h$ and walks; B1 and B2; E. After the facts on walks: B3, $m_N$, D and (4.1). C and F can start at once with their inputs as hypotheses, since `LemB`, `LemC`, `LemD`, `LemE` and `LemV` are definitions in [Blocks.lean](../lean/PriceLimit/Blocks.lean) and [Defs.lean](../lean/PriceLimit/Defs.lean).

*The riskiest step* is Lemma B. The path outside the good event, the leaves of an arbitrary curve and the finite set of lists must fit together, and the levels are relative to $W(t_I)$. I expect no gap in the mathematics, but most of the bookkeeping is there.

## 7. Points that were checked

The referee checked these points and found them correct. They are easy to lose in Lean.

* Lemma B: the count (2) uses $T_w\le A_0\ell$ for all longer lengths $w$ of the *same* tree. The set of lists is fixed before the path is seen. Only the number $q$ enters $\theta$.
* Lemma E: the intervals $U$ may leave the block $J'$, and near the end of $J$ there is no condition. The ends of $J'$ in both sets cover this.
* Lemma F: $\mathcal R$ does not depend on $\rho$ and $j$, and in step 1 the constant $2000A_0$ does not depend on $N$ and $R$.
* Section 5: for $s$ the contacts of $c'$ are those on the fine mesh $d$. Only the constant levels use the coarse mesh.
* Order of the limits: $\ell\to\infty$, then $\rho\to0$ for fixed $s,s'$, then $s'\to0$, then $s\to0$, then $Q\to\infty$ and $\varepsilon\to0$. $\tau_1$ and $A_0$ depend only on $\Lambda=4$. `Limit.lean` confirms that these quantifiers fit together.

## State and next steps

* Done: the complete proof on the mesh with constants, the referee's report with its repairs, the contract, and in Lean A1 to A3, G and the limit.
* Next: the open statements of section 8. The table in section 6 says which can be done now.

## 8. The contract in Lean

The definitions are in [Defs.lean](../lean/PriceLimit/Defs.lean) (`mrg`, `zer`, `locT`, `Curve`, `Sure`, `LemA2`, `LemA3`, `LemC`, `LemF`, `LemG`) and [Blocks.lean](../lean/PriceLimit/Blocks.lean) (`Local`, `LemB`, `XM`, `XV`, `mN`, `aN`, `LemD`, `LemE`, `LemV`). `mrg s d Z p q` is $M_s(Z)$, `zer e j p q` is the set of contacts of $e$ on every $j$-th point with the ends, `locT d b m e` is $T_{bd}$ on $m$ cells. `Sure Q` means: for each $\varepsilon$ there is $D$ such that for all large multiples $m$ of $D$, $Q$ holds outside a measurable set of probability at most $\varepsilon$. The file below elaborates. All statements with `sorry` are open. The last theorem follows from them.

```lean
import PriceLimit.Main
import PriceLimit.Blocks

/-! Contract for Theorem P. Definitions are in PriceLimit/Defs.lean and PriceLimit/Blocks.lean.
Proved: A1 (`exists_sep`), A2 (`lemA2`), A3 (`lemA3`), G (`lemG_of`), the limit (`priceLaw_of_two`).
All statements with sorry are open. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

/-! ### A4 and A5 -/

/-- One bin is always there. -/
theorem le_mrg {s d : ℝ} {Z : Finset ℕ} {p q : ℕ} (hs : 0 ≤ s) (hd : 0 < d) (hp : p ∈ Z)
    (hq : q ∈ Z) (h : p < q) : s ≤ mrg s d Z p q := sorry

/-- One bin is enough. -/
theorem mrg_le_one {s d : ℝ} {Z : Finset ℕ} {p q : ℕ} (hd : 0 < d) (hp : p ∈ Z) (hq : q ∈ Z)
    (h : p < q) : mrg s d Z p q ≤ s + wid d p q ^ 3 / 12 := sorry

/-- A4, (2.1): k blocks of b cells. Y is the set of contacts without the ends. -/
theorem mrg_blocks {s d : ℝ} {b k : ℕ} (hs : 0 ≤ s) (hd : 0 < d) (hb : 0 < b) (hk : 0 < k)
    (Y : Finset ℕ) (hY : Y ⊆ Finset.range (k*b)) :
    let r := mrg s d (insert 0 (insert (k*b) Y)) 0 (k*b) - s - ∑ i ∈ Finset.range k,
      (mrg s d (insert (i*b) (insert ((i+1)*b) (Y ∩ Finset.Ico (i*b) ((i+1)*b))))
        (i*b) ((i+1)*b) - s)
    0 ≤ r ∧ r ≤ 2*s*((Finset.range k).filter fun i =>
      (Y ∩ Finset.Ico (i*b) ((i+1)*b)).Nonempty).card := sorry

/-- A4, (2.2): blocks of length σ. -/
theorem mrg_visited {d : ℝ} {b k : ℕ} (hd : 0 < d) (hb : 0 < b) (hk : 0 < k)
    (Y : Finset ℕ) (hY : Y ⊆ Finset.range (k*b)) :
    mrg ((b*d)^3) d (insert 0 (insert (k*b) Y)) 0 (k*b) ≤ (b*d)^3 +
      3*(b*d)^3*((Finset.range k).filter fun i =>
        (Y ∩ Finset.Ico (i*b) ((i+1)*b)).Nonempty).card := sorry

/-- A5: stability. -/
theorem mrg_stable {d σ η N : ℝ} {Y Y' : Finset ℕ} {p q : ℕ} (hd : 0 < d) (hσ : 0 < σ)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hN : 1 ≤ N) (hpq : p < q) (hw : wid d p q ≤ N*σ)
    (hY : Y ⊆ Finset.Icc p q) (hY' : Y' ⊆ Finset.Icc p q) (hp : p ∈ Y) (hq : q ∈ Y)
    (hp' : p ∈ Y') (hq' : q ∈ Y') (h : Close d (η*σ) Y Y') :
    |mrg (σ^3) d Y p q - mrg (σ^3) d Y' p q| ≤ 4*N^3*η*σ^3 := sorry

/-! ### The function h, and walks -/

theorem hat_nonneg (x : ℝ) : 0 ≤ hat x := sorry
theorem hat_continuous : Continuous hat := sorry
theorem hat_le_sq (x : ℝ) : hat x ≤ Real.exp (-x^2/2) := sorry
theorem hat_le (x : ℝ) : hat x ≤ 2*Real.exp (-|x|) := sorry
theorem hat_one : 1/7 < hat 1 := sorry
theorem hat_lip (x y : ℝ) :
    |hat x - hat y| ≤ |x-y| * Real.exp (1/2 + |x-y|)*Real.exp (-|x|) := sorry
theorem hat_integrable : Integrable hat := sorry
theorem hat_integral : ∫ x, hat x = 1 := sorry

/-- (1.1): the mean does not change with the scale. -/
theorem hat_walk {d : ℝ} {b : ℕ} (hd : 0 < d) (hb : 0 < b) (k : ℕ) (z : ℝ) :
    ∑ i ∈ Finset.range k, ∫ g, √(b*d)*hat ((z + path d g (i*b))/√(b*d)) ∂gaussLaw =
      √(k*b*d)*hat (z/√(k*b*d)) := sorry

/-- (1.2), first part. -/
theorem count_le {d A r : ℝ} {b m : ℕ} {e : ℕ → ℝ} (hd : 0 < d) (hb : 0 < b) (hr : 0 ≤ r)
    (h : ∀ y, locT d b m (fun x => e x - y) ≤ A*(m*d)) :
    (((Finset.range (m/b)).filter fun i => |e (i*b)| ≤ r*√(b*d)).card : ℝ) ≤
      7*(r+1)*A*(m*d)/√(b*d) := sorry

/-- (1.2), second part. -/
theorem exp_sum_le {d A : ℝ} {b m : ℕ} {e : ℕ → ℝ} (hd : 0 < d) (hb : 0 < b)
    (h : ∀ y, locT d b m (fun x => e x - y) ≤ A*(m*d)) :
    ∑ i ∈ Finset.range (m/b), Real.exp (-(|e (i*b)| / √(b*d))) ≤ 25*A*(m*d)/√(b*d) := sorry

/-- (Maximum). -/
theorem path_max {d y : ℝ} {n : ℕ} (hd : 0 < d) (hn : 0 < n) (hy : 0 ≤ y) :
    gaussLaw.real {g | ∃ k ≤ n, y < |path d g k|} ≤ 2*Real.exp (-y^2/(2*(n*d))) := sorry

/-- (Glue). -/
theorem gaussLaw_glue (n : ℕ) : (gaussLaw.prod gaussLaw).map
    (fun w : (ℕ → ℝ) × (ℕ → ℝ) => fun l => if l < n then w.1 l else w.2 (l-n)) = gaussLaw :=
  sorry

/-! ### B1, B2, B3 -/

/-- B1: one list. S is the set of blocks in the list, z k is the height at the start of block k. -/
theorem one_list {b : ℕ} {B θ H : ℝ} {X : (ℕ → ℝ) → ℝ → ℝ} {z : ℕ → (ℕ → ℝ) → ℝ}
    (hX : Measurable (Function.uncurry X)) (hdep : ∀ y, DependsOn (fun g => X g y) (Iio b))
    (h0 : ∀ g y, 0 ≤ X g y) (hB : ∀ g y, X g y ≤ B) (hz : ∀ k, Measurable (z k))
    (hzd : ∀ k, DependsOn (z k) (Iio (k*b))) (hθ : 0 < θ) (hθB : θ*B ≤ 1) (hH : 0 < H)
    (S : Finset ℕ) :
    gaussLaw.real {g | θ*B*(∑ k ∈ S, ∫ g', X g' (z k g) ∂gaussLaw) + H/θ <
      |∑ k ∈ S, (X (shft (k*b) g) (z k g) - ∫ g', X g' (z k g) ∂gaussLaw)|} ≤
        2*Real.exp (-H) := sorry

/-- B2: the number of lists with at most n of M intervals and K levels. -/
theorem lists_le (M n : ℕ) {K t : ℝ} (hK : 1 ≤ K) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∑ i ∈ Finset.range (n+1), (M.choose i : ℝ)*K^i ≤ (K/t)^n*Real.exp (M*t) := sorry

/-- The k-th interval of 4^i b cells is wild. -/
def Wild (d : ℝ) (b i : ℕ) (g : ℕ → ℝ) (k : ℕ) : Prop := ∃ x, k*(4^i*b) ≤ x ∧
  x ≤ (k+1)*(4^i*b) ∧ 4*lgt (b*d)*√(4^i*b*d) < |path d g x - path d g (k*(4^i*b))|

open Classical in
/-- B3: wild intervals contain few blocks. -/
theorem wild_le {d : ℝ} {b I M : ℕ} (hd : 0 < d) (hb : 0 < b) (hM : 0 < M)
    (h1 : 1/4 ≤ 4^I*b*d) (h2 : 4^I*b*d < 1) :
    gaussLaw.real {g | (M*4^I*b:ℕ)*d*(b*d) < ∑ i ∈ Finset.range (I+1),
      (((Finset.range (M*4^(I-i))).filter (Wild d b i g)).card : ℝ)*4^i} ≤
        2*Real.exp (-((M*4^I*b:ℕ)*d*(b*d)^2/(2*lgt (b*d)))) := sorry

/-! ### B, C, D, E, (4.1), F -/

theorem lemB {Λ : ℝ} (hΛ : 1 ≤ Λ) : LemB Λ := sorry

theorem lemC {Λ : ℝ} (hΛ : 1 ≤ Λ) (hB : LemB Λ) : LemC Λ := sorry

theorem mN_measurable (N p : ℕ) : Measurable (mN N p) := sorry
theorem mN_nonneg {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (x : ℝ) : 0 ≤ mN N p x := sorry
theorem mN_le {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (x : ℝ) :
    mN N p x ≤ 12*Real.exp (-x^2/2) := sorry
theorem mN_integrable {N p : ℕ} (hN : 0 < N) (hp : 0 < p) : Integrable (mN N p) := sorry
theorem lemD : LemD := sorry

/-- E(c): without near cells there are no contacts. -/
theorem zer_of_not_near {r : ℝ} {e u : ℕ → ℝ} {j p q : ℕ} (hj : 0 < j) (hr : 0 ≤ r)
    (hp : j ∣ p) (hq : j ∣ q) (h : ∀ x, p ≤ x → x < q → ¬ Near r e x)
    (hu : ∀ x, p ≤ x → x ≤ q → |u x| ≤ r) :
    zer (fun x => e x - u x) 1 p q = {p, q} ∧ zer e j p q = {p, q} := sorry

theorem lemE : LemE := sorry
theorem lemV : LemV := sorry

/-- The functionals satisfy the conditions of Lemma B, with B = 28 + √R N^{5/2}. -/
theorem local_XM {N R p j : ℕ} {σ d : ℝ} (hN : 0 < N) (hR : 0 < R) (hp : 0 < p) (hj : 0 < j)
    (hσ : 0 < σ) (hd : p*j*d = σ) (h1 : R*N*σ < 1) :
    Local d (R*(N*p*j)) (40 + √R*N^(5/2:ℝ)) (XM σ d R (N*p*j) j) := sorry
theorem local_XV {N R p j : ℕ} {σ d δ : ℝ} (hN : 0 < N) (hR : 0 < R) (hp : 0 < p) (hj : 0 < j)
    (hσ : 0 < σ) (hd : p*j*d = σ) (h1 : R*N*σ < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1/(2*√R))
    (hV : LemV) : Local d (R*(N*p*j)) (28 + √R) (XV d (2*δ*√(R*N*σ)) R (N*p*j)) := sorry

theorem lemF {Λ : ℝ} (hΛ : 1 ≤ Λ) (hB : LemB Λ) (hC : LemC Λ) (hD : LemD) (hE : LemE)
    (hV : LemV) : LemF aN Λ := sorry

/-! ### The theorem -/

theorem exists_priceLaw : ∃ c, 0 < c ∧ PriceLaw c := by
  have hΛ : (1:ℝ) ≤ 4 := by norm_num
  have hB := lemB hΛ
  have hC := lemC hΛ hB
  exact priceLaw_of_two hC lemD.1 (lemF hΛ hB hC lemD lemE lemV)

end OracleCount.PriceLimit
```
