# The price law: $s^{-5/6}(P(s)-C)$ converges

**Status.** **Lean**: `exists_priceLaw : ∃ c, 0 < c ∧ PriceLaw c` in [Law.lean](../lean/PriceLimit/Law.lean), with `PriceLaw` from [Slope.lean](../lean/PriceLaw/Slope.lean). There are no hypotheses, and the axioms are the standard ones (check: `oracle/lean/PriceLimitCheck.lean`). This note gives the idea of each step. The lemma names are those used in the Lean files. The full written proof is in the [old version](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/price-law-lean.md), which an AI agent [refereed](../reviews/price-law-referee.md). No human has read it. The value of $c$ is not computed in Lean.

**Theorem P.** Let $P(s)$ be the least mean cost per unit length of a partition of the Brownian path with price $s$ for each bin, and $C=P(0)$. Then $A(s)=s^{-5/6}(P(s)-C)\to c$ for some $c>0$ as $s\to0+$.

The proof is that of section 6.1 of [limit-constants.md](limit-constants.md) on a fixed mesh, with sums only. It uses no stochastic integrals, no local times, no moments of suprema and no measurable choice of a curve.

## 1. Notation and the function $h$

$W$ is a Gaussian walk with $m$ cells of width $d$, $\ell=md$ and $\sigma=s^{1/3}$. A *curve* is a function $u$ on the mesh points with $\sum(\Delta u)^2/d\le\Lambda\ell$, $\Lambda=4$. Let
$$h(x)=\mathbb E|x+g|-|x| ,\qquad T_\tau(u)=\sum_J\sqrt\tau\,h\bigl((W-u)(t_J)/\sqrt\tau\bigr)$$
over the blocks $J$ of length $\tau$ with left ends $t_J$. $T_\tau(u)$ stands for the local time of $W-u$ at $0$ at the scale $\tau$. For a Gaussian walk $S$ from $0$ with steps of variance $v$ the sum telescopes:
$$\sum_{i<q}\mathbb E\sqrt v\,h\bigl((z+S_i)/\sqrt v\bigr)=\sqrt{qv}\,h(z/\sqrt{qv}).\tag{1.1}$$
If $T_\tau(u)\le A_0\ell$ for all curves, then for all curves (1.2): at most $7(r+1)A_0\ell\tau^{-1/2}$ blocks have a start with $|x_J(u)|\le r$, where $x_J(u)=(W-u)(t_J)/\sqrt\tau$. Shift the curve by multiples of $\sqrt\tau$.

## 2. The sandwich on the mesh

For a finite set $Z$ of mesh points let $\mathrm{cub}\,Z=\frac1{12}\sum_{\rm gaps}|g|^3$, and let $M_s(Z)$ be the least $\mathrm{cub}\,K+s\,\#\{\text{bins of }K\}$ over subsets $K$ with the same ends, minus $\mathrm{cub}\,Z$.

Let $\pi'$ be an optimum for the price $s'$, $c'$ its interpolation, and $Z'$ the set of cells where $W-c'$ changes sign (*contacts*), with the ends. Dropping points of $Z'$ costs nothing in the noise. So with an error $r$ that is small in the mean for a fine mesh:

* **A1.** $Z$ has a subset $K$ with the same ends, bins at least $\beta$ long, and $\mathrm{cub}\,K\le(1+6\beta)\,\mathrm{cub}\,Z+3\beta\cdot{\rm length}$.
* **A2 (above).** $\mathrm{opt}_s\le F(\pi')+M_s(Z')+r$.
* **A3 (below).** $\mathrm{opt}_0\le\mathrm{opt}_{s'}-M_{s'}(Z')+r$.
* **A4 (blocks).** $M_s(Z)$ is the sum of its values on blocks up to $2s$ for each block that contains a point of $Z$ (2.1), (2.2).
* **A5 (stability).** In a block of length $N\sigma$, $M_s$ changes by at most $4N^3\eta s$ if the set moves by $\eta\sigma$ in the Hausdorff distance.

So the excess of both prices is $M(Z')$ for the same curve. The main claim is that $\sigma^{-5/2}M_s(Z(u))$ is nearly a fixed multiple of $T_\tau(u)$, for all curves at once.

## 3. One scale for all curves

**Trees and leaves.** Cut long intervals into four, as long as length times energy of $u$ is above $\varrho^2=\delta^2\tau$. On a final interval (*leaf*) the curve is constant up to $2\varrho$, and its level $v_u$ is known at the start of the leaf. Only leaves that the path comes near count. There are at most $n_*$ of them, of order $(\delta^2\tau)^{-1/3}\ell$ up to logarithms.

**Lemma B (one scale).** Let $X_J(v)$ be a local functional of the path in the block $J$ and of its height over the level $v$, bounded by $B\sqrt\tau$, with a mean that decays exponentially in the height. Outside an event of small probability, $\sum_J(X_J-\mathbb EX_J)(v_u)$ over the good leaves is at most $\mathcal R\ell$ for all curves, with $\mathcal R$ of order $\tau^{1/12}\delta^{-1/3}$ up to logarithms. *Idea.* B1 is an exponential bound for one fixed list of leaves and levels, B2 counts the lists, and B3 counts the intervals in which the path moves too far. The entropy counts only $(\delta^2\tau)^{-1/3}$ leaves per unit length, while $\tau^{-1/2}$ blocks are visited. This is the gain. The set of lists is fixed before the path is seen.

**Lemma C (chain).** Outside an event of small probability, $T_w(u)\le A_0\ell$ and $|T_{w'}(u)-T_w(u)|\le C_\Lambda w^{1/20}\ell$ for all curves and all lengths $w'\le w$ of the tree, and the same for $T_{\tau/q}$ and $T_\tau$ with a given integer $q$. *Idea.* Use Lemma B with (1.1), from one scale to the next.

## 4. Thinning for all curves

The fine mesh has width $d=\rho\sigma/j$. Every $j$-th point is a point of the coarse mesh $\rho\sigma$. All bounds are uniform in $j$.

**Lemma D.** At a constant level the mean of the thinned cost of a block is $a_N(\rho)\sqrt\tau h(x)$ up to a small factor. $a_N(\rho)$ depends on $N$ and $\rho$ only, not on $s$ or $j$.

**Lemma E.** Outside a rare event the fine contacts of $W-u$ and the coarse contacts of $W-v_u$ are close in the Hausdorff distance in every block. *Idea.* After the first cell near the level the walk starts afresh and soon takes values on both sides at coarse points.

(4.1) bounds the mean number of visited blocks by a constant that does not depend on $N$ or $R$.

**Lemma F.** For each $\varepsilon>0$ there are $N,R,\rho_0,p_0,s_0$ such that for $1/\rho$ a multiple of $p_0$, $\rho\le\rho_0$, $s\le s_0$ and every $j$, outside an event whose probability tends to $0$ as $\ell\to\infty$, for all curves
$$\bigl|\sigma^{-5/2}M_s(Z(u))-a_N(\rho)\,T_\tau(u)\bigr|\le\varepsilon\ell,\qquad\tau=RN\sigma .$$

## 5. The end of the proof

**Lemma G.** For $\varepsilon>0$ and $Q\ge2$ there is $s_0$ such that for $s\le s_0$, $s=n^3s'$, $n=q4^k$ with $Q\le q\le4Q$: $A(s)\le(1+n^{-5/2})A(s')+\varepsilon$.

*Idea.* Take the mesh $d=\rho\sigma'$, so $j=1$ for $s'$ and $j=n$ for $s$. Then both prices have exactly the same constant $a_N(\rho)$. It need not have a limit for $\rho\to0$ or $N\to\infty$, and no comparison of two meshes is needed. By Lemma C $T_\tau$ and $T_{\tau'}$ are close, so $\sigma^{-5/2}M_s(Z')\le\sigma'^{-5/2}M_{s'}(Z')+\varepsilon\ell$. Insert this into A2 and A3. The optimum $\pi'$ disappears from the bounds, so no measurable choice is needed.

*All pairs of prices.* For $s'<s$ with a large ratio some $n=q4^k$ is within a factor $1+\frac1Q$ of $(s/s')^{1/3}$, and $P$ is increasing. So $\limsup_0A\le(1+\frac1Q)^{5/2}(\liminf_0A+\varepsilon)$. $A$ is bounded by `priceP_order`, so it converges. The limit is positive by `PriceLaw.pos`. $\square$

*Order of the limits:* $\ell\to\infty$, then $\rho\to0$ for fixed $s,s'$, then $s'\to0$, then $s\to0$, then $Q\to\infty$ and $\varepsilon\to0$.

## 6. The Lean files

About 8400 lines in `oracle/lean/PriceLimit`. All lengths are numbers of cells. Bad events are measurable sets defined before the curves are quantified. `Sure Q` means: for each $\varepsilon$ there is $D$ such that for all large multiples $m$ of $D$, $Q$ holds outside a measurable set of probability at most $\varepsilon$.

| Statement | Name | File |
|---|---|---|
| A1, A2, A3 | `exists_sep`, `lemA2`, `lemA3` | `Sandwich` |
| A4, A5 | `mrg_blocks`, `mrg_stable` | `CutBlocks`, `Stable` |
| (1.1), (1.2) | `hat_walk`, `count_le` | `Walk`, `Hat` |
| B1, B2, B3, B | `one_list`, `lists_le`, `wild_le`, `lemB` | `OneList`, `Wild`, `OneScale` |
| C | `lemC` | `Chain` |
| D, E, (4.1) | `lemD`, `lemE`, `lemV` | `MeanContactD`, `Constant`, `VisitMean` |
| F | `lemF` | `AllCurves` |
| G, the limit, Theorem P | `lemG_of`, `priceLaw_of`, `exists_priceLaw` | `Limit`, `Main`, `Law` |
