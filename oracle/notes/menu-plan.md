# Menus of allowed knots: plan from paper to Lean

A **menu** is a set of allowed knots, fixed before the sample is seen. The histogram is the best one with edges in the menu, for the true $f$. Its smallest loss is $L_n(\lambda,\rho)$ for the menu with $G=\lfloor\lambda n^{1/3}\rfloor$ cells and density $\rho$. Notation: $T=n^{1/3}$, $\theta=(f'^2/f)^{1/3}$, $O=C\int(f|f'|)^{2/3}$, $J=\int f^{1/3}|f'|^{2/3}$, $\rho_s=f^{1/3}|f'|^{2/3}/J$ (the score weight) and
$$R(\lambda,\rho)=\int_0^1(f|f'|)^{2/3}\varphi(\lambda\rho/\theta).$$
Throughout $f\in H^1[0,1]$ is a density that is not uniform.

## The picture

| Menu | Loss | Best placement |
|---|---|---|
| $G\ll T$ | $\frac1{12G^2}\int f'^2/\rho^2$ to first order | $\rho\propto|f'|^{2/3}$ |
| $G=\lambda T$ | $n^{-2/3}R(\lambda,\rho)$ | exists, is unique, depends on $\lambda$ |
| $\lambda$ large | $n^{-2/3}(O+\text{order }\lambda^{-1/2})$ | $\rho_s\propto f^{1/3}|f'|^{2/3}$, if (H) holds |
| $G\gg T$ | $n^{-2/3}O$ | none to first order |

(H) is the assumption $\sqrt r(\varphi(r)-C)\to c$ for some $c>0$. It is now proved in Lean (`phi_limit` in `oracle/lean/PhiFinite/LawFinal.lean`).

## Work packages

| # | Statement | Paper | Lean |
|---|---|---|---|
| M1 | $G\gg T$: every menu without long gaps reaches $O$ | [yes](any-knots.md) | **yes** (`any_knots_sharp`) |
| M2 | $G=\lambda T$: the limit $R(\lambda,\rho)>O$, the best $\rho$ exists and is unique | [yes](placement.md) | **yes** (`placed_critical_risk`, `best_placement`, `sharpC_lt_phi`) |
| M3 | $G\to\infty$, $G\ll T$: $G^2\,\mathbb EL\to\frac1{12}\int f'^2/\rho^2$, with minimum at $\rho\propto|f'|^{2/3}$ | [yes](next-plan.md), section A | **yes** (`few_menu`, `few_knots`) |
| M4 | (H) implies: $\liminf\sqrt\lambda[R(\lambda,\rho_\lambda)-O]\ge cJ^{3/2}$ for every choice $\rho_\lambda$. It is attained by $(1-\lambda^{-1/2})\rho_s+\lambda^{-1/2}$. Every other fixed $\rho$ is strictly worse | [yes](score-knots.md), the last claim, Theorem 11(c), has no second reader | **yes**, no assumption (`menu_score_lower`, `menu_score_attains`, `menu_score_unique` in [LawFinal](../lean/PhiFinite/LawFinal.lean)) |
| M5 | $c_1r^{-1/2}\le\varphi(r)-C\le c_2r^{-1/2}$ for $r\ge1$ | [yes](mesh-excess.md), refereed | **yes** (`mesh_excess_order`) |
| M6 | The least of $R(\lambda,\rho)-O$ over $\rho$ has order $\lambda^{-1/2}$, and $\rho_s$ (mixed as in M4) has this order. No assumption | follows from M5 | **yes**, no assumption (`menu_order`) |
| M7 | The lower bound in M6 for every menu of at most $\lambda T$ knots, also without a density | [yes](score-knots.md), refereed | **yes** (`menu_lower`), uniformly over all menus fixed in advance |
| M7b | The *constant* in M4 for every menu of at most $\lambda T$ knots, also without a density. So $\rho_s$ is asymptotically best among all fixed menus | [yes](uneven-menus.md), [refereed](../reviews/uneven-menus-referee.md) | **yes** ([`menu_sharp`](../lean/MenuSharp/Main.lean)) |
| M8 | The menu computed from the same sample has the limit of the menu computed from $f$ | [yes](score-knots.md), refereed | **done** (`sample_menu`, `sample_menu_order` in [SampleMenu](../lean/SampleMenu.lean)) |
| M9 | (H) itself, with $c=2\gamma\beta$ as in the last section | [proof](limit-constants.md), [refereed](../reviews/limit-constants-referee.md) by a second agent; a [second proof](phi-law-finite.md) with finite chains | **yes**, the limit exists and is positive (`phi_limit`, `lawC_pos`). Also $c=2\gamma\beta$ (`lawC_eq_zeta` in [ConstZeta](../lean/PhiFinite/ConstZeta.lean)), with $\beta$ defined through a penalty on short bins that tends to zero last |
| M10 | A rate for $G\gg T$: $n^{2/3}\,\mathbb E(L_{\text{menu}}-L_*)$ has order $(G/T)^{-1/2}$ for $T\le G\le n$. Unscaled $\mathbb E(L_{\text{menu}}-L_*)\asymp(nG)^{-1/2}$. The lower bound holds for every menu fixed in advance, the upper bound for every menu without gaps longer than $\frac1G$ | [yes](many-knots-rate.md), refereed | lower bound for every menu, [`menu_excess`](../lean/MenuOrder/Main.lean). Both bounds for equal grids, [`grid_order`](../lean/MenuOrder/Upper.lean). The upper bound for other menus is **Paper** |

"Refereed" means read by a second agent. No human has read these proofs.

**Order.** M4 first. It takes (H) as a hypothesis and is only analysis: Hölder, Fatou, dominated convergence. M3 is independent and short. M5 is the main piece, and M6 is then a short consequence. The upper half of M5 (section 4.4 of the note) is the hardest part. M8 is independent of M5. M7 comes after M5 and needs a version for uneven spacing.

M10 is what a statement about $G=n^{2/3}$ needs: M4 to M6 let $n\to\infty$ before $\lambda\to\infty$. It gives the order, not the constant.

## A candidate for the constant in (H)

*Heuristic, not a proof.* Let $\kappa_i$ be the jumps of the slope at the knots of the free optimum. Moving the knot $k_i$ to $k_i+t$ costs about $2|\kappa_i|Z_i(t)$ with $Z_i\ge0$ and $Z_i(0)=0$. Near the knot $Z_i$ should look like a two-sided Bessel process of dimension 3. On a mesh of width $1/r$ with a random phase its least value has mean $\gamma r^{-1/2}$. This $\gamma$ should be the constant $-\zeta(\frac12)/\sqrt{2\pi}\approx0.5826$ known from the discrete monitoring of Brownian motion (quoted from memory, to be checked against Asmussen, Glynn and Pitman 1995). A direct simulation, cut off after 100 steps, gives $0.589$. The candidate is
$$c=2\gamma\beta,\qquad\beta=\text{sum of }|\kappa_i|\text{ per unit length, for free knots.}$$

*Test.* `oracle/sim/placement/kinks.cpp`. Here $\beta(r)$ is $\beta$ for the optimum on the mesh $\frac1r\mathbb Z$, and $c(r)=\dfrac{\varphi(r/2)-\varphi(r)}{(r/2)^{-1/2}-r^{-1/2}}$. Under (H) $c(r)\to c$.

| $r$ | $\beta(r)$ | $2\gamma\beta(r)$ | $c(r)$ |
|---|---|---|---|
| 16 | 0.294 | 0.342 | 0.285 |
| 64 | 0.269 | 0.313 | 0.241 |
| 256 | 0.246 | 0.287 | 0.215 |
| 1024 | 0.227 | 0.265 | 0.194 |

* Neither column has settled. Both fall by about a tenth when $r$ grows by a factor of 4. So the test neither confirms nor refutes the candidate or (H).
* M5 gives $\liminf\sqrt r(\varphi(r)-C)>0$, so $c(r)$ cannot tend to $0$.
* Fits with $c+ar^{-p}$, $0.1\le p\le0.3$, give $c$ anywhere from $0.01$ to $0.16$. The value $0.24$ quoted earlier for $c$ describes $r$ near $50$. It is not an estimate of the limit.
* Many small bins, whose number grows like $r^{1/5}$ in simulations, are a likely reason for the slow convergence.
* The estimate of $C$ is hardly affected. The same fits change it by less than $0.001$.

*What a proof of (H) needs.* (a) $\beta<\infty$ and convergence of $\beta(r)$, (b) the local limit of the path at a knot of the optimum, (c) small bins contribute nothing in the limit. The third is the least clear.
