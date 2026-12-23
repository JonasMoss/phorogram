# Best placement: state of the work (Lean part done)

**Status.** "Existence and uniqueness" in [placement.md](../placement.md), section 1, is proved in Lean without a hypothesis on $\varphi$. Files `GridGeneral/Best*.lean`, not yet imported in `GridGeneral.lean`. Notation: $\varphi(r)=$ `phi r` $=$ `gridC 1 1 (1/r)`, $\theta=(f'^2/f)^{1/3}$, $C=$ `sharpC`.

**Main theorem** (`best_placement`, BestMain). Let $f\in H^1[0,1]$ be a density that is not uniform, $l>0$, and let $R(t)$ be any minimizer of $t\varphi(r)+r$. There is $\mu>0$ such that $\rho^*=\theta R(f/\mu)/l$ is a placement of finite cost, no placement costs less, every placement of the same cost equals $\rho^*$ almost everywhere, and the cost is the infimum over all `Placement s c`, $c>0$.

**Files.**
* BestPhi: scaling bounds, continuity of $\varphi$, $\varphi(r')\le2\varphi(r)$ for $r'\ge r$, $\frac1{12r^2}\le\varphi(r)\le r+\frac1{12r^2}$, $\inf\varphi=C$.
* BestMin: minimizers exist, are monotone in $t$, at most $\frac{25}{12}(t^{1/3}+t)$, unbounded if $\varphi>C$, unique off a countable set.
* BestBudget: $f'=0$ a.e. on countably many level sets; the budget is continuous in $\mu$ and takes every value $l>0$.
* BestPlace: cost in $[0,\infty]$, infinite at $\rho=0$ if $ff'\ne0$; existence and uniqueness with $\varphi>C$ as a hypothesis (`exists_best_place`).
* BestInf: mixtures with a uniform share, majorant 4 times the cost; the infimum (`placement_glb`).
* BestSplit, BestStrict: law of the halved cells, one cut per bin, $\varphi(2r)<\varphi(r)$ (`phi_double`), $\varphi>C$ (`sharpC_lt_phi`). This is Theorem 1 of [mesh-excess.md](../mesh-excess.md) without its explicit constant.

**Not covered.** The minimum is over the limit functional `placeRisk`. The limit theorem for the risk is proved only for $\rho\ge c>0$, so it is not shown that the risk at $\rho^*$ itself converges to this value. For uniform $f$ every placement has cost 0, so there is no uniqueness. Uniqueness of $\mu$ is not claimed.
