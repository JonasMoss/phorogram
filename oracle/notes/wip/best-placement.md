# Best placement: state of the work (paused)

**Status.** Paper check of "Existence and uniqueness" in [placement.md](../placement.md), section 1. No Lean file `Best*.lean` exists yet. $\varphi(r)=$ `gridC 1 1 (1/r)`, $\theta=(f'^2/f)^{1/3}$, $C=$ `sharpC`.

**Verdict.** I read existence and uniqueness through and found no error, given $\varphi>C$. One side claim has a gap.
* *Gap.* "The limit of $(1-\varepsilon)\rho^*+\varepsilon$ is at most $(1-\varepsilon)^{-2}$ times the optimum" uses that $\varphi$ is nonincreasing. That is known only for integer refinements. Scaling the costs gives $\varphi(qr)\le q\varphi(r)$ and $\varphi(r/q)\le q^2\varphi(r)$ for $q\ge1$. With integer refinement, $\varphi(r')\le2\varphi(r)$ for $r'\ge r$.
* *Repair.* The infimum over `Placement` still equals the minimum: the cost at the mixture tends to the cost at $\rho^*$ pointwise, with majorant $\max(2,(1-\varepsilon)^{-2})$ times the cost at $\rho^*$. Drop the factor $(1-\varepsilon)^{-2}$ from the note.
* *Continuity of $\varphi$* needs a proof (an infimum of continuous functions is only upper semicontinuous). The two scaling bounds give it.
* *Checked:* $\varphi(r)\ge1/(12r^2)$, so minimizers exist. If $t_1<t_2$, every minimizer at $t_1$ is $\le$ every one at $t_2$. $R(t)\le\frac{25}{12}(t^{1/3}+t)$. $R(t)\to\infty$ uses $\inf\varphi=C$ and $\varphi>C$. $\theta f^{1/3}=|f'|^{2/3}$ and $\theta f=(f|f'|)^{2/3}$ are integrable.
* *Zeros:* $f'=0$ a.e. on $\{f=0\}$ and on each level set, so these points do not matter. On $\{f'=0\}$ the cost is $0$ and the price term forces $\rho=0$. The mass sits on $\{f'\ne0\}$, which has positive measure unless $f$ is uniform. For uniform $f$ every $\rho$ is optimal.

**$\varphi>C$, that is `gridC 1 1 d > sharpC`.** Not proved in Lean. Paper sketch, not checked by a second reader: $\varphi(2r)<\varphi(r)$.
1. Halve every cell. Given the coarse sums $g$, the half-cell differences are independent $N(0,1)$ variables. Allow each bin of $n$ cells one cut after its first half cell.
2. The bias falls by at least $d^3/16$. The noise rises by at most $2(h-S/(\sqrt2n))^2$, with $h$ the first half-cell variable and $S$ the coarse sum of the bin. So the mean gain $\Gamma_n(g)$ is positive, and bounded below for bounded $n$ and $g$.
3. With $A=d^3/12+1$ there is $\eta>0$ with $\Gamma_n+\eta(\mathrm{cost}_n+\sum g_l^2)\ge2(A+1)\eta n$ for all $n,g$: long bins and large $g$ by the second term, the rest by step 2.
4. Sum over the best coarse chain: `modelRisk 1 1 (d/2) (2m)` $\le$ `modelRisk 1 1 d m` $-(A+1)\eta m$. Divide by $md$, $m\to\infty$.

**Already in Lean** (`GridGeneral/`): `placed_critical_risk`, `placed_uniform` (PlacedLimit), `placed_weak_duality`, `placed_optimal` (PlacedDual), `placed_risk_indep` (PlacedSample), `score_placement` (PlacedWeight).

**Plan.** BestStrict (steps 1 to 4; needs the law of the halved cells from two independent copies of `gaussLaw`), BestPhi (bounds, continuity), BestMin ($R$: monotone, bound, limit), BestBudget (level sets, $B(\mu)$ continuous, takes the value $l$), BestPlace (cost in ENNReal, $+\infty$ at $\rho=0$ if $ff'\ne0$; targets 1 and 2). The minimum is over the limit functional. For $\rho$ not bounded below it is not known to be the limit of the risk.
