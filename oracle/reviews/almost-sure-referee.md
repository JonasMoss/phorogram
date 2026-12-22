# Referee report on `count-almost-sure.md`

Notation as in that note. "Mean note" is [mean-constant.md](../notes/mean-constant.md), "compact note" is [compact-h1-counts.md](../notes/compact-h1-counts.md),
"draft" is [count-growth.tex](../note/count-growth.tex). I read the versions in the folder on 22 December.

## Verdict

| Part | Verdict |
|---|---|
| A1 upper bound | **Correct**, given the tube lemma |
| A2 lower bound | **Correct**, given §§2–3 of the compact note |
| B1 averages along one path | **Correct** |
| B2 estimates (C) and (D) | **Correct**, given Corollary 4 of the mean note and (2) of the compact note |
| B3 identification | **Correct**, given Theorem 3 of the mean note. One coupling step should be written (issue 1) |
| B4 from jumps to bins | **Correct** |

I found no fatal error and no gap that needs a new idea. All issues are minor.

**What Part B still depends on.** Compact note §2, and from the mean note Corollary 4 (§3), Lemma 5 and Theorem 3 (§§4–5), and
$\omega(r)\to\kappa$ (§7). Theorem 2, Proposition 6 and Corollary 7 enter only through that last limit.
Otherwise Part B reproves their content for one fixed sample path. It could even avoid them: for $f_0=1/(\alpha+x)$, (C) and B3
give $|T^{-2}S_D-|D|\,\omega(a)|\le Ca^{1/14}+o(1)$ for every $a$, which forces $\omega(a)$ to converge.

## Issues

| # | Where | Severity |
|---|---|---|
| 1 | B3, "every such limit gives the same centered residual law" | minor, one step missing |
| 2 | A1, spans shorter than one | minor, a moment not mentioned |
| 3 | B4, uniform integrability in the last paragraph | minor, one line missing |
| 4 | Introduction and B2, "assumed to have all-fixed-moment bounds" | minor, can be strengthened |
| 5 | B, dependence of the null set on $\eta_n$ | minor, the result is stronger than stated |
| 6 | B2, order of limits in (D) | wording |

**1. Same law for all limits.** Uniqueness holds for almost every $W$ at each fixed $\gamma$. The note applies it at the random value $\gamma(v)$.

*Repair.* Let $\mathcal N$ be the Borel null set of paths for $\gamma=1$. The scaling map $(\gamma,W)\mapsto\gamma^{1/3}W(\gamma^{-2/3}\,\cdot)$ is
continuous, so $\{(v,W):\text{the rescaled path lies in }\mathcal N\}$ is Borel. It is null by Fubini, because $v$ and $W$ are independent.
(For $\gamma<0$ use $-W$.) For two subsequential limits, couple them conditionally independently given $(v,W)$. Both curves
are ground states of the same path, so they agree. Hence $u_\infty$ is a function of $(v,W)$, the same for every subsequence.
This is the step already written under "Identification" in the mean note.

**2. Short spans.** A1 upgrades the window estimate but not the last case of the compact note, spans of length below one.

*Repair.* They are covered by pairs of unit cells. The maximum of $O(1+\lambda_J)$ observation counts has
twelfth-moment norm $O((1+\lambda_J)^{1/12})\le C\sqrt{\lambda_J}$ for $\lambda_J>4$.

**3. Uniform integrability.** "Follows from the moment bounds of A1" needs the cost of conditioning.

*Repair.* $\sup_Hm(H)\le Y$ and
$\mathbb E[(Y-\mathbb E_{\rm Pois}Y)_+^{12}\mid N=n]\le C\sqrt n\,n^6\ll n^8$. So $\sup_Hm(H)/n^{2/3}$ is bounded in $L^{12}$.
With (B) this gives **convergence in $L^1$ as well**, for every $f\in H^1([0,1])$. It deserves a sentence, since the $L^1$ theorem of the mean note
is only for piecewise $C^1$ densities with $\inf f>0$ and $f'\ne0$ a.e.

**4. Moment orders.** I checked the possible mismatch between fourth moments and all fixed moments. There is none.
The mean note uses only fourth moments in its Theorem 2, but its variables $Q,R$ in §3, hence in Corollary 4, are bounded in *every* $L^p$, uniformly in $\varepsilon$.
This is inherited from the draft, whose tube lemma states all fixed moments. B1 needs the twelfth moment of $K_b^4$,
so the 48th moment of $K_b$, before conditioning. No conditional moments are needed, because only events are transferred. So "assumed" can become "proved in §3 there".

**5. The null set.** The events in B1 and B2 involve only the sample and countably many deterministic objects. They need $\eta_n\le1$, not the sequence itself. So the
exceptional null set does not depend on $(\eta_n)$, and the proof gives, for $I>0$ and $I=0$ alike,
$$
\lim_{\eta\downarrow0}\ \limsup_n\ \sup_{L(H)<L_*+\eta n^{-3}}\bigl|n^{-2/3}m(H)-\kappa I\bigr|=0\qquad\text{a.s.}
$$
In particular $\eta_n\to0$ may depend on the data.

**6. Order in (D).** Fix $J$. Then $n\to\infty$, $i\to\infty$, $\delta\downarrow0$, and last $J\to\infty$. The tail beyond $J$ is at most $C_f2^{-J/4}$ for all $i$, because $S_{D_i}\le S_{F(V)}$.
The text has this order, but its first sentence ("first truncate") can be read otherwise. Say that the bound is
$$
C_f2^{-J/4}+\sum_{j\le J}2^{j/2}\Bigl[\frac{C_V|D_i|}{\delta}+\omega(\delta)\Bigr],\qquad \omega(\delta)\to0 .
$$

## Answers to the delicate questions

**A1. Independence although the fit is global.** Correct. For each terminal interval $J$ the envelope $Y_J$ is a supremum over *all* pairs of end knots in $J$ and all curves with the
stated energy bound. It is a function of the increments in $J$ alone. The fit enters only through one inequality: its loss between its first and last knot in $J$ is at most
that of one bin plus the tolerance. The tree of intervals is deterministic. Independence is used before conditioning only.

* Tolerance: $a_J/n=\lambda_J/(n^2|J|)>4n^{-2}\ge n^{-3}$.
* Exponents: $\frac1{12}=\frac1{16}+\frac1{48}$, and $48\cdot\frac{15}{16}=45$. The sums $\sum_i2^{-i/2+i/16}$ and $\sum_j2^{-j/2+j/12}$ converge.
* Twelfth centered moment: $C(\sum\lambda_J)^6\le Cn^6$ for the large cells, $C(n+n^6)$ for the small ones.
* $\sqrt n\,n^6/n^8=n^{-3/2}$ is summable. The threshold uses the Poisson mean, so no recentering is needed.

**A2.** The noise terms $(N_J-nP(J))^2/(n|J|)$ have bounded moments of each order, also where $f$ vanishes, since $n|J|\ge c$ and $nP(J)\le Cn|J|$. The failure probability is
$C\sqrt n\,T^6/T^{12}=Cn^{-3/2}$. For the blocks, a fixed success probability is enough, because the Chernoff bound is $e^{-cT/\log n}$ and $T\sqrt n\,n^{-cA}$ is summable for $cA>11/6$.
These are the only two places where §3 of the compact note uses "probability tending to one" for $n$-dependent events. The exclusion of wide bins follows deterministically from $L\to0$.

**B1.** Correct. The unit pieces depend on windows of length $2R+1$, so $O_R(1)$ colors suffice. Each deviation has probability
$O_\delta(\sqrt n\,T^{-6})=O(n^{-3/2})$. Only countably many test functions, integers $R$, sets $E$, depths, and rational $a,\beta,\delta$ occur. The conclusion is weak convergence of the *occupation law* along one path. So $v$ is
indeed the only randomness, and the later choice of a fit cannot affect the marginal law of $(v,W)$.

**B2.** The budget is $C_fT$ with a deterministic constant, eventually. Fourth-power sums hold at all $O(\log n)$ depths at once.

* The constant in the first part of (C) does not grow with the number of intervals. The leaves depend on $H$ but not on $D$. The errors of leaves inside $D$ are part of one sum over all leaves in the collar. Only roots meeting $\partial D$ are
  treated separately. At fixed depth they cost $T\cdot O(1)\cdot CT^{1/4}=o(T^2)$, because a maximum is at most the fourth root of the fourth-power sum.
* High-energy terminal leaves cost at most $C(T^3)^{1/4}(C_fT)^{3/4}=O(T^{3/2})$.
* (D) uses estimate (2) of the compact note correctly. The sets $TD_i\cap{}$leaf are deterministic, they may differ from leaf to leaf, and (2) is uniform over sets with the supremum
  outside the probability. Uniform integrability comes from $B_\varepsilon\le Q$. At fixed depth $\varepsilon=1/(T\sqrt b)\to0$.

**B3. Is almost-sure uniqueness enough for a fit chosen after seeing everything?** Yes, for three reasons.

1. On a fixed path, any subsequential limit of $(v,Z^\circ,u^\circ,K^\circ)$ has first two components $(v,W)$ with $W$ Brownian and independent of $v$, whatever the fits are.
2. The limit is a ground state of that $W$ by a comparison valid for **every** $v$ and $n$. A replacement between two knots gains at most $\eta_nn^{-2}\to0$ in $nL$. So no frequency or packing argument is needed.
3. Theorem 3 of the mean note says that for almost every $W$ there is at most one ground state, among *all* pairs $(K,u)$ with no measurability or adaptedness condition.

Further points checked:

* Differentiability only at points of $G$ suffices. The expansion is centered at $x_0=F^{-1}(v)\in G$ and holds uniformly on windows of size $O(1/T)$, also for $y\notin G$.
  Continuity of $f'$ relative to $G$ is used once, to get $\gamma(v_n)\to\gamma(v)$ in the representation.
* Without a knot, $u'=h-\gamma s+o(1)$ and the energy on length $R$ is at least $\gamma^2R^3/12+o(1)$. The mean energy is $C_{f,G}R$. So the probability is $O(R^{-2})$, and $K$ is unbounded in both directions.
* New cost of a bin: $f(x_0)[(\Delta W)^2/h+\gamma^2h^3/12]$. The power of $f$ is right.
* The argument that $W$ agrees with no absolutely continuous function on a set of positive measure is correct, and it holds for all such functions at once. It is simpler than the route in the mean note.
* A general sequence on a fixed path gives uniformity. Choose fits that nearly attain the supremum. No measurability in the sample is needed at this stage.
* Order of limits: $n\to\infty$, then $a\to0$ (and separately $\beta\to0$) for fixed $G$, then $G$ exhausts. Constants $C_{f,V}$ may blow up along the sequence of $G$. This does no harm, because the constant in (A) is absolute.

**B4.**

* *Upper bound.* Each bin inside $U_i$ is assigned **one** jump. That jump lies in $D$ or in $F(U_i)\setminus D$. A bin with one crossing in $G$ and one outside is therefore counted once and causes no problem.
* *Lower bound.* Only crossings at points of $G$ are counted, and no bin contains two robust ones. Crossings outside $G$ are ignored. The expansion at the first crossing controls **every** interior cut, although
  the cut itself may lie outside $G$.
* Gain: $|z|=\kappa'/n^2$, $a,b\ge\beta/(C_0n)$ and $|\Delta|\ge c_Gw$ give at least $c_{G,\beta}n^{-3}$, for both signs of $f'$.
* Flat parts and zeros of $f$ need no separate treatment, because (A) covers the complement of $U_i$.

## Remarks beyond the claims

These are observations of mine that nobody else has checked.

1. **The upper half needs much less precision.** It uses the tolerance only through $L(H)-L_*\le 4n^{-2}$ in A1 and $n(L(H)-L_*)\to0$ in B3. So
   $$\limsup_n\sup_{L(H)\le L_*+4n^{-2}}n^{-2/3}m(H)\le\kappa I\qquad\text{a.s.}$$
   Only the split argument in B4 needs $o(n^{-3})$. This is relevant for the tolerance track.
2. **Bounded variation instead of $H^1$.** Equal bins fail in A2 then: a bin containing a jump of $f$ costs $nL\asymp n^{2/3}\gg T$, so the energy budget is lost.
   A different comparator should repair this. Start from $\lceil T\rceil$ equal cells and bisect while $nwV_J^2>1$. At width $2^{-i}/T$ at most $C\,\mathrm{TV}(f)\,T2^{-i/2}$ cells are split, so $O(T)$ cells remain. Each
   has $nw\ge c_f$ and bias cost at most one, so $nL=O(T)$ with the same moment bounds. I see no other use of $H^1$ in Part B, but I did not go through the
   proof line by line for BV. This may help the general theorem.

## Verified and trusted

**Rederived.** All of A1, A2 and B1–B4. The subdivision and window estimate in §1 of the compact note, as far as A1 uses them. In the mean note: the jump identity, the cancellation of the $k$ terms and Corollary 4 from Proposition 3,
including two of its repairs (the tail $X<-1$, and $\varepsilon>2^{-14}$). Both are correct.

**Read for hypotheses, not refereed.** Lemma 5 and Theorem 3 of the mean note, which report B covers. The scaling facts and the definition of ground states match their use in B3.

**Taken on trust.** The tube and crossing lemmas of the draft with all fixed moments. Compact note §2, and the buffer and energy construction in its §3. Lemmas 1 and 2 of the mean note, which report A covers.

**Numerical checks** (short script, one thread).

* Density $1+0.6y+\frac12y^2\sin(|y|^{-3/2})$, normalized, with $y=x-\frac12$. Its derivative is unbounded near $y=0$. Over 20000 random bins containing $0$ and random cuts, the minimum of $\Delta/w$ was $0.209$, $0.281$, $0.302$ for
  $w=0.2,0.05,0.01$. The limit is $f'(x_0)/2=0.303$. This supports the split step in B4 without local monotonicity.
* Cost $nL$ of one bin for the same density with $h=2.3$, $\Delta Z=0.8$: $0.6337$, $0.6402$, $0.6419$ at $n=10^4,10^6,10^8$. The limit formula gives $0.6423$.
* $m\le S$: no violation in 4000 random partitions, with knots at observations, empty bins and a density with an interior zero.

## Suggested status

Part A: refereed, once the compact note is. Part B: refereed as a conditional theorem. When the compact note passes, the condition is only the mean note's §§3–5 and 7,
so Theorem A holds for every $f\in H^1([0,1])$, in $L^1$ and almost surely.
