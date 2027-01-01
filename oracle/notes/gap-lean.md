# The gap between the least and the greatest number of bins, for tame densities

**Status.** Everything here is proved in Lean, in `oracle/lean/TameBins/Gap*.lean`, with the standard axioms. This note has the statements and the idea of each proof. An earlier written proof is [count-gap.md](count-gap.md). The case of smooth positive densities on $[0,1]$, with stronger bounds, is [gap-smooth.md](gap-smooth.md) = [GS]. No human has read this.

## 1. The theorem

$f$ is a density on the line, $D$ a closed interval that contains the support. $m^-\le m^+$ are the least and the greatest number of occupied bins of the best histograms of $n$ observations. $f$ is in the class `Shape`: off finitely many points it is zero, constant, or *curved*, that is $C^2$ with $f'\ne0$ and convex or concave. A *piece* is an interval on which $f$ is positive and curved.

An end of a piece is *critical* if it is infinite or a pole and $t|f'|/f\to1$ there, with $t=|x|$ or the distance to the pole. `GapEnds` asks that at each end either $\sqrt{|f'|}$ is integrable, or $f$ is analytic near the end with $x^2\psi''/\psi\to0$ and $\psi''$ of one sign, where $\psi=xf$.

> **Theorem** (`Last.gapLaw`; `gapLaw_tame` for densities definable in an o-minimal structure whose definable functions are analytic off finitely many points). Let $J_1,\dots,J_K$ be the flat intervals of $f$ and $p_k=P(J_k)$. Then
> $$\Bigl(\frac{m^--\mathbb Em^-}{\sqrt n},\ \frac{m^+-m^-}{\sqrt n}\Bigr)\Rightarrow\Bigl(\sigma G,\ \sum_k\sqrt{p_k}\,R_k\Bigr),$$
> with $G$ normal, $R_k$ standard Rayleigh, all independent, and with convergence of second moments. If there are no flat intervals, $(m^+-m^-)/\sqrt n\to0$ in probability and in $L^2$ (`smallGap_all`).

**Not known:** densities that are not analytic at a critical end where $\sqrt{|f'|}$ is not integrable.

**Examples.** The tail and the pole $1/(x\log^2x)$ (`logSq_smallGap`, `logPole_smallGap`). For $1/(x\log^px)$ the function $\sqrt{|f'|}$ is integrable at infinity exactly for $p>2$.

**Rigidity alone is not enough.** The rigidity lemma compares two best histograms between *shared* knots. Fixed windows leave out a region of small probability, but with about $n^{2/3}$ bins, which is more than $\sqrt n$. A variance bound for the counts there bounds $m^\pm-\mathbb Em^\pm$ and says nothing on $\mathbb E(m^+-m^-)$. So shared knots are needed at distances from the ends of the pieces that tend to 0.

## 2. Reduction to a statement in probability

Let $M_k$ be the greatest count of the problem on $J_k$ alone. `GapRest` says that $(m^+-m^--\sum_kM_k)/\sqrt n\to0$ in probability. With the normal limit ([normal-limit.md](normal-limit.md)) it implies the theorem (`gapLaw_of_rest`).

* The normal limit includes second moments. So the squares of the centred counts are uniformly integrable, and then those of $(m^+-m^-)/\sqrt n$ too. So the gap itself needs no moment bound.
* $m^-$ is a sum of counts of windows, up to a small variance, and the windows are disjoint from the flat intervals. So the two limits are independent (`least_joint`). The limit of $M_k$ is `flat_limit`, see [flat-rayleigh.md](flat-rayleigh.md).

## 3. Best histograms on the line, and shared knots

A *core* is a list of knots $(t,i)$ with $N(t)\le i\le N(t+)$. The first and the last bin may be infinite, with loss 0. The best cores have exactly the contents of the best histograms (`exists_core`, `IsBest.mem_best`).

**Theorem 4** (`common_knots`). For every density, almost surely: if a best core has an inner knot with a force that is not zero, where $f$ is continuous, then all best cores have it.

*Idea.* The knot sits at an observation $X_i$. If $X_i$ moves one way, the least loss $V$ falls strictly. If another best core does not have the knot, $V$ does not rise when $X_i$ moves the other way. This happens for countably many values of $X_i$ only.

## 4. Agreement between two shared knots

**Theorem 5** (`agree`). There is $c>0$ such that almost surely all best cores with the knots $p,q$ in a piece agree between them, if $|f(x)-f(y)|\le cf(y)$ on $[p,q]$ and there are at least $\frac34nP[p,q]$ observations between them.

*Idea.* Cut at the knots with a force, which are shared. Between them apply the rigidity lemma, Lemma B of [GS]. The sign of $f''$ replaces all bounds for $f''$: $|\int_e^xf''|\le|f'(x)|$ if $e$ is the end with the least $|f'|$. Chains of shared knots may be joined, so the total variation of $f$ does not matter.

## 5. Compact windows

**Theorem 6** (`shared_likely`, `agree_window`). Let $(a,b)$ be a piece and $a<u<w<b$. With probability $\to1$ all best cores share a knot in $(u,w)$ and have the same knots in $[u,w]$.

*Idea.* (1) A cut in the sense of [clt-lean.md](clt-lean.md) is a shared knot, once each best core has a knot on both sides of it (`cut_shared`). (2) Each best core has a knot in a fixed interval, because $f$ is not constant there and a split gains a fixed amount (`knot_inside`). (3) Cuts exist with probability $1-Ce^{-cn^{1/6}}$ (`cuts_likely`).

## 6. Short arms at ends that are not critical

$b_I(s)$ is the number of occupied bins of $s$ between knots in $I$. A *zone* $Z$ is an interval of a piece where $f$ and $f'$ change by bounded factors, $K$ is its length in local units and $\nu$ the number of observations per unit.

**Theorem 8** (`zone_agree`). For two best cores $|b_Z(s)-b_Z(s')|\le E$ with $\mathbb EE^2\le C\nu K^{1/4}L'$, where $L'$ is a logarithm, or a constant for best cores without long bins. *Idea.* Shared knots exist at distance $K^{1/8}$ units from both ends of $Z$ and at finitely many places between them. By Theorem 5 only the two end parts can differ.

**Theorem 9** (`armAgree_of`). In a thin arm with the number $\Lambda$ the same holds with $\mathbb EE^2\le(C\Lambda)^2n$. *Idea.* Divide the arm into cells. In each, either all best cores have few bins, or Theorem 8 applies. Add the errors in $L^2$.

## 7. The sum

If short arms have a small difference at each curved end, then `GapRest` holds (`gap_of_arms`). *Idea.* Windows agree by Theorem 6. On a flat interval each best core has at most $M_k+o(\sqrt n)$ bins, can be changed to one with at least $M_k-o(\sqrt n)$ bins, and can be changed to one with one bin (`flat_compare`). So the core with $m^-$ bins has $O(1)$ bins there.

## 8. Critical ends with integrable $\sqrt{|f'|}$

Each dyadic shell $[T,2T]$ is one zone. There the difference of two best cores is at most a variable with $L^2$ norm $B\sqrt{\lambda(T)}$, $\lambda=nTf(T)$ (`shell`). The factor $L'$ is a constant here, since $f$ is monotone on the whole arm and best cores have knots on both sides (`noLong_sided`, `sided_likely`). The sum over the shells is $\sqrt n\sum_j\sqrt{2^jf(2^j)}$, and it is at most $C\sqrt n\int\sqrt{|f'|}$ (`sameIn_deep`, `gapLaw_root`).

If $\sqrt{|f'|}$ is not integrable, there are too many shells. For $1/(x\log^px)$, $p<2$, there are about $n^{1/p}$ shells with a bounded number of observations. There one needs exact agreement.

## 9. Critical ends with an analytic density

The files are `GapLast*.lean` and `GapBase*.lean`. Let $t$ be the distance to the end, $Z$ a neighbourhood of the end and $\psi(x)=xf(x)$. The idea: *two best histograms with two common knots at observations of $Z$ are almost surely equal between them*, because different lists of contents have different least losses. So one common knot at the base of the arm and one near the tip suffice.

**Lemma E1** (`nearEnd`). Near the end $f'<0<f''$ and $\psi\to0$. For a tail $\psi'\le0$ and $0\le x^2\psi''\le\epsilon\psi$. For a pole $\psi'\ge0\ge\psi''$. *Idea.* Otherwise $\int\psi/x$ diverges or $f$ is bounded.

**One bin.** With $n^2$ times the loss and $nf$ written as $f$, a bin $[a,b)$ with $c$ observations has the loss $c^2/h-2c\bar f$, and the height $H=c/h$. Its energies are $E_l=H^2-2H\bar f+2Hf(a)$ and $E_r=H^2-2H\bar f+2Hf(b)$. A list is *stationary* if neighbouring energies agree.

**Lemma E2.** For fixed $c$ and $b$, $E_r$ increases in $a$ to $\infty$. So $E_r$ determines $a$.

**Lemmas E3 and E4** (`Bin.step`). Let the right end $(x,E)$ of a bin move with $\dot x>0$ and put $s=x^2\dot E/\dot x+2xE$. If $s\ge\Phi(x,E)$ at the right end, then the left end moves in the same direction and $s\ge\Phi$ there. Here $\Phi=0$ for poles and $\Phi=\frac1{16}xE-\psi(x)\sqrt E$ for tails. *Idea.* $s$ is the derivative of $x^2E$, so this is a convexity in the coordinate $1/x$. The recursion for $s$ is explicit, and the claim is an inequality for one bin. This is the central estimate.

**Lemma E5.** So all knots of a stationary chain from a fixed $b$ increase strictly with the energy at $b$.

**Lemma E6** (`chainLeast`). For $a<b$ in $Z$ and contents $c$ there is exactly one stationary list. It alone has the least loss $L_c(a,b)$, and $L_c$ is analytic. *In Lean* by induction on the contents: the derivative of the loss in the first inner knot crosses zero only once, upwards.

**Lemma E7.** With $C=\sum c_i$, $h=b-a$, $H_0=C/h$ and $v_i=h_i-c_ih/C$, the loss of a list is
$$\frac{C^2}h-2C\bar f-\sum_ih_i(\bar f_i-\bar f)^2+\sum_i\Bigl(\frac{H_0v_i}{\sqrt{h_i}}+\sqrt{h_i}(\bar f_i-\bar f)\Bigr)^2 .$$

**Lemma E8** (`Prim.second`). As $x$ goes to the end, with fixed $l$, $x\,L_c(lx,x)$ has an expansion whose first two terms depend on $C$ only, and the term of order $\psi(x)^2$ contains
$$G_c(u)=\sum_i\frac1{c_i}\ln^2\frac{u+s_i}{u+s_{i-1}},\qquad s_i=c_1+\dots+c_i,\quad u=\frac{lC}{1-l}.$$

**Lemma E9 and Theorem E10** (`chainDiffer`). $G_c$ determines $c$: let $u\to0$, read off $c_1$, and use induction. So $L_c=L_{c'}$ only for $c=c'$. It is necessary to use the end: for constant $f$, $L_c$ depends only on $C$.

**Theorem E11** (`sureAgree_of`). Almost surely two best histograms with two common knots at observations of $Z$, and with occupied bins between them, agree there. *Idea.* Each part between knots at observations is a stationary list. If the two lists differ first at some step, moving one observation changes the difference of the losses, which is analytic and not zero. So its zeros are isolated. A set that each point leaves at once in a coordinate direction is a null set (`null_right`). So no Fubini and no analytic functions of several variables are needed.

**Lemma E12** (`NoEmpty`). An occupied bin in $Z$ has no empty neighbour on the side of 0.

**Theorem E13** (`tipKnot`). With probability at least $1-\delta$ all best histograms share two knots at observations with at most $\delta\sqrt n$ observations beyond the first. *Idea.* Near the tip $\psi\le\epsilon\int f$, so cells with a large constant number of expected observations are sparse. In a good sparse cell one lonely observation is a knot of all best lists (`Edge.sparseKnot`, see [sparse-lean.md](sparse-lean.md)). A pole also needs a knot next to it (`Guard.knot`): a bin that covers the pole can be cut with a gain.

**Theorem E14** (`BaseKnot`). With probability $\to1$ some observation in a given part of a piece is a knot of all best histograms. *Idea.* If no knot in a window had a force, the energies would be equal, and the centred counting process would be linear along the knots up to $O(n^{2/5})$. Its second difference is of order $\sqrt n$ by the central limit theorem.

**Checks made.** The recursion for $s$ against difference quotients, the claims of Lemma E4 on 5000 bins for $1/(x\log^Ax)$ with $A$ from 1.05 to 5, and Lemma E8 for five lists: no disagreement.
