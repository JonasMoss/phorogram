# The gap theorem in Lean: what is proved and what is left

*By an AI agent. Status: sections 2 to 8.4 are proved in Lean, without `sorry` and without additional axioms, in `lean/TameBins/Gap*.lean`. They give the gap law for every density of the class for which $\sqrt{\lvert f'\rvert}$ is integrable at all critical ends, where critical means a pole or an infinite end of order exactly 1. So it holds for all densities without critical ends, and `named_gap` states it for the usual ones. `GapLaw` itself is **not** proved in Lean: at critical ends that satisfy only the second part of `GapEnds` one statement is left (`GapAnalytic`, sections 8.5 and 9).*

Notation as in [gap-smooth.md](gap-smooth.md) = [GS] and `lean/TameBins/Defs.lean`. $f$ is a density on the line, $D$ a closed interval, bounded or not, that contains the support. $n$ observations. $m^-\le m^+$ are the least and the greatest number of occupied bins of the best histograms. A **piece** is an open interval $(a,b)$ on which $f$ is $C^2$ and positive, $f'\ne0$, and $f$ is convex or concave (`Curved`). A density of the class `Shape` has finitely many pieces, zero intervals and flat intervals.

## 1. Summary

| Statement | Status | Lean |
| --- | --- | --- |
| `GapLaw` follows from `RestSmall` (needed for the normal limit anyway) and one statement in probability, `GapRest` | proved | `gapLaw_of_rest` in `GapMain` |
| Best histograms on the line as lists of knots, end bins may be infinite. They exist and have exactly the best contents | proved | `GapCore`, `GapExist` |
| Almost surely, knots with a force are shared, for every density | proved | `common_knots` in `GapKnots` |
| Between two shared knots in a piece all best histograms agree, if $f$ varies there by at most an absolute factor $1+c$ and the number of observations is at least 3/4 of the expected number | proved | `agree` in `GapCurved` |
| In a compact interval inside a piece, all best histograms have the same knots, with probability $\to1$ | proved | `agree_window` in `GapWindow` |
| In a zone and in a thin arm, the numbers of bins of any two best histograms differ by an error with a small second moment | proved | `zone_agree`, `zoneAgree` in `GapZoneMain`, `armAgree_of` in `GapArm` |
| `GapRest` for each density without critical ends | proved | `gapRest_plain` in `GapRestMain` |
| The gap law for each density without critical ends, with `limitVar`, and for the named densities | proved | `gapLaw_plain`, `named_gap` in `GapPlain` |
| Without flat intervals the gap is $o(\sqrt n)$ also in $L^2$ | proved | `SmallGap.second_moment` in `GapPlain` |
| `GapRest` for all densities follows from `GapCritical` | proved | `gapRest_of_critical` in `GapRestMain` |
| `GapLaw` follows from `Zone.ArmCritical` (normal limit at critical ends) and `GapCritical` | proved | `gapLaw_of_critical` in `GapRestMain` |
| `GapCritical` at critical ends where $\sqrt{\lvert f'\rvert}$ is integrable, and the gap law for all densities with only such critical ends | proved | `sameIn_deep`, `gapLaw_root` in `GapEdgeMain` |
| `GapLaw` follows from `GapAnalytic`, the critical ends that satisfy only the second part of `GapEnds` | proved | `gapLaw_of_analytic` in `GapEdgeMain` |
| `GapAnalytic` | written by others, section 8.5 | |

**So the gap in a compact window inside a piece is not only $o(\sqrt n)$. It is 0 with probability $\to1$.** The rest of the gap comes from short arms at the ends of the pieces, and from the flat intervals.

**The answer to the first question: rigidity alone does not give the gap theorem, not even without flat intervals.** The rigidity lemma compares two best histograms *between shared knots*. Where no shared knots are known, the lemmas give only the trivial bound: the number of bins there. Fixed windows leave out a region of small but fixed probability, and it has a number of bins of order $n^{2/3}$, which is more than $\sqrt n$. A variance bound for the counts in this region, as in `RestSmall`, does not help by itself: it bounds $m^+-\mathbb Em^+$ and $m^--\mathbb Em^-$, and says nothing on $\mathbb E(m^+-m^-)$. So shared knots are needed at distances from the ends of the pieces that tend to 0 with $n$. Section 6 finds them with the cuts of `Zone.zoneCuts`.

## 2. The reduction to one statement in probability

`NormalLimit` contains the convergence of the second moments of the centred counts $Y^\pm_n=(m^\pm-\mathbb Em^\pm)/\sqrt n$.

> **Lemma 1** (`converges_of_unif`, `converges_pair`, `gap_of_small`). Assume `NormalLimit`. If $(Y^-_n,(m^+-m^-)/\sqrt n)$ converges weakly, then also the means of all continuous functions of at most quadratic growth converge. In particular, if $f$ has no flat interval and $(m^+-m^-)/\sqrt n\to0$ in probability, then the conclusion of `GapLaw` holds for $f$.

*Proof.* If $Y_n\Rightarrow Y$ and $\mathbb EY_n^2\to\mathbb EY^2<\infty$, then $Y_n^2$ is uniformly integrable: $\mathbb E(Y_n^2-\min(Y_n^2,R))\to\mathbb E(Y^2-\min(Y^2,R))$, and this is small for large $R$. So $(Y^-_n)^2$ and $(Y^+_n)^2$ are uniformly integrable. Put $R_n=(m^+-m^-)/\sqrt n=Y_n^+-Y_n^-+c_n$ with $c_n=\mathbb ER_n$. $R_n$ converges weakly, so it is tight, and $Y_n^\pm$ are tight. So $c_n$ is bounded. So $R_n^2\le3((Y_n^+)^2+(Y_n^-)^2+c_n^2)$ is uniformly integrable. Weak convergence and uniform integrability of the squares give convergence of the means of functions of at most quadratic growth. For the second part, a pair whose second component tends to 0 in probability has the weak limit $(Y,0)$. $\square$

Now flat intervals $J_1,\dots,J_K$. Let $M_k$ be the greatest count of the problem on $J_k$ alone, with knots at both ends (`onFlat winHi f`).

> **`GapRest`.** For all $f$ of the class with `GapEnds`: $\bigl(m^+-m^--\sum_kM_k\bigr)/\sqrt n\to0$ in probability.

> **Theorem 2** (`gapLaw_of_rest`). `RestSmall` and `GapRest` imply `GapLaw`.

*Proof.* From other files: `Normal.window_normal` (normal limit of the counts in windows, also jointly with any bounded function of the data outside the windows), `FlatPiece.flat_limit` and `flat_prod` (the centred $M_k/\sqrt n$ converge jointly to independent centred Rayleigh variables, times $\sqrt{p_k}$).

By `RestSmall` $Y^-_n$ is, up to a variable of variance at most $\varepsilon$, a sum of centred counts of windows. The windows and the flat intervals are disjoint. So for the characteristic functions
$$\mathbb E e^{i(tY_n^-+\sum_ks_kM_k/\sqrt n)}-e^{-vqt^2/2}\,\mathbb Ee^{i\sum_ks_kM_k/\sqrt n}\to0,\qquad q=P(f'\ne0)$$
(`least_joint`). The windows are taken one after the other, the statistic of the others is a function of the data outside. With $\mathbb EM_k/\sqrt n\to\sqrt{\pi p_k/2}$ the pair $(Y_n^-,\sum_kM_k/\sqrt n)$ has the claimed limit. By `GapRest` the same holds with $m^+-m^-$ in place of $\sum_kM_k$. Now Lemma 1. $\square$

So `GapLaw` needs no moment bound and no normal limit for the gap itself.

## 3. Best histograms on the line, and shared knots

A *core* is a list of knots $(t,i)$, $t$ increasing in $D$, $i$ nondecreasing, $N(t)\le i\le N(t+)$, where $N(t)$ is the number of observations to the left of $t$. If $D$ is unbounded, the first and the last bin may be infinitely long. Their loss is 0. A *best core* has the least loss. The definition of best histograms in `Defs.lean` uses near fits.

> **Theorem 3** (`exists_core`, `IsBest.mem_best`). For $n>0$, the contents of the bins of the best cores are exactly the elements of `best f D X`.

*Proof.* Take histograms whose losses tend to the infimum, with the same contents (there are finitely many contents). Go from left to right. The two ends of a bin with observations have a subsequence that converges, or the bin becomes infinitely long. The length of a bin with observations does not tend to 0, since its loss $\frac{1}{h}\bigl(\delta^2-2\delta P\bigr)$, $\delta\ge\frac1n$ its proportion of the observations and $P$ its probability, would tend to $\infty$, and the other losses are bounded below. The loss of a bin is continuous in its ends, and tends to 0 if the length tends to $\infty$. $N(t)\le i\le N(t+)$ is a closed condition. So there is a limit, and it is a best core. In the other direction, an infinite bin is replaced by a long one. $\square$

> **Theorem 4** (`common_knots`). For every density and every interval $D$, almost surely: if a best core has an inner knot at a place where $f$ is continuous, and its force is not zero, then all best cores have this knot, with the same count.

*Proof.* This is Lemma A of [GS], whose proof does not use the shape of $f$. Let the least loss be $V(X)$. Suppose a best core $s$ has the knot $z$ with a negative force, and a best core $s'$ does not. The loss of $s$ falls if $z$ moves to the right, so $z$ sits at an observation $X_i$ that is counted on its right. Move $X_i$ to the right by a small $r$. $z$ can move too, so $V$ falls strictly. Move $X_i$ to the left by $r$. $s'$ is still a core with the same loss, because it has no knot at $X_i$, or one with the other count, which can stay. So $V$ does not rise. Fix the other observations, and let $E_\rho$ be the set of the values $x$ of $X_i$ with $V(x+r)<V(x)$ and $V(x-r)\le V(x)$ for $0<r<\rho$. If $x<y$ are in $E_\rho$ and $y-x<\rho$, then $V(y)<V(x)$ and $V(x)\le V(y)$, a contradiction. So $E_\rho$ is countable, and $\bigcup_kE_{1/k}$ has probability 0. A positive force is the same from the other side. $\square$

## 4. Agreement between two shared knots

> **Theorem 5** (`agree`). There is an absolute constant $c>0$ with the following property. Let $p,q$ be knots, with places $a<p<q<b$ in a piece $(a,b)$, such that $|f(x)-f(y)|\le c f(y)$ on $[p,q]$, and the number of observations between them is at least $\frac34nP[p,q]$. Then, almost surely, all best cores that have the knots $p$ and $q$ agree between them.

*Proof.* Let $\mathfrak m=\min_{[p,q]}f$. $f'$ and $f''$ keep their signs on a piece. So with $e$ the end where $|f'|$ is least, $\bigl|\int_e^xf''\bigr|\le|f'(x)|$, and the integral $I$ in Lemma B of [GS] (`Rigid.rigidity`) is at most $2|f(q)-f(p)|\le2c\,\mathfrak m$. This is where convexity is used, and it replaces all conditions on $f''$. Neighbouring bins of a best core have heights that differ by at most twice the difference of the means of $f$ on them, as in step 1 of [GS]. The means are monotone. So any two heights on $[p,q]$ differ by at most $2|f(q)-f(p)|\le2c\,\mathfrak m$. The mean height is at least $\frac34\mathfrak m$ by the hypothesis on the number of observations. So for $c\le\frac1{32}$ all heights are at least $\frac12\mathfrak m$ (`highBins`).

Take two best cores, and use induction on the number of their inner knots. The part of a best core between two of its knots is a best list between them (`isBest_part`). If some inner knot of one of them has a force, it is shared by Theorem 4. Split there. The agreement holds on both sides by induction, with the same $\mathfrak m$. If no inner knot has a force, Lemma B of [GS] applies. $\square$

**Chains.** If $p_0<\dots<p_k$ are shared knots and Theorem 5 applies to each neighbouring pair, then all best cores agree between $p_0$ and $p_k$. The total variation of $f$ does not matter.

## 5. Compact windows

> **Theorem 6** (`shared_likely`, `agree_window`). Let $(a,b)$ be a piece and $a<u<w<b$. With probability $\to1$: all best cores share a knot in $(u,w)$, and all best cores have the same knots in $[u,w]$.

There are three steps. The first two are deterministic.

**Step 1: a cut is a shared knot** (`cut_shared`). Let $lo<p_0<\tau<q_0<hi$ in a piece. Call $\tau$ a *cut* if for all $\alpha\in[lo,p_0]$ and $\beta\in[q_0,hi]$ every best list between the knots $(\alpha,N(\alpha))$ and $(\beta,N(\beta))$ contains the knot $(\tau,N(\tau))$. Let the hypotheses of Theorem 5 hold on $[lo,hi]$. Then each best core $s$ with a knot $p$ in $[lo,p_0)$ and a knot $q$ in $(q_0,hi)$ has the knot $\tau$.

*Proof.* The counts at $p$ and $q$ may be $N(p+)$, $N(q+)$. Choose $\alpha_k\downarrow p$ with $N(\alpha_k)$ equal to the count of $p$, or $\alpha_k=p$, and $\beta_k\downarrow q$ in the same way. The best list between $\alpha_k$ and $\beta_k$ exists and contains $\tau$. Its loss is at most that of $s$ between $p$ and $q$ with the end places changed, and this tends to the loss of $s$ there. The parts to the left and to the right of $\tau$ have limits (`seg_limit`, the proof of Theorem 3 without infinite bins). So there is a list from $p$ through $\tau$ to $q$ with a loss that is not larger than that of $s$. Put it into $s$. This is a best core $s'$ that contains $p,\tau,q$. By Theorem 5 $s$ and $s'$ agree between $p$ and $q$. So $s$ contains $\tau$. $\square$

**Step 2: knots in a window** (`knot_inside`). Let $\delta(l,r)$ be the error of the proportion of observations in $[l,r)$. Say that $v$ has the cost $\kappa$ if $\frac{\delta(l,v)^2}{v-l}+\frac{\delta(v,r)^2}{r-v}\le\kappa$ for all $l<v<r$. Let $u<m<w$ have the cost $\kappa$, and
$$3\kappa<g:=\frac{P[u,m]^2}{m-u}+\frac{P[m,w]^2}{w-m}-\frac{P[u,w]^2}{w-u}.$$
Then each best core has a knot in $[u,w]$.

*Proof.* If not, add the knots $u,m,w$ with their left counts. The loss of a bin is $(\delta^2-P^2)/h$. By the hypothesis the terms $\delta^2/h$ of the four new bins sum to at most $3\kappa$. If the old bin around $[u,w]$ is finite, $P^2/h$ of the old bin is at most the sum of these terms over the three parts at $u$ and $w$, by Cauchy and Schwarz, and so at most the sum over the four new bins minus $g$. If the old bin is infinite, its loss is 0, and the infinite new bins too, and $g$ is at most the sum of the two middle terms. So the loss falls by at least $g-3\kappa>0$. $\square$

$g>0$ if $f$ is strictly monotone and $m$ is the midpoint, because the two means differ (`gain_pos`).

**Step 3: probability.** `cut_cheap` in `NearCut` (from another agent) says that at a point of a piece the cost $\kappa n^{-2/3}$ has a probability $\to1$, for every $\kappa>0$. Here the constant cost $\kappa$ is enough. The same event at one point between $p_0$ and $q_0$ gives the number of observations in Theorem 5, for all $p<p_0$ and $q>q_0$ at once, since $|\delta(p,q)|\le2\sqrt{\kappa(hi-lo)}\le\frac14P[p_0,q_0]$ for small $\kappa$ (`count_of_cut`).

A cut exists with probability $1-Ce^{-cn^{1/6}}$ (`cuts_likely`). By `Normal.exists_unit` the window $[lo,hi]$ is, in other units, the half $[0,\frac12]$ of a continuous density $g$ on $[0,1]$ with smooth pieces and $g'\ne0$. Best lists in $[lo,hi]$ become marked minimizers for $g$ (`segMin`, `zoom_best`). For $g$ and Poisson data, a row of about $n^{1/3}$ blocks has a cut, up to the probability $Ce^{-cn^{1/6}}$ (`Rigid.exists_row`). The data in the window have the same law for $f$ and for $g$, and data outside $[0,\frac12]$ are added independently (`moved_couple`). A fixed sample size costs a factor $C\sqrt n$ (`Rigid.outer_transfer`).

*Proof of Theorem 6.* Choose a small $[lo,hi]\subset(u,w)$ on which $f$ varies by at most the factor in Theorem 5. By steps 2 and 3 every best core has a knot in a given interval to the left of the middle part of $[lo,hi]$, and one to the right of it. By step 3 there is a cut in the middle part. By step 1 it is shared. For the second statement, each point $x$ of $[u,w]$ has a neighbourhood where all best cores agree: take shared knots on both sides of $x$, and Theorem 5. Finitely many of these neighbourhoods cover $[u,w]$. $\square$

## 6. Arms at ends that are not critical

A shorter way than through [tame-cuts.md](tame-cuts.md). From other files, all proved in Lean:

* `Zone.zoneCuts`: cuts in a zone, uniformly over all zones. `Long.noLongBin`: every best core has a knot in a stretch, off an unlikely event. `Envelope.zoneEnvelope`: a bound for the number of bins with a second and a third moment.
* `Zone.Cell.division`, `Zone.Cell.cell_cases`: a thin arm as a union of cells. `Zone.armThin`: short arms at an end that is not critical are thin, with $\Lambda$ as small as we like.
* `FlatPiece.flat_compare`: the comparison on flat intervals, for section 7.

**Two best histograms are compared directly.** All of these statements hold for every best core, not only for those with the least or the greatest number of bins. So the counts $m^\pm(Z)$ of the problem on a zone are not needed for the gap, and neither is the comparison of best histograms with them (`Zone.ArmPlain`). The zones are the same for all best cores, because they depend only on $f$ and $n$.

For a core $s$ and an interval $I$ let $b_I(s)$ be the number of occupied bins between neighbouring knots that both lie in $I$ (`inside`).

### 6.1 A zone

A *zone* $Z=[a,b]$ has $\varphi/4\le f\le\varphi$ and a slope of one sign between $s$ and $8s$ (`IsZone`). Its unit is $\ell=(\varphi/(ns^2))^{1/3}$, and $K=(b-a)/\ell$ is its number of units. Put $\nu=n\varphi\ell$, $L=1+\log^+\frac1{\varphi\ell}$ and $H=K^{1/8}$. Then $s(b-a)\le\varphi$ gives $K^2\le\nu$.

Let $\mathcal P$ be a class of best cores, which may depend on the sample. We say that it has *no long bins* in the zone, with the factor $L'\ge1$, if for each $[\alpha,\alpha+g]\subset Z$ with $g\ge\ell$ all best cores in $\mathcal P$ have a knot in $(\alpha,\alpha+g)$, off an event of probability at most $L'e^{-c_1\sqrt{g/\ell}}$ (`NoLong`). By `noLongBin` the class of all best cores has this property with $L'=CL$ (`noLong_all`). Section 8 has a class for which $L'$ is a constant.

> **Lemma 7** (`block`). Let $c_1>0$. There are constants $c_0,C,c,K_0$ such that for all large $n$, all densities $f$, all zones in a piece with $P(Z)\le\frac12$ and $K\ge K_0$, and all classes $\mathcal P$ without long bins, with the factor $L'$: let $\ell\le g$, $[x,x+64g]\subset(a,b)$ and $2048\,sg\le c_0\varphi$. Off an event of probability at most $CL'e^{-c\sqrt{g/\ell}}$ all best cores in $\mathcal P$ share a knot in $(x+g,x+63g)$.

*Proof.* Every best core in $\mathcal P$ has a knot in $(x,x+g)$ and one in $(x+63g,x+64g)$. By `zoneCuts` there is a cut in $(x+g,x+63g)$. On $[x,x+64g]$ we have $|f(u)-f(v)|\le512sg\le\frac14c_0\varphi\le c_0f(v)$. So for small $c_0$ step 1 of section 5 makes the cut a shared knot, if there are enough observations. The middle part $[x+g,x+63g]$ has more than $\frac{15}{16}$ of the probability of $[x,x+64g]$. With $\mu$ its expected number of observations, it has at least $\frac45\mu$ observations off an event of probability $e^{-\mu/200}$ (`few_obs`, the exponential bound for binomial variables), and $\frac45\cdot\frac{15}{16}=\frac34$. Here $\mu\ge n\frac\varphi4\cdot62g\ge\nu g/\ell\ge\sqrt{g/\ell}$. $\square$

> **Theorem 8** (`zone_agree`). Let $c_1>0$. There are $C,K_0$ such that for all large $n$, all densities $f$, all $D$, all zones $Z$ in a piece with $P(Z)\le\frac12$ and $K\ge K_0$, and all classes $\mathcal P$ without long bins, with the factor $L'$, there is a variable $E$ with
> $$\mathbb EE^2\le C\,\nu K^{1/4}L'\quad\text{and almost surely}\quad|b_Z(s)-b_Z(s')|\le E\text{ for all best cores }s,s'\text{ in }\mathcal P.$$

For the class of all best cores this is `zoneAgree`, with $L'=CL$. Then the bound is the error of `Zone.zoneCompare`, `fuzz` times $n$.

*Proof.* Let $M$ be a large fixed number, and $g=H\ell/24$. Put $M+1$ places $x_0,\dots,x_M$ at equal distances $\Delta$, with $x_0=a+g$ and $x_M+64g=b-g$. As $K=H^8$, we have $\Delta\ge4000g$ if $K_0$ is large. $f$ varies on $[x_i,x_{i+1}+64g]$ by at most $8s(\Delta+64g)\le16\varphi/M$, so by at most the factor in Theorem 5 if $M$ is large.

Let $\mathcal B$ be the union of the $M+1$ events of Lemma 7 at the places $x_i$, and of the $M$ events that there are less than $\frac45$ of the expected observations in $[x_i+63g,x_{i+1}+g]$. So $P(\mathcal B)\le C_ML'e^{-c'\sqrt H}$. Off $\mathcal B$ all best cores in $\mathcal P$ share the knots $\tau_i\in(x_i+g,x_i+63g)$, $0\le i\le M$. The interval $[x_i+63g,x_{i+1}+g]$ has more than $\frac{15}{16}$ of the probability of $[x_i+g,x_{i+1}+63g]$, since $\Delta\ge4000g$. So Theorem 5 applies between $\tau_i$ and $\tau_{i+1}$. Hence they agree on $[\tau_0,\tau_M]$ and
$$|b_Z(s)-b_Z(s')|\le\max_{s}b_{[a,\tau_0]}(s)+\max_sb_{[\tau_M,b]}(s)\le Y_1+Y_2,$$
where $Y_1,Y_2$ are the envelopes of $[a,a+3H\ell]$ and $[b-3H\ell,b]$. On $\mathcal B$ the difference is at most the envelope $Y_0$ of $Z$. So $E=Y_1+Y_2+1_{\mathcal B}Y_0$. By `zoneEnvelope` $\mathbb EY_i^2\le C(1+12H)\cdot3H\nu\le C'\nu H^2$ for $i=1,2$, and $\lVert Y_0\rVert_3^2\le CK\cdot K\nu$. Hölder's inequality gives
$$\mathbb E1_{\mathcal B}Y_0^2\le\lVert Y_0\rVert_3^2\,P(\mathcal B)^{1/3}\le C\nu H^{16}L'\,e^{-c'\sqrt H/3}\le C''\nu L'.$$
As $H^2=K^{1/4}$, the sum is as claimed. $\square$

### 6.2 A thin arm

An arm is *thin* with the number $\Lambda$ if it lies in a piece except for its end, has at most half of the probability, and $\sum_j\lambda_j^{1/4}\le\Lambda$ over its dyadic shells, $\lambda_j\le1$ the length of the shell times the greatest value of $f$ (`Zone.Thin`).

> **Theorem 9** (`armAgree_of`). There is a constant $C$ such that for all large $n$, all densities and all thin arms $A$ there is a variable $E$ with $\mathbb EE^2\le(C\Lambda)^2n$ and almost surely $|b_A(s)-b_A(s')|\le E$ for all best cores $s,s'$.

*Proof.* `division` gives finitely many cells in $A$ with disjoint interiors. Off the cells there is only a set $V$, and the number of observations in $V$ has a second moment of at most $\Lambda^2n$. Each cell $c$ has a number $r_c$ with $\sum_cr_c\le C\Lambda\sqrt n$, and by `cell_cases` one of two cases holds.

* All best cores have few bins in the cell: $b_c(s)+2\cdot1\{c\text{ has an observation}\}\le E_c$ with $\lVert E_c\rVert_2\le Cr_c$. Then the same $E_c$ bounds the difference of two best cores, plus the indicator term.
* The cell is a zone with at least $K_0$ units. Then Theorem 8 gives $E'$ with $\lVert E'\rVert_2\le Cr_c$ (`fuzz_sq`), and $r_c\ge\frac12$ (`one_le_root`), so $E_c=E'+2$ is as in the first case.

Every occupied bin in $A$ has its first observation in $V$ or in the interior of a cell. At most two bins with first observation in the interior of a given cell do not lie in it, and none if the cell has no observation. So
$$b_A(s)\le N(V)+\sum_c\bigl(b_c(s)+2\cdot1\{c\text{ has an observation}\}\bigr)\le N(V)+\sum_c\bigl(b_c(s')+E_c\bigr)\le b_A(s')+N(V)+\sum_cE_c .$$
Exchange $s$ and $s'$, and add the errors with the triangle inequality in $L^2$. $\square$

With `armThin` and Chebyshev's inequality: at an end $e$ that is not critical, for every $\delta>0$, there are arbitrarily short arms $A$ with

$$\limsup_nP\bigl(|b_A(s)-b_A(s')|>\delta\sqrt n\text{ for some best cores }s,s'\bigr)\le\delta\tag{1}$$

(`sameArm`). The exceptional set need not be measurable, and $P$ is the outer probability.

## 7. `GapRest`

> **`GapCritical`.** Let $f$ be in the class with `GapEnds`. At each critical end at which $f$ is curved, (1) holds: for every $\delta>0$ there are arbitrarily short arms $A$ with (1).

> **Theorem 10** (`gap_of_arms`). Let $f$ be in the class, and let (1) hold at each end at which $f$ is curved. Then $\bigl(m^+-m^--\sum_kM_k\bigr)/\sqrt n\to0$ in probability.

**Corollary 11.** The conclusion of `GapRest` holds for each density in the class without critical ends (`gapRest_plain`). The condition `GapEnds` is not needed there. `GapCritical` implies `GapRest` (`gapRest_of_critical`). With Theorem 2 and the normal limit, which is proved for all densities of the class (`normalLimit`), this is the gap law for each density without critical ends (`gapLaw_plain`). The variance of $m^-$ is the same number `limitVar` as in the normal limit. The convergence includes the second moments, so without flat intervals $\mathbb E(m^+-m^-)^2/n\to0$ is a consequence and needs no other proof.

*Proof of Theorem 10.* Cut the line as for `RestSmall` (`Rest.Cuts`): each curved gap between special points becomes an arm, a window and an arm, and the other pieces are the closed flat intervals $\bar J_k$. The number of pieces does not depend on the lengths of the arms. Let $\eta>0$. Choose arms with (1) for $\delta=\eta$. By Theorem 6 all best cores have the same number of bins in each window, with probability $\to1$. `flat_compare` with Chebyshev's inequality gives, with probability at least $1-\eta$ for large $n$, for every best core $s$ and each $k$:

* (a) $b_{\bar J_k}(s)\le M_k+\eta\sqrt n$;
* (b) there is a best core $s'$ that contains $s$, with new knots only in the open interval $J_k$, and $b_{\bar J_k}(s')\ge M_k-\eta\sqrt n$;
* (c) there is a best core $s'$ with the same knots outside of $\bar J_k$ and $b_{\bar J_k}(s')\le1$.

Take a sample for which all this holds. Let $W(s)$ be the sum of $b_I(s)$ over the arms and windows $I$, and $F(s)$ that over the flat intervals. Then $|W(s)-W(s')|\le C\eta\sqrt n$ for all best cores, and the number of bins of $s$ is $W(s)+F(s)+O(1)$. $C$ and $O(1)$ depend on the number of pieces only. Let $s$ have $m^-$ bins and $t$ have $m^+$ bins.

*Upper bound.* By (a) $m^+-m^-\le W(t)-W(s)+F(t)+O(1)\le\sum_kM_k+C'\eta\sqrt n+O(1)$.

*Lower bound.* By (c), $b_{\bar J_k}(s)\le7$: otherwise the best core in (c) has less than $m^-$ bins, since the knots outside of $\bar J_k$ are the same and only a bounded number of bins meets an end of $\bar J_k$. So $F(s)=O(1)$. Apply (b) to $s$ for $k=1$, to the result for $k=2$, and so on. New knots in $J_k$ do not change the knots in the other $\bar J_i$. So there is a best core $s'$ with $F(s')\ge\sum_kM_k-C\eta\sqrt n$. It has at most $m^+$ bins. So $m^+-m^-\ge W(s')-W(s)+F(s')-O(1)\ge\sum_kM_k-C'\eta\sqrt n-O(1)$.

$\eta$ is as small as we like. $\square$

## 8. Critical ends

An end is *critical* if it is infinite or a pole, and $t|f'|/f\to1$ there, where $t$ is the distance to the pole, or $|x|$. This section proves (1) at the critical ends where $\sqrt{|f'|}$ is integrable. An older proof through cells and decoupled units of [tame-cuts.md](tame-cuts.md) is not needed any more. The proof here is for exactly $n$ observations. There is no comparison with Poisson samples.

From other files, all proved in Lean:

* `Edge.slowEnd`: in the coordinate $t$, on short arms, $f$ falls, and $t^{7/8}f$ falls and $t^{9/8}f$ rises (`Slow`). So $\lambda(t)=n\,t\,f(t)$ changes by at most the factor $2^{1/8}$ if $t$ is doubled, and each shell $[T,2T]$ is one zone with $\varphi=f(T)$ and $s=f(T)/(5T)$. Its number of units $K$ satisfies $\lambda(T)=25K^3$ (`Slow.zone`, `Edge.Dense.lam_eq`).
* `Long.tame` and `Edge.Dense.mid_gain`: Let $I$ be the arm, and $[\alpha,\beta]\subset I$ a stretch with $\beta-\alpha=g\ge\ell$. Off an event of probability at most $Ce^{-c(g/\ell)^3}$ a knot in the middle of $[\alpha,\beta]$ makes each bin cheaper that has both ends in $I$ and contains $[\alpha,\beta]$. It also makes an infinite last bin cheaper that starts in $I$ to the left of $\alpha$. The probability has no logarithm, because $f$ is monotone on the whole arm.
* `Edge.poleKnot` and `Edge.tipExists`: at a pole there is $i=i_n$ with $n\int_0^{2^i}f\le C\log^2n$, and off an event of probability at most $n^{-2}$ every best core has a knot in $[0,2^i]$. In a tail there is $i=i_n$ such that at most 4 observations are expected beyond $2^i$.

### 8.1 Best cores with knots on both sides

Fix an arm $A$ with the outer end $2^J$, and let $I$ be the arm with one more shell. $I\subset D$ by `Slow.subset`. A best core is *sided* for $[a,b]\subset I$ if it has a knot in $I$ to the left of $a$ (or at $a$), and either a knot in $I$ to the right of $b$ (or at $b$), or $I$ and $D$ go to $+\infty$ (`Sided`). We also ask that no observation is at 0.

> **Lemma 12** (`noLong_sided`). In each zone $[a,b]\subset I\cap(0,\infty)$ the sided best cores have no long bins, with a factor $L'$ that is an absolute constant.

*Proof.* Let $[\alpha,\beta]\subset[a,b]$ have length $g\ge\ell$, and let the event in `Long.tame` hold for it. Suppose that a sided best core has no knot in $(\alpha,\beta)$. Let $y$ be its last knot up to $\alpha$. It exists and lies in $I$, because there is a knot in $I$ to the left of $a$, and $I$ is an interval. If there is a knot at $\beta$ or beyond, let $q$ be the first one. It lies in $I$ too. So the bin $(y,q)$ has both ends in $I$ and contains $[\alpha,\beta]$, and one more knot in the middle makes the loss smaller, a contradiction. If there is no such knot, then $D$ is unbounded, the last bin is infinitely long and starts at $y\in I$, and one more knot makes the loss smaller too. (At a pole $y$ may be at $t=0$, where $f$ has no useful value. The gain is a continuous function of $y$, so it is not negative there, and there is room in the inequality. This needs that no observation is at 0.) With $e^{-c(g/\ell)^3}\le e^{-c\sqrt{g/\ell}}$ the claim follows. $\square$

> **Lemma 13** (`sided_likely`). With probability $\to1$ all best cores are sided for all shells between $2^i$ and $2^J$, $i=i_n$ as above.

*Proof.* The additional shell of $I$ is a compact interval in a piece. So by section 5 all best cores have a common knot inside of it, with probability $\to1$ (`shared_likely`). For a pole this is the knot on the right, and `poleKnot` gives the one on the left. For a tail it is the knot on the left, and $D$ is unbounded. $\square$

### 8.2 One shell

> **Lemma 14** (`shell`). There is an absolute constant $B$ such that for all large $n$, all $f$ and all shells $S=[T,2T]\subset I$ in a piece with $P(S)\le\frac12$ there is a variable $E$ with $\lVert E\rVert_2\le B\sqrt{\lambda(T)}$, and almost surely
> $$|b_S(s)-b_S(s')|+2\cdot1\{S\text{ has an observation}\}\le E$$
> for all best cores $s,s'$ that are sided for $S$.

*Proof.* Let $K\ge K_0$, with $K_0\ge1$ from Theorem 8 for the constants of Lemma 12. $T=K\ell$, so $\nu=n\varphi\ell=\lambda/K$, and Theorem 8 gives $\mathbb EE_1^2\le C\nu K^{1/4}\le C\lambda K^{-3/4}\le C\lambda$. As $\lambda=25K^3\ge1$, the second term is at most $2\sqrt\lambda$. If $K<K_0$, then $\lambda\le25K_0^3$. Each bin counted in $b_S$ has an observation in $S$. So three times the number of observations in $S$ is a bound for the left side. This number has a mean of at most $\lambda$ and a second moment of at most $\lambda+\lambda^2\le(1+25K_0^3)\lambda$. $\square$

### 8.3 The sum over the shells

> **Theorem 15** (`sameIn_shells`). There is an absolute constant $B$ with this property: Let $P(A)\le\frac12$, let $f$ be `Slow` on $I$, let $I$ (without 0) be in a piece, and let $\sum_j\sqrt{2^jf(2^j)}\le\Lambda$, where the sum is over the shells $[2^j,2^{j+1}]$ of $A$. If $B\Lambda<\delta^{3/2}$, then for all large $n$, with probability at least $1-2\delta$, $|b_A(s)-b_A(s')|\le2\delta\sqrt n$ for all best cores $s,s'$.

*Proof.* Take the shells of $A$ between $2^i$ and $2^J$, with $i=i_n$. At most two bins with first observation inside a shell $S$ have an end outside of $S$, and none if $S$ has no observation. So $b_A(s)$ and $\sum_Sb_S(s)$ differ by at most $2\#\{S:S\text{ has an observation}\}$ plus the number of observations in the tip. (Almost surely no observation is at a power of 2.) By Lemma 14 the difference $|b_A(s)-b_A(s')|$ of two best cores that are sided for all these shells is at most a variable $E$ with
$$\lVert E\rVert_2\le\rho_n+B\sum_j\sqrt{\lambda(2^j)}\le\rho_n+B\Lambda\sqrt n,$$
where $\rho_n$ is the $L^2$ norm of the number of observations in the tip. This number has a mean of at most $m=C\log^2n+4$, so $\rho_n\le\sqrt{m+m^2}=o(\sqrt n)$. So $\mathbb EE^2\le\delta^3n$ for large $n$, and Chebyshev's inequality with Lemma 13 gives the claim. $\square$

### 8.4 The theorem

> **Theorem 16** (`sameIn_deep`). Let $f$ be a density, $D$ a domain, and $e$ a critical end at which $f$ is curved. If $\sqrt{|f'|}$ is integrable near $e$, then for every $\delta>0$ all sufficiently short arms $A$ at $e$ satisfy (1).

*Proof.* A reflection and a translation of the line take $e$ to a pole at 0 or to $+\infty$, with the coordinate $t$. They take best cores to best cores (`sameIn_pt`). Near the end $t|f'|/f\ge\frac12$. On a shell $f\ge\frac{16}{35}f(T)$ and $t\le2T$. So $|f'(t)|\ge\frac{f(t)}{2t}\ge\frac{4}{35}\frac{f(T)}T\ge\frac{f(T)}{9T}$, and
$$\sqrt{Tf(T)}\le3\int_T^{2T}\sqrt{|f'(t)|}\,dt.$$
The shells are disjoint. So the sum of $\sqrt{2^jf(2^j)}$ over all shells near the end converges, and over the shells of a short arm it is as small as we like. Now Theorem 15. $\square$

**Corollary 17** (`gapLaw_root`). The gap law holds for each density of the class for which $\sqrt{|f'|}$ is integrable at all critical ends. `GapEnds` is not needed for it. If there are no flat intervals, then $(m^+-m^-)/\sqrt n\to0$ in probability and in $L^2$ (`smallGap_root`).

*Proof.* Theorem 9 or Theorem 16 gives (1) at each curved end. Then Theorem 10, Theorem 2 and the normal limit. $\square$

For example, a tail $1/(x\log^px)$ is critical for each $p>1$, and $\sqrt{|f'|}$ is of the order $1/(x\log^{p/2}x)$. So Corollary 17 is for $p>2$, and $p\le2$ is in 8.5. (This example is not in Lean.)

### 8.5 Critical ends without integrable $\sqrt{|f'|}$

The number of observations in the shells with $\lambda\le C$ can then be more than $\sqrt n$. The bins there have a bounded number of observations, and rigidity does not apply. Under the second part of `GapEnds`, [count-gap-heavy-tails.md](../reviews/count-gap-heavy-tails.md), section 4, has a different proof of agreement for infinite ends: almost surely two best histograms with common knots at two observations agree between them if the bins between are occupied. For poles this is in [unbounded-densities-referee.md](../reviews/unbounded-densities-referee.md) (Lemma M\*). The shared knots of `Edge.SparseKnot` in sparse shells are at observations, so they can be the common knots there. (`sparseKnot` is proved in Lean.) I did not check the proofs in the two reviews, and I did not check how empty bins are treated there.

## 9. What is open

**In Lean:** `GapAnalytic`, which is `GapCritical` at the critical ends where $\sqrt{|f'|}$ is not integrable and the second part of `GapEnds` holds. It implies `GapLaw` (`gapLaw_of_analytic`). Nothing else is left. In section 8 the integrability is used only for the sum in Theorem 15. Lemmas 12 to 14 hold at all critical ends. But they give only a small error for each shell, not agreement, and there can be too many shells. For the tail $1/(x\log^px)$ with $1<p<2$ the number of shells with $\lambda\ge C$ is of the order $(n/C)^{1/p}$, which is more than $\sqrt n$. On such a shell two best cores may differ with a small probability that does not depend on $n$, as far as the lemmas here say. Only where $\lambda$ is more than a large power of $\log n$ do the events of section 6 hold for all shells at the same time, by the union bound (not written out). So in all other shells, not only in those with few observations, another reason for agreement is needed. In 8.5 this is a statement that holds almost surely: shared knots at observations, analytic functions of two variables, and null sets.

**What is not known:** the case of non-analytic densities at critical ends where $\sqrt{|f'|}$ is not integrable. This is excluded by `GapEnds`.
