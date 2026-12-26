# Densities with f' = 0 on a Cantor-type set

*By an AI agent. **Theorem 1 is proved in Lean**, without $|f'|\le\eta$ and with $\Pr(m^-=m^+)\to1$ along $n_K$ as an addition. That proof is shorter: [cantor-lean.md](cantor-lean.md). Here is the first written proof, given [V]. [Refereed](../reviews/cantor-referee.md) by a second agent: correct after repairs. The repairs are made here, and the referee has not reread them. Sections 4 and 5 are simulation and heuristics.*

Continues [variance-general.md](variance-general.md) = [V] and [variance-all.md](variance-all.md). There $m^-\le m^+$ are the extreme numbers of occupied bins of the oracle histogram, $v$ is the constant of the normal limit for densities with $f'\ne0$, and a flat interval of probability $p$ adds $\sqrt p\,R$ to the limit of $m^+/\sqrt n$, $R$ standard Rayleigh.

**Question.** What happens if $Z=\{f'=0\}$ has positive probability but $f$ is constant on no interval?

## 1. Result

> **Theorem 1.** For every $\eta\in(0,\frac12)$ there is a strictly increasing density $f\in C^1[0,1]$ with $|f-1|\le\eta$, $|f'|\le\eta$ and $p:=P\{f'(X)=0\}\ge1-\eta$, and there are sample sizes $n_1<n_1'<n_2<n_2'<\cdots$, such that for both $m=m^\pm$, with bins that partition $[0,1]$,
>
> * along $n=n_K$: $\operatorname{Var}m/n\to v$ and $(m-\mathbb Em)/\sqrt n\Rightarrow N(0,v)$,
> * along $n=n_K'$: $\operatorname{Var}m/n\to v'$ and $(m-\mathbb Em)/\sqrt n\Rightarrow N(0,v')$, with $v'=(1-p)\,v+p\,(2-\frac\pi2)$.

So:

* **The limit is normal along both sequences,** although $f'=0$ on mass at least $1-\eta$. Along $n_K'$ also $m^+-m^-=o(\sqrt n)$ in $L^2$. So $m^-$ gets the Rayleigh part too, unlike for a density with exactly flat intervals.
* **If $v\ne2-\frac\pi2$, $\operatorname{Var}m/n$ does not converge.** That $v\ne2-\frac\pi2\approx0.429$ is likely ($v\approx0.375$ in simulations) and not proved. Without it the theorem does not show two different constants. [variance-constant.md](variance-constant.md) has a $C^\infty$ density, not monotone, with two normal limits whose variances differ, whatever $v$ is (in Lean except for the parts named in the note).
* The theorem is about one constructed $f$, not about every density with such a set $Z$.
* *Reading (heuristic):* **$f'(x)$ is not what the sample sees.** At $n_K$ the set $Z$ looks like a straight slope, at $n_K'$ like a staircase with many visible steps. The derivative at $x$ is a limit at scale zero, and the count sees the scale of a block. If $f'(x)\ne0$ the two agree for large $n$. If $f'(x)=0$ and $x$ is in no flat interval, they need not.

## 2. Two facts for fixed $n$

$n$ is fixed. Partitions are those of the closed class of [step-counts.md](step-counts.md), section 1: knots at observations may use the left or the right count, and adjacent empty bins are merged. Its minimizers exist, and a limit of partitions with bounded loss keeps its number of occupied bins. $A$ is the integral of the histogram $H$. A *contact* is a point inside an occupied bin at which $A$ equals the empirical distribution function.

**Lemma 1 (no contact on a monotone stretch).** Let $P$ be a minimizer for a density $f$ and let $x$ be a contact inside a bin $B$, in a gap between observations. Then the averages $\bar f_1,\bar f_2$ of $f$ over the two parts of $B$ are equal. So there is no such contact if $f$ is strictly monotone.

*Proof.* A knot at the contact does not change $H$. Move this knot by $z$. By the split identity ((I3), first form in (2.1) of [borel-law.md](borel-law.md)) the change of the loss is linear in the shift to first order, with a factor $\bar f_2-\bar f_1$, and the shift may have either sign. So the factor is $0$ at a minimizer. $\square$

**Lemma 2 (generic uniqueness).** Let $g$ be a density and $\varphi_1,\varphi_2,\dots$ bounded functions with mean zero. For $\theta$ in a cube $\prod[-\epsilon_i,\epsilon_i]$ with $\sum\epsilon_i\|\varphi_i\|_\infty$ small let $g_\theta=g+\sum\theta_i\varphi_i$. Then for almost every $\theta$, almost surely in the sample, all minimizers $H$ for $g_\theta$ have the same numbers $\int H\varphi_i$, $i\ge1$.

*Proof.* Fix the sample. $\Phi(\theta)=\min_H(\int H^2-2\int Hg_\theta)$ is a minimum of affine functions of $\theta$, so it is concave. In each coordinate it is differentiable except at countably many points. Where it is, the derivative in $\theta_i$ is $-2\int H\varphi_i$ for every minimizer $H$. Use Fubini's theorem for the product of $\theta$ and Lebesgue measure on $[0,1]^n$. The law of the sample depends on $\theta$ but is absolutely continuous. $\Phi$ is an infimum over partitions with rational knots, so it is jointly measurable. One null set of $\theta$ serves all $n$. $\square$

**Contacts exactly at an observation inside a bin** have probability zero for almost every $\theta$, in both cases below. For rational $s<t$ consider the problem restricted to samples with $X_i\in(s,t)$ and no other observation in $[s,t]$, and to partitions with no knot in $(s,t)$. It does not depend on the place of $X_i$ in $(s,t)$, and Lemma 2 holds for it. Its minimizers have only finitely many curves $A$ on $(s,t)$. (Outside the flat intervals there is one, by Lemma 2. Inside a flat interval see the [report](../reviews/cantor-referee.md), finding 1: all knots there lie on one line, whose ends have finitely many possible places.) A contact at $X_i$ asks that one of these curves has a given height at $X_i$. The curves are strictly increasing, so this leaves finitely many places for $X_i$. $\square$

**Consequences.** "Dense" is meant in $L^2$.

(a) *$g_\theta$ strictly increasing and $\varphi_i$ dense among the functions of mean zero.* Then $H$ is unique, and there are no contacts. So the partition is unique, $m^+=m^-$, and if $f_j\to g_\theta$ uniformly then $m^\pm(f_j)=m(g_\theta)$ for large $j$, almost surely.

(b) *$g$ nondecreasing with finitely many flat intervals $S_1,\dots,S_J$, strictly increasing elsewhere, and $\varphi_i$ dense among the functions of mean zero that are constant on each $S_k$.* Then all minimizers for $g_\theta$ have the same $A$ outside $\bigcup S_k$ and at the ends of each $S_k$. Let $f_j\to g_\theta$ uniformly, with $f_j$ strictly increasing, and let $P_j$ be minimizers for $f_j$ with limit $P$. $P$ is a minimizer for $g_\theta$. At a contact of $P$ in a gap inside $S_k$ the empirical distribution function crosses $A$ transversally, so $A_j$ has a meeting nearby, and by Lemma 1 it is a knot of $P_j$. **So almost surely, for large $j$, $m^\pm(f_j)$ is the count of some minimizer of $g_\theta$ that uses all its free cuts.** (It may change with $j$.)

In both cases a radius can be fixed in advance: the probability that the statement fails for some density at distance less than $\delta$ (in (b): strictly increasing) is, for each such density, at most $\pi(\delta)\to0$. Otherwise there would be a sequence $f_j$ against the statement.

**Lemma 3.** In case (b), if $g_\theta$ satisfies condition (C) of [V], the counts of all minimizers that use all their free cuts differ from $m^+(g_\theta)$ by $o(\sqrt n)$ in $L^2$, as $n\to\infty$ with $g_\theta$ fixed.

*Proof.* Outside the $S_k$ the curve is the same and all meetings are knots, so the bins agree up to $O(J)$. Inside $S_k$ the number of meetings, divided by $\sqrt{np_k}$, is within $o_P(1)$ of a functional of $W$ on $S_k$ alone, uniformly over all minimizers ([V], section 7, Lemma 10 and items 1 to 5). Squares are uniformly integrable by the envelope [V, Lemma 1]. $\square$

## 3. Proof of Theorem 1

*[V] on $[0,1]$.* [V, Theorem 1] is about partitions of the line. It holds for partitions of $[0,1]$, that is with forced knots at $0$ and $1$: its comparisons only insert knots, or replace knots between two others.

*Order of the choices.* Each uses earlier ones only.
$$
\hat g_K\ \to\ n_K'\ \to\ \beta_K\ \to\ g_K\ \to\ n_K\ \to\ J_K\ \to\ \hat g_{K+1}\ \to\ n_{K+1}'\ \to\cdots
$$
$\hat g_K$ has steps and $g_K$ is strictly increasing. Start with $\hat g_0=1$, one flat interval, without $n_0'$. Fix $\eta_K>0$ with $\sum\eta_K\le\frac\eta4$. $\hat g_K$ is nondecreasing and $C^1$, with finitely many flat intervals. Between them are rises with $\hat g_K'>0$.

*Slopes near their zeros.* When a rise or a tilt is made, its slope is exactly linear near its zeros. **A perturbation in step $K$ changes the slope at every point by a factor in $1\pm2^{-K-5}$.** For this take each $\varphi_i'$ with compact support in the open set where the slope is positive, and $\epsilon_i$ small against the minimum of the slope there. Such $\varphi_i$ are still dense. So all densities below satisfy (C): near a zero $z$ cut at $z\pm x_01.5^{-j}$, and $\sum\sqrt{p_j\log(2/q_j)}<\infty$.

*Tilt.* Let $\psi$ be continuous, constant on each rise, increasing on each flat interval of $\hat g_K$ with $0<\psi'\le1$ inside. Subtract its mean. Let $g_K=\hat g_K+\beta_K\psi$ plus a generic perturbation as in (a). It is strictly increasing and satisfies (C) without flat part. By [V, Theorem 1] there is $n_K>n_K'$ at which the variance and the law are within $\frac1{K+1}$ of the limits with $v$.

*Steps.* Divide each flat interval of $\hat g_K$ into $J$ equal cells. In each cell let the density be constant on a part of relative length $1-\eta_K$, and let a rise carry the whole increase of $g_K$ over the cell. On the old rises keep $g_K$. The result is within $C\beta_K/J$ of $g_K$, and the slope of the new rises is at most $C\beta_K/\eta_K$. **This bound does not contain $J$.** So $J=J_K$ may be chosen after $n_K$. Add a generic perturbation as in (b). This is $\hat g_{K+1}$.
Its flat intervals have total probability $p_{K+1}$, and each has probability $q_k\le C/J_K$. By [V, Theorem 1] and Lemma 3 there is $n_{K+1}'>n_K$ at which the variance and the law, for all counts of minimizers that use all their free cuts, are within $\frac1{K+1}$ of
$$
(1-p_{K+1})v+p_{K+1}\Bigl(2-\frac\pi2\Bigr),\qquad N(0,(1-p_{K+1})v)+\sum_k\sqrt{q_k}\,\bigl(R_k-\sqrt{\pi/2}\bigr).
$$

*Closeness.* All changes after $n=n_K$ are so small that every later density is within a radius $\delta$ of $g_K$, with $\delta\le n^{-5}$ and so small that the exceptional probability in (a) is at most $n^{-4}$. The same holds after $n=n_{K+1}'$, with $\hat g_{K+1}$ and (b). These are bounds on $1/J_K$ and $\beta_{K+1}$, and on all later $\beta$. Also $\beta_K\le c\,2^{-K}\eta\,\eta_K$ with a small absolute $c$.
Samples of size $n$ from two densities at distance $n^{-5}$ can be coupled so that they agree off an event of probability $n^{-4}$. Counts are at most $n$. So the variance changes by $O(1)$.

*Limit.* $\hat g_K$ converges in $C^1$ to a density $f$ with $|f-1|,|f'|\le\eta$. Let $F_K$ be the union of the flat intervals of $\hat g_K$. These sets decrease, and their intervals have lengths tending to $0$.

* A point outside $\bigcap F_K$ is inside a rise, up to countably many. There $f'\ge\prod(1-2^{-K-5})$ times the slope when the rise was made, so $f'>0$. On $\bigcap F_K$ $f'=\lim\hat g_K'=0$. So $\{f'=0\}=\bigcap F_K$ up to a countable set, and $p=\lim p_K\ge1-\eta$.
* An interval on which $f$ is constant would lie in every $F_K$. So there is none, and $f$ is strictly increasing.
* So (a) and (b) apply to $f$ at all $n_K$, $n_K'$. As $\max_kq_k\to0$ and $\sum q_k\to p$, Lyapunov's theorem gives $\sum_k\sqrt{q_k}(R_k-\sqrt{\pi/2})\Rightarrow N(0,p(2-\frac\pi2))$. $\blacksquare$

## 4. Simulation: which constants can occur

Local model: many plateaus with $M$ expected observations each. The step between neighbours is $\delta$ (relative), and $t=M\delta^2$ says how visible it is. *Stairs*: every step goes up. *Up and down*: the steps alternate. A Cantor-type set can look like either at some sample size, since the steps can be put in its gaps. The density on the plateaus is then not quite constant, but the sample does not see it.
$\operatorname{Var}m/n$, standard errors in brackets. Code: [profiles.cpp](../sim/countlaw/profiles.cpp).

| $t$ | Stairs, $M=100$, 30 plateaus | Up and down, $M=100$ | Up and down, $M=40$ |
|---:|---:|---:|---:|
| 0.3 | | | 1.34 (0.03) for 60 plateaus, 1.71 (0.05) for 100 |
| 1 | 0.41 (0.01) | 1.22 (0.04) for 100 | 1.13 (0.02), 1.40 (0.03), 1.44 (0.05) for 30, 60, 100 |
| 3 | 0.40 (0.01) | 0.65 (0.01) for 30 | |
| 10 | 0.39 (0.01) | 0.38 (0.01) for 100 | |
| 100 | 0.40 (0.01) | 0.40 (0.01) for 30 | |
| 1000 | 0.40 (0.01) | 0.39 (0.01) for 30 | |

* **Clearly visible steps** give what separate flat pieces give: $0.39$ for $M=100$, with limit $2-\frac\pi2=0.429$ as $M\to\infty$.
* **Stairs** show no clear dependence on $t$. $v$ and $2-\frac\pi2$ are too close to be told apart here. In the same program a straight slope gave $0.43$ to $0.45$ $(0.01)$ with 50 to 200 observations per block, against $v\approx0.375$ from other simulations with larger blocks. So constants from this program should not be trusted to better than about $0.07$.
* **Steps up and down that are just barely visible give three to four times as much.** This agrees with the square waves in [variance-all.md](variance-all.md), section 10. The oracle can follow the steps or ignore them over a long stretch, and the two choices have different counts. For $t\le1$ the value still grows with the number of plateaus, so the entries for $t=0.3$ are probably too small.

So the variance ratio of one density can plausibly move between about $0.4$ and more than $1$ as $n$ grows. This does not need $v\ne2-\frac\pi2$. It is not proved: Theorem 1 uses that $f$ is monotone (Lemma 1).

## 5. What to expect in general (heuristic)

* **Normal limit.** If $f$ is constant on no interval, every interval becomes visible sooner or later. So the stretches that act as one block should have probabilities tending to $0$, and $(m-\mathbb Em)/\operatorname{sd}(m)\Rightarrow N(0,1)$ should hold for every such $f\in H^1[0,1]$. Missing is the bound for the variance on a set of small probability, as in [variance-all.md](variance-all.md), section 12.
* **The constant.** $\operatorname{Var}m/n$ is an average over the sample of a number that depends on what $f$ looks like at the scale of a block. A straight line gives $v$, whatever its slope. If $f'(x)\ne0$ one sees a straight line for large $n$. On $Z$ one may see anything, and different things for different $n$.
* **$f'\ne0$ almost everywhere is not necessary for $v$.** Put $2^j$ equal rises of height $\asymp2^{-j}/j^2$ into the gaps of generation $j$, with gaps of length $\asymp2^{-j}/j^{3/2}$. Then $f\in C^1$ and $f'=0$ on a set of positive probability. At a block length $2^{-J}$ the rises of all generations after $J$ add up to a slope of order $\frac1J$, while one generation has $\frac1{J^2}$. So near most points $f$ looks straight at every large $n$, and $\operatorname{Var}m\sim vn$ is to be expected.
