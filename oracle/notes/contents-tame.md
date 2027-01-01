# The contents of the bins for every tame density

By an AI agent. Written proof. The law of the contents is in Lean, in probability, for every tame density (`tame_contents_law`, by [another](contents-proof.md) [proof](contents-critical.md)), and so is the first order of $m$ in all cases, by [one formula](one-formula.md) (`tame_total_law`). Convergence almost surely is in Lean too, `tame_contents_ae` and `tame_total_ae` in [SureAll.lean](../lean/TameBins/SureAll.lean). [Refereed](../reviews/contents-tame-referee.md) by another agent: correct, after repairs in Lemma 11 and small ones elsewhere. The repairs are included below. Nobody has reread them.

Sources: [L] = [limit-theorem.md](limit-theorem.md), [T] = [variance-tails.md](variance-tails.md), [V] = [variance-general.md](variance-general.md), [D] = [variance-clt.md](variance-clt.md), [B] = [borel-law.md](borel-law.md), [U] = [unbounded-densities.md](unbounded-densities.md), [NL] = [normal-limit.md](normal-limit.md), [C] = [tail-criterion.md](tail-criterion.md). Section 9 says what is quoted from where, and with which status.

## 1. The theorem

$X_1,X_2,\dots$ are iid with density $f$. $m^-\le m^+$ are the least and the greatest number of occupied bins of the oracle histogram for the first $n$ observations. If $f\notin L^2$, the loss is $\int H^2-2\int Hf$. For a histogram $P$ let $m(P)$ be the number of occupied bins, and $D_k(P)$ the number of bins with exactly $k$ observations. "Tame" means definable in a fixed o-minimal expansion of the real field, as in [NL]. $f$ may be unbounded. $I(f)=\int(f|f'|)^{1/3}$, and $\kappa$ is the constant of [L].

The bins partition a closed interval $D$ that contains the support, bounded or not. $D$ does not matter for the theorems below, because all comparisons here and in [L] put new knots only between two old knots. (This remark is from the [second reading](../reviews/tame-goals-reading.md) of the Lean statements, section 2. Nobody has refereed it.)

**One number describes the tails and poles.** Let $z$ run through the finitely many points near which $f$ is unbounded. Put
$$
\ell(X)=\log^+|X|+\sum_z\log^+\frac1{|X-z|},\qquad p(f)=1+\sup\{q\ge0:\ \mathbb E\,\ell(X)^q<\infty\}\in[1,\infty].
$$
So $p(f)=\infty$ for the normal, the Cauchy and the Gamma density, and for every bounded density with bounded support. For a tail or a pole of the type $1/(x\log^px)$ it is $p$.

**Three kinds of laws on $\{1,2,\dots\}$.**

* *Borel(1):* $p_k=e^{-k}k^{k-1}/k!$.
* *The sparse law:* $q_1=\frac32e^{-1/2}$ and $q_k=\dfrac{e^{-k/2}(k-1)^{k-1}}{2^k\,k!}$ for $k\ge2$. Its mean is $2e^{-1/2}=1.2130\dots$
* *A family between them:* for $1<p<\frac32$
$$
\pi^{(p)}_k=\frac{\int_0^\infty\psi_k(s)\,s^{-1/p-1}ds}{\int_0^\infty\psi(s)\,s^{-1/p-1}ds}.
$$
  Here $\psi(s)$ is the mean number of bins per unit of $\log x$ for a Poisson process on $(0,\infty)$ with intensity $s\,dx/x$, and $\psi_k(s)$ is the mean number of those with $k$ observations (section 4). $\sum_k\psi_k=\psi$.

Put $\pi^{(1)}=q$, and $\pi^{(p)}=$ Borel(1) for $p\ge\frac32$. The map $p\mapsto\pi^{(p)}$ is continuous on $[1,\infty]$ in total variation (section 7).

> **Theorem 1 (contents).** Let $f$ be a tame density that is not a step density. Then almost surely
> $$\sup_P\ \sum_{k\ge1}\Bigl|\frac{D_k(P)}{m(P)}-\pi^{(p(f))}_k\Bigr|\longrightarrow0 ,$$
> where $P$ runs through all oracle histograms. (That is, through all limiting minimizers in the sense of [V, section 2], or through all $H$ with $L(H)<L_*+\tau$, with $\tau\downarrow0$ first at fixed sample.)

> **Theorem 2 (count, $I(f)$ finite).** Let $f$ be tame and not a step density, and $I(f)<\infty$. Then $m^\pm/n^{2/3}\to\kappa I(f)\in(0,\infty)$ almost surely and in every $L^r$, $r<\infty$.
> $I(f)$ is finite if $p(f)>\frac32$, that is, if $\mathbb E\,\ell(X)^q<\infty$ for some $q>\frac12$. It is infinite if $p(f)<\frac32$.

If $I(f)=\infty$, the bins sit in the *heavy ends*. An *end* is an infinite end of the support, or one side of a point $z$ near which $f$ is unbounded. Put $t=|x|$ or $t=|x-z|$, $u=|\log t|$, and write
$$
f(x)=\frac1{t\,L(u)} .
$$
A heavy end is one with $\int^\infty L(u)^{-2/3}du=\infty$. Then $L$ is regularly varying with an index in $[1,\frac32]$, and $p(f)$ is the smallest of these indices. The *leading* ends are the heavy ends with index $p(f)$. For a leading end $i$ let $a_n^{(i)}$ be the solution of $L_i(a)=n$.

> **Theorem 3 (count, $I(f)$ infinite).** Let $f$ be tame, $I(f)=\infty$ and $p=p(f)$. Sums are over the leading ends. Almost surely, for $m=m^+$ and for $m=m^-$:
>
> * if $p=\frac32$: $\displaystyle\quad m\sim\kappa\,n^{2/3}\sum_i\int_1^{a_n^{(i)}}L_i(u)^{-2/3}du$,
> * if $1<p<\frac32$: $\displaystyle\quad m\sim C_p\sum_ia_n^{(i)},\qquad C_p=\frac1p\int_0^\infty\psi(s)\,s^{-1/p-1}ds\in(0,\infty)$,
> * if $p=1$: $\displaystyle\quad m\sim\frac{\sqrt e}2\,n\sum_i\int_{a_n^{(i)}}^\infty\frac{du}{L_i(u)}$.
>
> The ratios converge in $L^1$ too.

**Plain reading.** Nothing is assumed but tameness: jumps, flat pieces, zeros, poles and any tails are allowed.

* The contents of the bins follow the Borel law for every tame density, not a step density, with $\mathbb E\,\ell(X)^q<\infty$ for some $q>\frac12$. For bounded $f$ this is a moment of $\log^+|X|$. So nearly 37 percent of the bins hold one observation.
* For heavier tails the law changes. It depends on one number, the order of the last finite moment of $\ell(X)$. It does not depend on constants, on slowly varying factors, or on the rest of $f$.
* The heaviest tails give the sparse law. There 91 percent of the bins hold one observation. The optimal histogram runs outwards and closes a bin as soon as this pays: when the count $c$ since the last knot is at most twice the expected number.
* A pole acts like a tail.
* All oracle histograms of one sample agree in this. In particular $m^+/m^-\to1$ for every tame density that is not a step density.

**Examples.** $c>0$ is the constant with $f(x)\sim c\,(\cdots)$ at $+\infty$. The rest of $f$ is lighter.

| Tail or pole of $f$ | $p(f)$ | Number of bins | Law of the contents | Share of singletons |
|---|---:|---|---|---:|
| normal, Cauchy, Student, lognormal, Gamma, Beta | $\infty$ | $\kappa I(f)\,n^{2/3}$ | Borel(1) | 0.368 |
| $c/(x\log^2x)$ | 2 | $\kappa I(f)\,n^{2/3}$ | Borel(1) | 0.368 |
| $c/(x\log^{3/2}x)$ | $\frac32$ | $\frac23\kappa\,(cn)^{2/3}\log n$ | Borel(1) | 0.368 |
| $c/(x\log^{1.25}x)$ | 1.25 | $C_{1.25}\,(cn)^{0.8}$, $C_{1.25}\approx7.2$ | $\pi^{(1.25)}$ | 0.63 |
| $c/(x\log^{1.1}x)$ | 1.1 | $C_{1.1}\,(cn)^{1/1.1}$, $C_{1.1}\approx10.7$ | $\pi^{(1.1)}$ | 0.79 |
| $c/(x\log x\,(\log\log x)^2)$ | 1 | $\frac{\sqrt e}2\,c\,n/\log n$ | sparse law | 0.910 |
| $c/(x\log x\log_2x\cdots\log_{j-1}x\,(\log_jx)^2)$, $j\ge2$ | 1 | $\frac{\sqrt e}2\,c\,n/\log_{j-1}n$ | sparse law | 0.910 |
| the same with $1/\lvert x-z\rvert$ in place of $x$ inside the logarithms, and $\lvert x-z\rvert$ in front | same | same | same | same |

*Check of the last tails.* $L(u)=u\log^2u/c$, so $a_n\sim cn/\log^2n$ and $\int_{a_n}^\infty\frac{du}{L}=\frac c{\log a_n}\sim\frac c{\log n}$. The orders in the table are those of [theorems.md](theorems.md). The constants are new.

## 2. The finite case

**Step 1 (shape).** By the monotonicity theorem $f$ is $C^1$ and monotone on each of finitely many open intervals that cover the line up to finitely many points. $f$ is unbounded only near finitely many $z$. At an end put $\theta=t|f'|/f$. This is definable, so it has a limit $\theta_*\in[0,\infty]$. Since $f$ is integrable, $\theta_*\ge1$ at infinite ends and $\theta_*\le1$ at points $z$ ([NL, section 1], [U, section 1]). The end is *critical* if $\theta_*=1$.

**Step 2 ((T) holds iff $I(f)<\infty$).** Condition (T) of [L] asks for disjoint bounded intervals $S_k$ that cover the line up to a null set for $f$, with $\sum w_k^{2/3}<\infty$, $w_k=|S_k|\max(\sup_{S_k}f,\operatorname{Var}_{S_k}f)$. (T) implies $I(f)<\infty$ by Hölder's inequality.

Now let $I(f)<\infty$. Outside small neighbourhoods of the ends $f$ is bounded, piecewise monotone, and lives on a bounded set. There finitely many pieces suffice. At an end take the shells $S_j=\{2^j\le t<2^{j+1}\}$. $f$ is monotone there and decreases in $t$, so $w_j\le2^jf(2^j)$, with $f$ written as a function of $t$.

* *Not critical, infinite end:* $f\le Ct^{-1-\delta}$ for some $\delta>0$. So $w_j\le C2^{-\delta j}$, $j\to\infty$.
* *Not critical, point $z$:* $f\le Ct^{-1+\delta}$. So $w_j\le C2^{\delta j}$, $j\to-\infty$.
* *Critical:* $\theta\ge\frac12$ near the end. So
$$
I_{S_{j-1}}(f)=\int_{S_{j-1}}\theta^{1/3}f^{2/3}t^{-1/3}\,dt\ \ge\ c\,\bigl(2^jf(2^j)\bigr)^{2/3}\ \ge\ c\,w_j^{2/3},
$$
  and $\sum_jw_j^{2/3}\le C\,I(f)$.

A point $z$ inside the support has two sides, and each side has its own shells. $\square$

**Step 3.** $f$ is not a step density. So $f>0$ and $f'\ne0$ on some interval, and $I(f)>0$. Theorems A and B of [L] need (T) and $I(f)>0$ only. They give Theorem 2 and, for $I(f)<\infty$, Theorem 1 with the Borel law. $\square$

**Step 4 (which ends are heavy).** An o-minimal structure has a larger one in which $\exp$ is definable, its Pfaffian closure ([NL, section 2]). So $L(u)=1/(tf)$ is definable in a larger structure, and $\frac{uL'(u)}{L(u)}$ has a limit $p_*\in[-\infty,\infty]$. We have $\int^\infty\frac{du}{L}=P(\text{end})<\infty$, so $p_*\ge1$. If $p_*<\infty$, then $L$ is regularly varying with index $p_*$.

* If $p_*>\frac32$ then $\int^\infty L^{-2/3}<\infty$. If $p_*<\frac32$ the integral is infinite. For $p_*=\frac32$ both occur.
* At a critical end the integrand of $I(f)$ is $\theta^{1/3}L^{-2/3}du$ with $\theta\to1$. So the end contributes a finite amount to $I(f)$ iff it is not heavy. (If $p_*<\infty$, then $\frac{L'}L\to0$. As $\theta=1\pm\frac{L'}L$, the end is critical.)
* $P(\ell(X)>u)$ is, up to factors, the sum of the $G_i(u)=\int_u^\infty\frac{du}{L_i}$. By Karamata's theorem $G_i$ is regularly varying with index $-(p_{*,i}-1)$, or it decays faster than every power if $p_{*,i}=\infty$. So $p(f)$ is the smallest $p_{*,i}$.

This proves the second half of Theorem 2. With the shells of step 2 and [C, Proposition 5] the moment condition can also be seen directly by Hölder's inequality. $\square$

**From now on $I(f)=\infty$.** So $p=p(f)\in[1,\frac32]$ and there is a heavy end.

## 3. Rows, windows and forced knots

**Coordinates.** Fix a critical end. Let $x>0$ stand for $t$. So $f(x)=\frac1{xL(u)}$, $u=|\log x|$. In the variable $x$ the density is decreasing. At an infinite end $u$ increases with $x$. At a pole $u$ decreases with $x$, and the end is at $x=0$. Put
$$
\lambda_n(u)=\frac n{L(u)}=n\,x\,f(x),\qquad y(\cdot)=nP(\cdot),\qquad dy=\lambda_n\,du .
$$
A bin of length $h$ with $c$ observations costs $\frac{c^2-2cy}h$, up to the constant $n^2\int f^2$. *Minimizers* are the limiting minimizers of [V, section 2]. Their extreme counts are $m^\pm$. I work with the Poisson model first.

**The row.** [T, section 2] cuts the end, from a fixed compact interval $K$ outwards, into blocks. (R) of [T] holds with $a=\frac12$, $b=2$, since $\theta\to1$. So all constants of [T] are absolute here. An A-block has $\lambda\ge\kappa_0$ and $u$-length about $L_A\lambda^{-1/3}$. A B-block has $\lambda\le K_0=2\kappa_0$ and a bounded number of expected observations. All blocks have $y_j\ge1$. At a pole the row starts at the point $x_+$ with $y(0,x_+)=2\log^6n$, as in [U, section 6]. The part $(0,x_+)$ is the *core*.

**Lemma 1 (forced knots).** There are absolute $c,C$ with the following property. Each block has an event, called *decoupling*, on which a certain observation $\tau$ of the block is a knot of every minimizer, with a certain count (left for A-blocks, right for B-blocks). Among $r$ consecutive blocks none is decoupling with probability at most $Ce^{-c\sqrt r}$. This holds

1. for the whole sample, off an event of probability $Cn^{-9}$,
2. for every *window problem*, that is the problem on a deterministic interval of the end with forced knots at its two ends, for the blocks inside,
3. for windows of the *stationary model* $S(\lambda)$, that is the Poisson process on $(0,\infty)$ with intensity $\lambda\,dx/x$.

A block that is decoupling for the whole sample is decoupling for every window that contains it. For a window problem one may also cut new blocks, that start at the left end of the window.

*Proof.* These are Lemmas 2, 4 and 6 of [T]. They force the knot for every minimizer without a bin that contains $K$. Such a bin occurs with probability at most $Cn^{-9}$, by [V, Lemma 5]. At a pole [T] assumes $P(X<z)=0$. This is used only for bins that contain points on both sides of $z$, and [U, Lemma 4] excludes those that reach a block. In a window problem all bins stay in the window, so there is no exceptional event. The guards concern intervals inside the window only, so they become weaker. For $S(\lambda)$ we have $\theta=1$, and [T] uses the density on the window only. The blocks of [T] may start anywhere. $\square$

**Cells.** Let $J$ be an interval of the end, and let $D_k(P;J)$ be the number of bins of $P$ with $k$ observations and first observation in $J$. $D_*(P;J)$ counts all occupied bins with first observation in $J$. Let $D_k^+(J)\ge D_k^-(J)$ be the greatest and the least value over all minimizers, $k\in\{*,1,2,\dots\}$. For a window $\mathcal W\supset J$ let $D^{\pm,\mathcal W}_k(J)$ be the same for the window problem.

**Lemma 2 (localization).** Let $\mathcal W$ contain $J$ and at least $r$ blocks on each side of $J$. Then $D^{\pm}_k(J)=D^{\pm,\mathcal W}_k(J)$ for all $k$, except with probability at most $C(e^{-c\sqrt r}+n^{-9})$. If $\mathcal W\subset\mathcal W'$ are two windows, the same holds for $D^{\pm,\mathcal W}$ and $D^{\pm,\mathcal W'}$, without $n^{-9}$.

*Proof.* Let there be a decoupling block on each side of $J$ inside $\mathcal W$, with observations $\tau_1,\tau_2$. Both problems have forced knots there with the same counts. The cost is additive. So the restrictions of the minimizers to $[\tau_1,\tau_2]$ are in both cases exactly the minimizers of the problem on $[\tau_1,\tau_2]$. $\square$

**Lemma 3 (envelopes).** For a block $j$ of the row and every $q$, $\|D_*^{+}(j)\|_q\le C_q\sqrt{y_j}$, also for window problems. For an A-block $\sqrt{y_j}\le C\int_j\lambda_n^{2/3}du$, and always $D_*^+(J)\le N(J)$.

*Proof.* This is "Moments" in [T, section 5], with [V, Lemma 1] for general $q$. For an A-block $y_j\asymp\lambda^{2/3}$ and the $u$-length is $\asymp\lambda^{-1/3}$. $\square$

**Lemma 4 (concentration).** Let $J_1,J_2,\dots$ be disjoint cells, at most $n^2$ of them, such that each cell lies in at most $C_0$ consecutive blocks, and each block meets at most $C_0$ cells. Leave out the first and the last $r_n=\lceil\log^3n\rceil$ blocks of the row. Let $\mathcal W_i$ consist of the $r_n$ blocks on each side of $J_i$ and the blocks that meet $J_i$. Fix $k$ and a sign. Then, in both models, for every $q$,
$$
\Pr\Bigl(\Bigl|\sum_iD_k^{\pm}(J_i)-\sum_i\mathbb E D_k^{\pm,\mathcal W_i}(J_i)\Bigr|>n^{0.6}\Bigr)\le C_q\,n^{-q}+Cn^{-8} .
$$
*Here $\mathbb E$ is the mean in the Poisson model.* The blocks left out hold at most $n^{0.6}$ bins, with the same probability.

*Proof.* By Lemma 2 all $D^\pm_k(J_i)$ equal the window variables, off an event of probability $Cn(e^{-c\log^{3/2}n}+n^{-9})$. (There are at most $n$ blocks.) The window variables split into $C\log^3n$ classes of independent variables, with $\|D_k^{\pm,\mathcal W_i}(J_i)\|_q\le C_q\sum_{j\cap J_i\ne\emptyset}\sqrt{y_j}$. By Rosenthal's inequality the centered sum over a class has $q$-norm at most $C_q[(\sum_jy_j)^{1/2}+(\sum_jy_j^{q/2})^{1/q}]\le C_q\sqrt n$, for $q\ge2$. So the whole centered sum has norm at most $C_q\sqrt n\log^3n$. Use a large $q$ in Markov's inequality. The omitted blocks have $y_j\le Cn^{2/3}$ and total norm $C_qn^{1/3}\log^3n$. For fixed $n$ all probabilities grow by at most a factor $C\sqrt n$. $\square$

So only the means of window variables are left. They have three limits: $\lambda\to0$, $\lambda$ fixed, $\lambda\to\infty$.

## 4. Fixed $\lambda$: the stationary model

**Definition.** In $S(\lambda)$ let $J=\{0\le u<1\}$ and $\mathcal W_R=\{|u|\le R\}$. By Lemma 2 $\mathbb ED_k^{\pm,\mathcal W_R}(J)$ is a Cauchy sequence as $R\to\infty$ (use Hölder and $D\le N(J)$). Let $\psi_k^\pm(\lambda)$ be the limit, and $\psi^\pm=\psi^\pm_*$. By scale invariance every other unit cell gives the same.

**Lemma 5 (uniqueness).** For almost every $\lambda>0$ the following holds almost surely in $S(\lambda)$. Let $a<b$ be two observations, each with a prescribed count (left or right). Any two minimizers of the problem on $[a,b]$ without empty bins have the same sequence of bin counts.

*Proof.* The idea is that of Step 1 to Step 4 of Proposition A in [count-gap-referee.md](../reviews/count-gap-referee.md). There the density varies and here $\lambda$ varies. I write the proof out.

*Step 1 (one bin).* Let $g(x)=\frac\lambda x$. A bin $[a,b)$ with $c\ge1$ observations has $H=\frac c{b-a}$, $\bar g=\frac1{b-a}\int_a^bg$, and cost $e=\frac{c^2}{b-a}-2c\bar g$. Then $\partial_ae=E_l$ and $\partial_be=-E_r$ with
$$
E_l=H^2-2H\bar g+2Hg(a),\qquad E_r=H^2-2H\bar g+2Hg(b).
$$
As $g$ is convex, $\partial_aE_r=\frac{2H}{b-a}(H+g(a)+g(b)-2\bar g)>0$. $E_r\to\infty$ as $a\uparrow b$, and $E_r\to-\infty$ as $a\downarrow0$. So for each $b,c$ and each real $E$ there is exactly one $a\in(0,b)$ with $E_r=E$.

*Step 2 (chains).* Let $\mathbf c=(c_1,\dots,c_r)$, all $c_i\ge1$. Start at $b=1$ with $E_r=e$ in the last bin. Go to the left, and ask that $E$ is continuous at each knot. This gives a chain, by step 1. Its left end $g_{\mathbf c}(\lambda,e)\in(0,1)$ is real analytic on $(0,\infty)\times\mathbb R$, by the implicit function theorem. By scaling, a chain with right end $b$ and energy $E$ there has the left end $b\,g_{\mathbf c}(\lambda,b^2E)$.

*Step 3 (different counts give different functions).* Let $\mathbf c\ne\mathbf c'$ have the same sum $S$. Suppose $g_{\mathbf c}\equiv g_{\mathbf c'}$. Step 1 and the construction also work for $\lambda$ in a real neighbourhood of 0, if $e$ stays in a compact subset of $(S^2,\infty)$. (For $e\le S^2$ the chain leaves $(0,1)$ at $\lambda=0$.) For small $\lambda>0$ it is the chain of step 2, since the left end in step 1 is unique. For $\lambda=0$ all heights are $\sqrt e$ and $g_{\mathbf c}(0,e)=1-S/\sqrt e$. This is strictly increasing in $e$. So for $l$ in a compact subinterval of $(0,1)$ and small $\lambda$ there is an analytic $e_{\mathbf c}(\lambda,l)$ near $S^2/(1-l)^2$ with $g_{\mathbf c}(\lambda,e_{\mathbf c})=l$, and $e_{\mathbf c}=e_{\mathbf c'}$.
Let $W_{\mathbf c}(\lambda,l)$ be the cost of this chain on $[l,1]$. On $[a,b]$ the cost is $b^{-1}W_{\mathbf c}(\lambda,a/b)$. Its derivative in $b$ at $b=1$ is $-e_{\mathbf c}$, since the chain is stationary at its inner knots. So $\partial_l(l\,W_{\mathbf c})=e_{\mathbf c}$. Hence $l\,(W_{\mathbf c}-W_{\mathbf c'})$ does not depend on $l$.

*Expansion in $\lambda$.* Write $g=\lambda\varphi$, $\varphi(x)=\frac1x$, $h=1-l$, and $h_i,\bar\varphi_i$ for the length and the mean of $\varphi$ of bin $i$. The cost is
$$
\sum_ih_i(H_i-\lambda\bar\varphi_i)^2-\lambda^2\sum_ih_i\bar\varphi_i^2 .
$$
The first sum is at least $\frac1h(S-\lambda\log\frac1l)^2$, with equality if all $H_i-\lambda\bar\varphi_i$ are equal. This holds for a choice of knots within $O(\lambda)$ of $t_i=l+hs_i$, $s_i=\frac1S\sum_{j\le i}c_j$. The stationary chain is within $O(\lambda^2)$ of this choice, because the second sum has the factor $\lambda^2$ and the first is strictly convex near it. So
$$
W_{\mathbf c}=\frac1h\Bigl(S-\lambda\log\frac1l\Bigr)^2-\lambda^2K_{\mathbf c}(l)+O(\lambda^3),\qquad K_{\mathbf c}(l)=\sum_{i=1}^r\frac{\log^2(t_i/t_{i-1})}{t_i-t_{i-1}} .
$$
So $l(K_{\mathbf c}-K_{\mathbf c'})$ is constant on $(0,1)$. As $l\to1$ both $K$ tend to 0. So $K_{\mathbf c}\equiv K_{\mathbf c'}$. With $\tau=\frac l{1-l}\in(0,\infty)$
$$
(1-l)K_{\mathbf c}=\sum_i\frac1{s_i-s_{i-1}}\log^2\frac{\tau+s_i}{\tau+s_{i-1}} .
$$
Continue this analytically in $\tau$ through the upper half plane to the real axis. At $\tau=-s_i$ it behaves like $\bigl(\frac1{s_i-s_{i-1}}+\frac1{s_{i+1}-s_i}\bigr)\log^2(\tau+s_i)$, for $0<i<r$. At other points of $(-1,0)$ it is bounded. So the sets $\{s_i\}$ agree and $\mathbf c=\mathbf c'$, a contradiction.

*Step 4 (good $\lambda$).* So for $\mathbf c\ne\mathbf c'$ with equal sums the zero set of $g_{\mathbf c}-g_{\mathbf c'}$ is a null set in the plane. By Fubini, for almost every $\lambda$ the set $\{e:g_{\mathbf c}(\lambda,e)=g_{\mathbf c'}(\lambda,e)\}$ is a null set, for all of the countably many pairs. Call these $\lambda$ *good*. For good $\lambda$ the image of this set under $e\mapsto g_{\mathbf c}(\lambda,e)$ is a null set too.

*Step 5 (ties).* Let $\lambda$ be good. Consider the observations $x_0<\dots<x_{N+1}$ in $[a,b]$, $x_0=a$, $x_{N+1}=b$. For fixed $N$ they have a joint density. For a count vector $\mathbf c$ let $V_{\mathbf c}(x_0,\dots,x_{N+1})$ be the least cost of a chain with these counts. It is attained and locally Lipschitz: short occupied bins are expensive, and the knots can be written as fixed fractions of their gaps. So it is differentiable almost everywhere. Compare an optimal chain with the chain in which the knot at $x_k$, if there is one, moves with $x_k$ and the other knots stay. This is allowed for both signs of the shift. So
$$
\partial_kV_{\mathbf c}=F_k,\quad1\le k\le N,\qquad \partial_{N+1}V_{\mathbf c}=-E_r(\text{last bin}),
$$
where $F_k$ is the derivative of the cost in the knot at $x_k$, and $F_k=0$ if there is none. If the knot has the left count, it may move to the left, so $F_k\le0$. If it has the right count, $F_k\ge0$. At knots inside gaps the derivative is zero.

Let $\mathbf c\ne\mathbf c'$, and let $Z$ be the set where both are optimal. At almost every point of $Z$ the two gradients agree. So the two chains $P,Q$ have the same $F_k$. Where $F_k\ne0$, both have a knot at $x_k$ with the same count, because the sign of $F_k$ tells the side. Cut at all these knots. On one of the parts, $[x_i,x_j]$, the counts of $P$ and $Q$ differ. There both are minimizers, and all inner knots are stationary. Apply the same argument to this part. The last energies agree. By step 2 $x_i/x_j$ lies in the null set of step 4. As $x_i/x_j$ has a density, $Z$ is a null set. $\square$

**Lemma 6.** For good $\lambda$ we have $\psi_k^+(\lambda)=\psi_k^-(\lambda)=:\psi_k(\lambda)$ for all $k\in\{*,1,2,\dots\}$, and $\sum_{k\ge1}\psi_k=\psi$. Let $\lambda_j\to\lambda$, with $\lambda$ good, be the values $\lambda_{n_j}(u_j)$ at places $u_j\to\infty$ of a critical end with $p_*<\infty$, and let $J_j=\{u_j\le u<u_j+1\}$, $\mathcal W_j=\{|u-u_j|\le R_j\}$, $R_j\to\infty$. Then $\mathbb ED_k^{\pm,\mathcal W_j}(J_j)\to\psi_k(\lambda)$. The same holds in $S(\lambda_j)$.

*Proof.* By Lemma 2 we may keep $R$ fixed and let $R\to\infty$ at the end. ($\lambda_{n_j}$ is within a constant factor of $\lambda$ on the window, so the number of blocks on each side is at least $c_\lambda R$.) Since $\frac{L'}L\to0$, $\lambda_{n_j}(u)\to\lambda$ uniformly on the window. So the point processes in the coordinate $u-u_j$ converge in total variation, and we may take the same points $\omega$ in both models, off an event of vanishing probability. At a pole reverse the direction of $u$. Lengths are the same up to scale. The masses $y$ of intervals converge uniformly.

*Empty bins.* $f$ is decreasing in $x$. If two neighbouring bins have heights $H_1<H_2$ (from left to right), merging them lowers the cost, by the split identity [T, (2.6)]. So heights do not increase to the right. A window minimizer has a bin of positive height after $\tau_2$ if there is a further observation in the window. So there are no empty bins before $\tau_2$.

*Limits.* Let $P_j$ be minimizers for the masses $y_j$, with $\omega$ fixed. Along a subsequence the knots and their counts converge to a minimizer $P$ for the limit masses. Occupied bins have lengths bounded below, so the sequence of occupied counts of $P_j$ is that of $P$ for large $j$. On the event that $S(\lambda)$ has decoupling blocks on both sides of $J$, all minimizers $P$ have the same counts between $\tau_1$ and $\tau_2$, by Lemma 5. So $D_k^{\pm,\mathcal W_j}(J_j)$ converges to the common value. Everything is bounded by $N(J)$. Use dominated convergence, then $R\to\infty$. With $P_j=P$ this gives $\psi^+_k=\psi^-_k$. $\square$

So $\psi_k$ is continuous at every good $\lambda$, and measurable. By Lemma 3
$$
\psi(\lambda)\le C\min(\lambda,\lambda^{2/3}). \tag{4.1}
$$

## 5. Small $\lambda$: the greedy rule

Here the natural coordinate is $y$, measured in the direction of growing $x$, also at a pole. The observations are a Poisson process of rate one in $y$. If $\lambda\le\epsilon$ on a window, then $d\log x=\frac{dy}\lambda$ gives
$$
\frac{x(y')}{x(y)}\ge e^{(y'-y)/\epsilon}\qquad(y<y'). \tag{5.1}
$$
**This is all that is used about the density.** $\lambda$ need not be nearly constant on the window.

**The greedy rule.** Start at $s$. The bin ends at the first $t>s$ at which the count $c$ of $(s,t]$ satisfies $1\le c\le2(t-s)$. Then start again at $t$. So the bin ends either at a time $t=s+\frac c2$ in a gap, or just after the first observation, if this comes later than $s+\frac12$.

**Lemma 7.** For a Poisson process of rate one the sizes of the greedy bins are iid with law $q$. Their lengths have mean $2e^{-1/2}$. So there are $\frac{\sqrt e}2$ bins per unit of $y$, and $\frac{\sqrt e}2q_k$ bins with $k$ observations.

*Proof.* The ends are stopping times, so sizes and lengths are iid. Let $s=0$. The first observation comes after $\frac12$ with probability $e^{-1/2}$. This gives size 1. Otherwise the size is the first $k\ge1$ with $N(\frac k2)=k$. For $k=1$ the probability is $\frac12e^{-1/2}$. Let $k\ge2$. Then $j=N(\frac12)\ge2$, and the walk $N(\frac i2)-i$, which goes down by at most one per step, has to go from $j-1$ to $0$ for the first time in $k-1$ steps. By the hitting time theorem this has probability $\frac{j-1}{k-1}\Pr(N(\frac{k-1}2)=k-j)$. Multiply by $\Pr(N(\frac12)=j)$ and sum over $j\ge1$. ($j=1$ gives zero.) Given $N(\frac k2)=k$ the number $j$ in the first of the $k$ cells is binomial with parameters $k,\frac1k$ and mean 1. So the sum of $\frac{j-1}{k-1}$ over all $j\ge0$ has mean zero, and
$$
q_k=\Pr\bigl(N(\tfrac k2)=k\bigr)\cdot\frac1{k-1}\Bigl(1-\frac1k\Bigr)^k=e^{-k/2}\frac{(k/2)^k}{k!}\cdot\frac{(k-1)^{k-1}}{k^k}.
$$
($(k-1)^{k-1}$ is the number of prime parking functions of length $k$.)

*Sum and mean.* Let $\mathcal T(z)=\sum_{k\ge1}k^{k-1}\frac{z^k}{k!}=ze^{\mathcal T(z)}$. Then $\sum_{k\ge1}(k-1)^{k-1}\frac{z^k}{k!}=1-e^{-\mathcal T(z)}$. (Both sides vanish at $0$. The derivative of the right side is $e^{-\mathcal T}\mathcal T'=\frac1{1-\mathcal T}=\sum_{j\ge0}\frac{j^jz^j}{j!}$, which is that of the left side.) At $z=\frac12e^{-1/2}$ we have $\mathcal T=\frac12$. So $\sum q_k=e^{-1/2}+1-e^{-1/2}=1$. In particular the size is finite. The mean is $e^{-1/2}+z\,\frac d{dz}(1-e^{-\mathcal T})=e^{-1/2}+\frac z{1-\mathcal T}=2e^{-1/2}$. The mean length is the mean size, by Wald's identity, or by $\int_{1/2}^\infty te^{-t}dt+\frac12e^{-1/2}=2e^{-1/2}$. The last claim is the law of large numbers for renewals. $\square$

**Lemma 8 (greedy rule at decoupling blocks).** Let a window have $\lambda\le\epsilon<\kappa_0$, and let $\tau$ be the observation of a decoupling block. Then every greedy sequence started in the window before this block ends a bin just after $\tau$.

*Proof.* The block begins at $y=x_1$ (in the coordinate $y$). It has no observation on a stretch of length $G$, then the only observation $\tau$ within the next unit, and $N(l,x_1)\le\frac32y(l,x_1)+B$ for all $l<x_1$ in the window, with $G\ge2B+8$ [T, section 4]. Let the greedy bin that contains $x_1$ start at $s$ and have $c\ge1$ observations at $x_1$. At $t\ge x_1$ in the gap $c\le2(t-s)$ holds as soon as $\frac32(x_1-s)+B\le2(x_1-s)+2(t-x_1)$, so for $t\ge x_1+\frac B2$. So this bin ends before $x_1+\frac B2$. The next bin, or the one with $c=0$, has $\tau$ as first observation, at distance more than $\frac12$ from its start. So it ends just after $\tau$. $\square$

**Lemma 9 (minimizers are greedy).** Let $\tau_1<\tau_2$ be the observations of two decoupling blocks. For almost every configuration $\omega$ of the observations in $[\tau_1,\tau_2]$ there is $\epsilon_0(\omega)>0$ such that, whenever (5.1) holds with $\epsilon<\epsilon_0(\omega)$, every minimizer of the problem between the right counts at $\tau_1$ and $\tau_2$ has the greedy sequence of bin counts.

*Proof.* Write $T$ for the $y$-length and $N$ for the number of observations. For almost every $\omega$ no observation lies at $s+\frac k2$ for a greedy start $s$ and an integer $k$. Go through the finitely many greedy bins from left to right. Suppose that a minimizer $P$ has a knot $s'$ within $\eta$ of the greedy start $s$, with the same count to the left of it. (The $\eta'$ below is the $\eta$ of the next bin, and each step needs $\eta$ small against $\eta'$. There are finitely many greedy bins, so choose these numbers from the last bin backwards. At the start $s'=s$.) Let $t^*$ be the greedy end and $c^*$ the greedy size. Fix a small $\eta'$ such that there is no observation in $(t^*,t^*+\eta']$, and none in $[t^*-\eta',t^*)$ if $t^*=s+\frac{c^*}2$. Let $[l,t)$ be the next occupied bin of $P$, $l\ge s'$. If $t^*=\tau_2$ there is one observation left, and nothing to prove. Otherwise compare $P$ with the partition $Q$ that has the same knots up to $s'$, and then the bins $[s',t')$ and $[t',\tau_2)$, $t'=t^*+\frac{\eta'}4$.

*Cost of $Q$ after $s'$.* The first bin has $c^*<2(t'-s')$ and costs at most $-\frac\delta{x(t')}$, $\delta=\delta(\omega,\eta')>0$. The second costs at most $\frac{N^2}{x(\tau_2)-x(t')}\le\frac{N^2}{x(t')}\bigl(e^{(\tau_2-t')/\epsilon}-1\bigr)^{-1}$. So the sum is at most $-\frac\delta{2x(t')}<0$ for small $\epsilon$.

*All bins of $P$.* A bin $[a,b)$ costs at least $-\frac{(b-a)^2}{x(b)-x(a)}$ (with $b-a$ measured in $y$), since $c^2-2cy\ge-y^2$. By (5.1) $x(b)-x(a)\ge x(a)\frac{(b-a)^2}{2\epsilon^2}$. So it costs at least $-\frac{2\epsilon^2}{x(a)}$.

*Case 1: $t\le t^*-\eta'$, or $t<t^*$ if $t^*$ is an observation.* The second is impossible for an occupied bin. In the first the count $c\ge1$ of $[l,t)$ is that of $(s',t)$ and exceeds $2(t-s')$ by at least some $\delta_1(\omega,\eta')>0$, because the greedy bin has not ended. So this bin costs at least $\frac{\delta_1}{x(t)}$, and all later bins of $P$ cost together at least $-\frac{2N\epsilon^2}{x(t)}$. So $P$ has positive cost after $s'$, and $Q$ is cheaper.

*Case 2: $t\ge t^*+\eta'$.* If $l\le t^*+\frac{\eta'}2$, then the bin costs at least $-\frac{T^2}{x(t)-x(l)}\ge-\frac{2T^2}{x(t^*+\eta')}$. If $l>t^*+\frac{\eta'}2$, it costs at least $-2\epsilon^2/x(t^*+\frac{\eta'}2)$. So all bins of $P$ after $s'$ cost at least $-\frac{C(\omega)}{x(t^*+\eta'/2)}\ge-\frac{C(\omega)}{x(t')}e^{-\eta'/(4\epsilon)}$. Again $Q$ is cheaper.

So $t^*-\eta'<t<t^*+\eta'$. No observation lies between $t$ and $t^*$, except that $t^*$ may be an observation, and then $t\ge t^*$ has its right count. So the bin has $c^*$ observations, and $t$ takes the place of $s'$ for the next bin. $\square$

**Lemma 10.** Let $J_j$ be cells of $y$-length one in critical ends (or in models $S(\lambda_j)$), and $\mathcal W_j$ windows of $y$-length $R_j\to\infty$ on each side of $J_j$, with $\sup_{\mathcal W_j}\lambda\to0$. Then $\mathbb ED_k^{\pm,\mathcal W_j}(J_j)\to\frac{\sqrt e}2q_k$ for every $k\ge1$, and $\mathbb ED_*^{\pm,\mathcal W_j}(J_j)\to\frac{\sqrt e}2$. So $\psi_k^\pm(\lambda)/\lambda\to\frac{\sqrt e}2q_k$ and $\psi^\pm(\lambda)/\lambda\to\frac{\sqrt e}2$ as $\lambda\to0$.

*Proof.* Keep $R$ fixed first. In the coordinate $y$ the observations are the same Poisson process for all $j$. Cut the blocks from the left end of the window. They are full B-blocks, and in the coordinate $y$ neither they nor their events depend on $j$. Let there be decoupling blocks on both sides of $J$. By Lemmas 8 and 9 the counts between $\tau_1$ and $\tau_2$ are those of the greedy sequence through $\tau_1$ and $\tau_2$, for large $j$. By Lemma 8 this greedy sequence does not depend on where it starts, if it starts before the first of these blocks. So its bins form a stationary process as $R\to\infty$, with the densities of Lemma 7. Dominate by $N(J)$.

*Last claim.* Here the cells have $u$-length one, so $y$-length $\lambda\to0$. Cut a cell $J$ of $y$-length one into such cells $J_i$ (and at most one shorter cell). On the event above all minimizers have the same counts between $\tau_1$ and $\tau_2$. So $D_k^+(J_i)=D_k^-(J_i)$, and these add up to $D_k(J)$. Off this event $\sum_iD_k^+(J_i)\le N(J)$. So $\frac1\lambda\psi_k^\pm(\lambda)=\mathbb ED_k^\pm(J)+o(1)$. $\square$

## 6. Large $\lambda$: the Brownian scale

**Lemma 11.** Let $J_j$ be A-blocks at places $x_j$ with $\lambda_j\to\infty$, in critical ends with $\theta\to1$ along the sequence, or in models $S(\lambda_j)$. Let $\mathcal W_j$ contain $R_j\to\infty$ blocks on each side. Then for every $k\ge1$
$$
\lambda_j^{-1/3}\,\mathbb ED_*^{\pm,\mathcal W_j}(J_j)\to\kappa L_A,\qquad \lambda_j^{-1/3}\,\mathbb ED_k^{\pm,\mathcal W_j}(J_j)\to\kappa L_A\,p_k .
$$
So $\psi^\pm(\lambda)\sim\kappa\lambda^{2/3}$ and $\psi_k^\pm(\lambda)\sim\kappa p_k\lambda^{2/3}$ as $\lambda\to\infty$.

*Proof.* By Lemmas 2 and 3 let $R$ be fixed first. *Local units:* length $\ell=x\lambda^{-1/3}$, $\mathsf N=\lambda^{2/3}$ observations per unit, height $\sqrt{\mathsf N}$ for $W=N-y$, cost $nf(x)$. The block has $L_A$ units. In these units the rate, divided by $\mathsf N$, tends to 1 uniformly on the window. The slope of $nf$ tends to $-1$ uniformly, by [T, (3.1)] and its derivation: $\varphi'=-\theta(u)\frac{f(u)}{f(x)}\frac xu$, and the window has length $O_R(\lambda^{-1/3}x)$.

*Count.* This is the window limit of [D, section 8]. It says that for every minimizer $\mathsf N^{-1/2}D_*(P;J)$ converges in law to $\mu^A(J)$, the local time at 0 of the difference of a Brownian path and its optimal curve, with all moments, and that $\mu^A\to\mu$ as the window grows. It is stated for a fixed density. Its proof uses the density through the two uniform limits just named, and in one more place: two robust crossings in one bin give a cheaper partition. There [D] uses lower bounds for $|f'|$ in raw units, which are not uniform along a tail. Here the minimizers are exact, so any positive gain is enough, and it is enough that $f$ is strictly decreasing on the window. (Between the crossings the fitted count meets the empirical count in a gap. A cut slightly to the left of this place gains, by the split identity.) The [referee's report](../reviews/contents-tame-referee.md), findings 1 and 3, has the argument and the list of all uses.

*The constant.* Let $g_R$ be the limit of $\mathsf N^{-1/2}\mathbb ED_*^{\pm,\mathcal W}(J)$ for windows of $R$ blocks on each side. It is a functional of Brownian motion only, so it is the same for all densities. By Lemmas 2 and 3 $g_R$ converges to some $g$ as $R\to\infty$, and the difference to larger windows is at most $Ce^{-c\sqrt R}\sqrt{\mathsf N}$, uniformly in $j$. For the density $\frac12+x$ on $[0,1]$ the sum over the blocks gives $\mathbb Em\sim\frac g{L_A}I(f)n^{2/3}$. By [L, Theorem A] it is $\kappa I(f)n^{2/3}$. So $g=\kappa L_A$, and the first limit holds for the greatest and for the least count.

*Contents.* This is the proof of [B, sections 3 to 7] on one window. I state what replaces what. Write $\mathsf L=\log\mathsf N$. The time is $y$. The window has $y$-length at most $C_R\mathsf N$. $u=B-y$, where $B$ is the fitted count.

* *Energy.* $\mathcal E=\int(u')^2dy$ is, up to a factor 2, the cost of the window minimizer in units $nf(x)$, bias included. Bins of unit length give a bound $\mathcal E\le Y_R$ with $\|Y_R\|_q\le C_{q,R}$ for every $q$.
* *Time in a tube.* [B, Lemma 2] with one root, the window: $\sup_P|\{y:|W-u|\le r\}|\le r\sqrt{\mathsf N}\,Y'_R$ with $\mathbb EY'_R\le C_R$, for $r\ge1$. The number of selected cells is random, at most $1+2\mathcal E$. Use Hölder's inequality with $\mathbb E\mathcal E\le C_R$.
* *Blocks.* $b=\lceil\mathsf L^8\rceil$, $\delta=\frac1b$. The events (5.1), (6.1) and (7.1) of [B] hold with $\mathsf L$ in place of $\log n$, off an event of probability $\mathsf N^{-10}$. There are at most $C\mathsf N^4$ pairs of a block and a level, because $|W|\le C_R\mathsf N$. On the exceptional event use $D_k\le N(\mathcal W)$.
* *Forced contact.* [B, Lemma 1] needs that the means of $f$ on the two parts of a bin differ with a definite sign. $f$ is strictly decreasing on the window.
* *Result.* As in [B, (7.2)], with at most $Cb$ bins lost at each end of $J$, uniformly over minimizers $P$ of the window problem
$$
|D_k(P;J)-p_kD_*(P;J)|\le C\Bigl\{\mathcal E\,\frac{b^2}{\delta^2}+\mathcal J\,(b\delta+\mathsf L)+\sqrt{\mathcal J\,\mathsf L\,(D_*(P;J)+1)}+b\Bigr\},
$$
  where $\mathcal J\le1+\frac Cb\sqrt{b\mathsf L}\,\sqrt{\mathsf N}\,Y'_R$ is the number of active blocks. The mean of the right side is at most $C_R(\mathsf L^{32}+\sqrt{\mathsf N}\,\mathsf L^{-5/2}+\sqrt{\mathsf N}\,\mathsf L^{-5/4})=o(\sqrt{\mathsf N})$, by Lemma 3 and the Cauchy-Schwarz inequality.

So the second limit follows from the first. The last claim is the case $S(\lambda)$: a block has $u$-length $L_A\lambda^{-1/3}(1+o(1))$. $\square$

## 7. Proof of Theorems 1 and 3

**Step 1 (what does not matter).** Let $\mathcal O$ be the union of the rows of the heavy ends. The rest of the line consists of the cores, which hold at most $C\log^6n$ observations off an event of probability $Cn^{-9}$, and of finitely many intervals on which (T) holds, by section 2. For such an interval $R$ [L, Lemma 7] gives $m_R\le Cn^{2/3}$ almost surely for large $n$, and off an event of probability $C_qn^{-q}$. (The proof uses only the pieces inside $R$.) At most two bins are unbounded.

So by Lemma 4 it suffices to find the sums of means in the rows, up to errors that are small against the total, if the total is larger than $n^{2/3}$ in order.

**Step 2 (three regions of a row).** Let $0<\epsilon<1<M$, $M>2\kappa_0$. $L$ is increasing far out. Define $u_M<u_\epsilon$ by $\lambda_n(u_M)=M$ and $\lambda_n(u_\epsilon)=\epsilon$. Write $a_n$ for the solution of $L(a)=n$, and $G(u)=\int_u^\infty\frac{dv}{L(v)}$.

The window means of Lemma 4 have $r_n\to\infty$ blocks on each side, so Lemmas 6, 10 and 11 apply to them.

| Region | Cells | Mean number of bins |
|---|---|---|
| I: $\lambda\ge M$ | the A-blocks | at most $C\int\lambda_n^{2/3}du$, by Lemma 3 |
| II: $\epsilon\le\lambda<M$ | unit intervals of $u$ | at most $\lambda_n$ per cell, up to a factor |
| III: $\lambda<\epsilon$ | unit intervals of $y$ | at most the expected number of observations |

Each cell meets at most $C(\epsilon,M)$ blocks and conversely. So Lemma 4 applies for fixed $\epsilon,M$. Cells at the borders of the regions, up to $R$ blocks, are negligible.

**Step 3 (Karamata).** $L$ is regularly varying with index $p_*\in[1,\frac32]$. So
$$
u_M\sim M^{-1/p_*}a_n,\qquad u_\epsilon\sim\epsilon^{-1/p_*}a_n,\qquad a_n=n^{1/p_*+o(1)},
$$
and for $n\to\infty$

* (K1) if $p_*<\frac32$: $\displaystyle n^{2/3}\int_1^{u_M}L^{-2/3}du\sim\frac{M^{2/3-1/p_*}}{1-\frac23p_*}\,a_n$,
* (K2) if $p_*>1$: $\displaystyle n\,G(u_\epsilon)\sim\frac{\epsilon^{1-1/p_*}}{p_*-1}\,a_n$,
* (K3) if $p_*=1$: $n\,G(a_n)/a_n\to\infty$, and $G(u_\epsilon)\sim G(a_n)$,
* (K4) if $p_*=\frac32$ and $\int^\infty L^{-2/3}=\infty$: $\displaystyle n^{2/3}\int_1^{a_n}L^{-2/3}du\Big/a_n\to\infty$, and $a_n$ may be replaced by $u_M$ in the integral.

**Step 4 ($p_*=\frac32$).** By (K2) regions II and III have at most $C_Ma_n$ observations in the mean. By (K4) this is $o(A_n)$, $A_n=\kappa n^{2/3}\int_1^{a_n}L^{-2/3}du$. In region I Lemma 11 holds uniformly: for each $\eta>0$ there are $M$, $R$, $u_0$ such that for all blocks with $\lambda\ge\frac M2$ and $u\ge u_0$ the window means differ from their limits by at most the factor $1\pm\eta$ (for $D_k$, by at most $\eta\lambda^{1/3}$). Otherwise there would be a sequence that violates Lemma 11. The block at $u$ has $\kappa L_A\lambda^{1/3}=(1+o(1))\,\kappa\int_{\rm block}\lambda^{2/3}du$. The part $u<u_0$ gives $O(n^{2/3})=o(A_n)$. So
$$
\sum\mathbb ED_*^\pm\sim A_n,\qquad\sum\mathbb ED_k^\pm=(p_k+o(1))A_n .
$$

**Step 5 ($1<p_*<\frac32$).** By (K1) and (K2) regions I and III have at most $\delta(\epsilon,M)\,a_n$ bins in the mean for large $n$, where $\delta\to0$ as $\epsilon\to0$, $M\to\infty$. In region II put $u=a_nv$. Then $\lambda_n(a_nv)\to v^{-p_*}$ uniformly on compact subsets of $(0,\infty)$. By Lemma 6 the mean for the unit cell that contains $a_nv$ tends to $\psi_k(v^{-p_*})$, for almost every $v$, since the map $v\mapsto v^{-p_*}$ preserves null sets. These means are bounded by $C_M$. By dominated convergence in $v$
$$
\frac1{a_n}\sum_{\rm II}\mathbb ED_k^\pm\to\int_{M^{-1/p_*}}^{\epsilon^{-1/p_*}}\psi_k(v^{-p_*})\,dv=\frac1{p_*}\int_\epsilon^M\psi_k(s)\,s^{-1/p_*-1}ds .
$$
Let $\epsilon\to0$, $M\to\infty$. The integral converges by (4.1): at $\infty$ because $\frac23<\frac1{p_*}$, at $0$ because $\frac1{p_*}<1$. For $k=*$ the limit is $C_{p_*}$. It is positive by Lemma 10.

**Step 6 ($p_*=1$).** By (K1) and (K3) regions I and II have $O_{\epsilon,M}(a_n)=o(nG(a_n))$ bins in the mean. In region III $\lambda\le2\epsilon$ on every window of fixed radius $R$, for large $n$. By Lemma 10, applied as in step 4, each cell of $y$-length one has mean $\frac{\sqrt e}2q_k+o(1)$, with an error that tends to zero as $\epsilon\to0$, uniformly for $n\ge n_0(\epsilon)$. The region has $y$-length $nG(u_\epsilon)\sim nG(a_n)$. So $\sum\mathbb ED_*^\pm\sim\frac{\sqrt e}2nG(a_n)$ and $\sum\mathbb ED_k^\pm=(q_k+o(1))\frac{\sqrt e}2nG(a_n)$.

**Step 7 (several ends).** A heavy end with index $p_*$ has $n^{1/p_*+o(1)}$ bins. So the ends with $p_*>p(f)$ have a smaller order than the leading ones. If $p(f)=\frac32$ all heavy ends are leading. By steps 4 to 6 the total of the leading ends is of larger order than $n^{2/3}$. So the errors $n^{0.6}$ of Lemma 4 and $Cn^{2/3}$ of step 1 are negligible. All leading ends have the same law $\pi^{(p)}$, so their weights do not matter for the shares.

**Step 8 (all minimizers, almost surely).** For every minimizer $P$, $\sum_iD_k^-(J_i)\le D_k(P;\mathcal O)\le\sum_iD_k^+(J_i)$, up to the omitted cells. Lemma 4 and steps 1 to 7 give, for each fixed $k$ and $k=*$ and each $\eta>0$: off an event of probability $Cn^{-2}$ all minimizers satisfy $|D_k(P)-\pi_k A_n|\le\eta A_n$ and $|m(P)-A_n|\le\eta A_n$ for large $n$, where $A_n$ is the right side in Theorem 3. By Borel and Cantelli this holds almost surely for large $n$. So $D_k(P)/m(P)\to\pi_k$ for each $k$, uniformly in $P$. Both are probability vectors in $k$, so the convergence is in total variation. Since $m\le n$, the event of probability $Cn^{-2}$ adds $o(1)$ to the mean of $m/A_n$. This is the convergence in $L^1$. (The referee notes that the same argument gives $L^r$ for $r\le20$.) $\blacksquare$

**Continuity in $p$.** For $1<p<\frac32$ use (4.1) and dominated convergence. As $p\downarrow1$, $\int_0^1\psi(s)s^{-1/p-1}ds\to\infty$ and the integral over $(1,\infty)$ stays bounded. So only $s\to0$ counts, where $\psi_k/\psi\to q_k$. As $p\uparrow\frac32$ only $s\to\infty$ counts, where $\psi_k/\psi\to p_k$. So $\pi^{(p)}\to q$ and $\pi^{(p)}\to$ Borel(1). $\square$

## 8. Numerics

Scratch programs, not kept in the project. The optimizer is a shortest path over all observations, with both counts, and a grid of free knots. The free knots are then refined: each is moved to its local optimum, and new ones are offered at all places where the fitted line meets the empirical count (without this step large $\lambda$ gives far too few singletons). The recursion runs from large to small $x$ and is scaled by $x$. It is a heuristic optimizer. For $\lambda=0.3,1,3$ and $100$ finer grids and more refinements changed the counts by at most 2 percent.

**The stationary model.**

| $\lambda$ | $\psi/\lambda$ | $\psi/\lambda^{2/3}$ | $k=1$ | 2 | 3 | 4 | 5 | $>5$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| limit $0$ (Lemma 10) | 0.8244 | | 0.9098 | 0.0460 | 0.0186 | 0.0095 | 0.0055 | 0.0106 |
| 0.001 | 0.822 | | 0.908 | 0.050 | 0.017 | 0.009 | 0.005 | 0.012 |
| 0.02 | 0.820 | | 0.906 | 0.049 | 0.019 | 0.010 | 0.006 | 0.011 |
| 0.2 | 0.779 | | 0.872 | 0.072 | 0.023 | 0.012 | 0.007 | 0.014 |
| 0.8 | 0.682 | | 0.774 | 0.138 | 0.039 | 0.018 | 0.010 | 0.021 |
| 3 | 0.524 | 0.76 | 0.583 | 0.219 | 0.094 | 0.045 | 0.022 | 0.037 |
| 12 | 0.343 | 0.79 | 0.428 | 0.194 | 0.117 | 0.075 | 0.051 | 0.135 |
| 50 | 0.207 | 0.76 | 0.364 | 0.152 | 0.095 | 0.067 | 0.051 | 0.272 |
| 400 | 0.092 | 0.68 | 0.328 | 0.133 | 0.077 | 0.055 | 0.038 | 0.369 |
| limit $\infty$ (Lemma 11) | | $\kappa$ | 0.3679 | 0.1353 | 0.0747 | 0.0488 | 0.0351 | 0.3382 |

There are at least 17000 bins in each row, except about 3000 for $\lambda=0.001$. $\kappa$ is $0.52\pm0.04$ by [local-model.md](local-model.md). The approach is slow, as in the earlier simulations for linear densities. At $\lambda=400$ the shares are still below the Borel shares. This does not test the limit well.

**The laws $\pi^{(p)}$,** from these values, interpolated in $\log\lambda$. Above $\lambda=400$ I used $\psi=\kappa\lambda^{2/3}+b\lambda^{1/3}$ with $\kappa=0.52$ and a fitted $b$. The values $\kappa=0.48$ and $0.56$ change the shares by at most $0.003$ for $p=1.2$ and $0.005$ for $p=1.4$. They change $C_p$ by $0.05$ and $0.4$.

| $p$ | $C_p$ | $k=1$ | 2 | 3 | 4 | 5 | $>5$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 (sparse law) | | 0.910 | 0.046 | 0.019 | 0.010 | 0.005 | 0.011 |
| 1.05 | 18.7 | 0.848 | 0.067 | 0.029 | 0.016 | 0.010 | 0.031 |
| 1.1 | 10.7 | 0.789 | 0.085 | 0.038 | 0.021 | 0.013 | 0.054 |
| 1.2 | 7.4 | 0.680 | 0.111 | 0.052 | 0.031 | 0.020 | 0.106 |
| 1.25 | 7.2 | 0.629 | 0.120 | 0.058 | 0.035 | 0.024 | 0.135 |
| 1.3 | 7.5 | 0.578 | 0.126 | 0.063 | 0.039 | 0.026 | 0.167 |
| 1.4 | 10.9 | 0.479 | 0.134 | 0.071 | 0.045 | 0.031 | 0.240 |
| $\ge1.5$ (Borel) | | 0.368 | 0.135 | 0.075 | 0.049 | 0.035 | 0.338 |

**Whole samples.** Density $\frac1{xL(\log x)}$ far out, Poisson model with this intensity times $n$, $L(u)=u^p$ for $u\ge1$, or $L(u)=u\log^2u$ for $u\ge e$. *Predicted* is $\int\psi_k(n/L(u))\,du$ over the whole range of $u$. It has no free parameter. The limit laws are reached only slowly, because the part with large $\lambda$ is not negligible at these $n$. The integral takes this into account.

| $L$ | $n$ | Samples | $m$, simulated | $m$, predicted | Share of singletons | Predicted | Share of $k=2$ | Predicted |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $u^{1.1}$ | 300 | 12 | 1826 | 1812 | 0.805 | 0.814 | 0.086 | 0.082 |
| $u^{1.25}$ | 1000 | 6 | 1505 | 1464 | 0.684 | 0.690 | 0.110 | 0.116 |
| $u^{1.25}$ | 3000 | 2 | 3659 | 3649 | 0.667 | 0.679 | 0.118 | 0.117 |
| $u^{1.4}$ | 10000 | 2 | 4253 | 4163 | 0.553 | 0.577 | 0.138 | 0.133 |
| $u\log^2u$ | 1000 | 12 | 391 | 371 | 0.674 | 0.680 | 0.120 | 0.114 |
| $u\log^2u$ | 10000 | 2 | 2553 | 2520 | 0.671 | 0.687 | 0.113 | 0.106 |
| pole, $u^{1.25}$ | 1000 | 6 | 1426 | 1464 | 0.696 | 0.690 | 0.115 | 0.116 |
| pole, $u^{1.1}$ | 300 | 6 | 1787 | 1812 | 0.813 | 0.814 | 0.083 | 0.082 |

Standard errors of $m$ are between 0.5 and 2 percent, by the variance theorem ($\operatorname{Var}m\approx0.35$ times the number of observations). The small excess at infinite ends and the small deficit at poles fit the slope near the inner end: $\theta=1+\frac pu$ in the first case and $1-\frac pu$ in the second.

*What failed.* A first program stored the costs as floating point numbers. It gave almost only singletons for $\lambda<2^{-13}$ and 7 percent too many bins in the first row. The costs underflow there, and ties were broken in a wrong way. With logarithms of the costs the numbers above came out. So simulations of such tails need care.

## 9. Quoted results, and how they are used

| Quoted | From | Status there | Hypotheses here |
|---|---|---|---|
| Theorems A and B | [L] | refereed | (T), checked in section 2, and $I(f)>0$ |
| Lemma 7, for a single interval | [L, section 5] | refereed | (T) on this interval |
| Lemmas 2, 4, 6 and the moments | [T, sections 2 to 5] | refereed | (R) with $a=\frac12$, $b=2$, near the end |
| No bin contains $K$ | [V, Lemma 5] | refereed | $f$ is $C^1$ and $ff'\ne0$ on $K$ |
| No bin reaches across a critical pole into the row | [U, Lemma 4] | [refereed](../reviews/unbounded-densities-referee.md). Needed for poles only, also at the end of the support if the other side is empty (there [T] suffices) | $\theta\to1$ |
| Window limit | [D, section 8] | refereed for a fixed density | rate and slope converge uniformly on the window, and $f$ is strictly decreasing there. **Used for a sequence of densities**, checked use by use in the [referee's report](../reviews/contents-tame-referee.md) |
| Borel law, sections 3 to 7 | [B] | refereed, the main theorem is in Lean | used on one window, see Lemma 11 |
| Constant $\kappa$ as mean local time | [L, Theorem A] | refereed | used for $\frac12+x$ only |
| Idea of Lemma 5 | [count-gap-referee.md](../reviews/count-gap-referee.md), Proposition A | checked in a second report | proof written out here |
| Karamata, Rosenthal, Rademacher, Wald, hitting time theorem | textbooks | standard | $L$ is regularly varying |

**Corrections to the plan that I was given.** The plan was right in all its limits. These points are sharper now.

* Small $\lambda$ needs no slow variation of $\lambda$ on the window. Only (5.1) is used. This matters for $p=1$, where $\lambda$ can change by large factors within one bin.
* $\psi(\lambda)/\lambda\to\frac{\sqrt e}2$, and $I(f)=\infty$ with $p=1$ gives $m\sim\frac{\sqrt e}2n\,P(X$ far out in the leading ends$)$.
* Ties: $\psi^+=\psi^-$ is proved for almost every $\lambda$. This is enough, because the limit is an integral over $\lambda$.
* Comparing two heavy ends needs no tameness of the quotient. Ends with a larger index have fewer bins by a power of $n$, and ends with the same index have the same law.

**Attempts to refute the lemmas.**

| Attack | Outcome |
|---|---|
| Lemma 9: a cheaper split inside a greedy bin, after dropping the first observations into their own bin | That bin has positive cost at a smaller $x$, which nothing later can pay. This is Case 1 |
| Lemma 9: wait for a larger gain | The gain is divided by a length that is larger by $e^{\eta'/\epsilon}$. Case 2 |
| Lemma 9: at $t^*$ in a gap the gain is zero | True. So the knot sits at distance of order $\lambda$ after $t^*$. $Q$ uses $t^*+\frac{\eta'}4$ |
| Lemma 8: the greedy sequence misses the forced knot | Then Lemma 9 would contradict [T, Lemma 4]. The left guard with the factor $\frac32<2$ excludes it |
| Lemma 5: $\mathbf c'$ is $\mathbf c$ in reversed order | The first two orders in $\lambda$ agree, the second differs, as the sets $\{s_i\}$ differ |
| Lemma 4: a few cells with $\lambda\sim n$ dominate | $y_j\le Cn^{2/3}$ and $\sum y_j\le n$, so the sum fluctuates by $\sqrt n$ only |
| Step 5: exceptional $\lambda$ | $\lambda_n(u)$ runs through all values, but the bad ones are a null set, and cell means are bounded |
| Several ends, one of them mild with many bins | At most $Cn^{2/3}$ bins, which is of smaller order if $I(f)=\infty$ |
| $L$ not definable, because $\exp$ is not | The structure can be enlarged. Without $\exp$ there is no critical end, but this is not needed |

**Weakest points, as named before the referee's report.** The report confirms all three, the first with the repairs above.

1. Lemma 11, count: the window limit of [D] for sequences of densities. It carries the constant $\kappa$ for $p=\frac32$ and the behaviour of $\psi$ at infinity. The case $1<p<\frac32$ needs only the upper bound (4.1), and $p=1$ does not need it at all.
2. Lemma 5, step 5: the derivative of $V_{\mathbf c}$ and the cut at knots with $F_k\ne0$.
3. Lemma 1 at poles, which rests on [U, Lemma 4].

## 10. What is open

* Uniqueness of the minimizer in $S(\lambda)$ for **every** $\lambda$, and whether $\psi$ is continuous everywhere. Not needed here. (*Later:* both hold for every $\lambda$. The proof is in section 9 of [one-formula.md](one-formula.md) and in Lean.)
* Any formula for $\psi(\lambda)$ or $\pi^{(p)}$ for $1<p<\frac32$.
* Rates. The simulations suggest that the limits are reached slowly.
* The law of neighbouring bins. In the sparse limit they are independent, by Lemma 7. For $1<p<\frac32$ the limit is a mixture over $\lambda$, so I expect that neighbours are dependent. Not worked out.
* Densities that are not tame. The proof uses three facts at the heavy ends: $f$ is $C^1$, $\frac{L'}L\to0$, and $L$ is regularly varying. Elsewhere it uses (T). So a version with these hypotheses in place of tameness should hold with the same proof. I did not write it out. For staircase tails [C, Proposition 3] the count is different, and I expect other laws.
* Step densities. For them $m^-$ and $m^+$ have different orders, so there is no common law.
