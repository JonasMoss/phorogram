# Sharp rules without a pilot, for every order

*Written by an AI agent. No human has read this. Another AI agent refereed it and found no error in the theorems. Its objections are worked in, but these repairs have not been reread. No literature check was done, so nothing here is claimed to be new.*

## The answer

Is there a rule that computes no pilot and still matches the [oracle with hindsight](../../hindsight.md) for $s\ge2$? [Section 6 of learning](../../learning.md#6-rules-without-a-pilot) leaves this as a conjecture.

**Yes, for separate pieces of every order $s\ge1$ and every density in $H^s$.** The [rule with $\epsilon$](#2-the-conjectured-rule) that was conjectured there does it, if the blocks grow and $\epsilon\to0$, both slowly. How slowly may depend on $f$.

There is also a simpler rule, without $\epsilon$. Compare each fit with *its own* smoother part, and take the one that is closest to it:
$$\min_V\|\hat g_V-Q\hat g_V\|^2=\min_V\min_{q}\|\hat g_V-q\|^2,$$
where $q$ runs over the separate polynomials of degree $s$ on $m$ long blocks. To stop the fit from being flat, each block must be cut in at least $t$ equal parts. The sample chooses $m$ and $t$ through one number, and then nothing depends on $f$. But that choice hides a pilot, see below.

The proof for this rule is short, since the prescribed cuts make the implied pilot right by themselves: $\hat g_V$ has the moments of the sample on each part, and these determine a polynomial of degree $s$ on the block up to a factor $1\pm t^{-s}$.

| | Result | Status |
|:--|:--|:--|
| [Theorem 1](#1-prescribed-cuts-inside-the-blocks) | The rule above is sharp for all $f\in H^s$, and nothing in it depends on $f$ | Paper |
| [Theorem 2](#2-the-conjectured-rule) | The conjectured rule with $\epsilon$ is sharp too, but $\beta_n$, $\epsilon_n$ may depend on $f$. Explicit ones under two extra conditions | Paper |
| [Theorem 3](#3-a-cap-on-the-cells-also-for-smooth-splines) | With a cap on the cells and a smooth $Q$ there are no prescribed cuts, and continuous lines are covered (smooth splines of order $s\ge3$ only against the best with the same cap) | Paper |
| [Section 4](#4-finite-samples) | Finite samples | Simulation |

Theorem 1 is the analogue for all $s$ of the [intrinsic histogram](../../../oracle/notes/intrinsic-histogram.md), with almost the same proof.

**Is this really "no pilot"?** For Theorem 2 yes: nothing is estimated before the cuts are chosen. By [Proposition 7](../../learning.md#6-rules-without-a-pilot) there is an implied pilot, $(1+\epsilon)Q\hat g_V$, and by Theorem 5 there something like it must exist.

For Theorem 1 only in form. No pilot enters the choice of the cuts for given $m$. But $\hat m$ is the cross-validated number of blocks of an explicit pilot, the least squares fit $Q_mF_n$ with polynomials of degree $s$ on $m$ blocks. By Lemma 3 its mean loss is $o(n^{-2s/(2s+1)})$, so by [Proposition 1](../../learning.md#1-stay-close-to-a-pilot) fitting to it would do as well. And by (2) below the implied pilot is the same up to $o(h^s)$.
The two differ in one number for each block, the coefficient of degree $s$.

## Setting

As in [learning](../../learning.md#setting), with separate pieces of order $s\ge1$ unless we say otherwise. We use

* $h=n^{-1/(2s+1)}$, so $\frac1{nh}=h^{2s}$ is the order of the oracle's loss. $\xi=F_n-f\,dx$ is the noise, and $F=\sup f<\infty$, since $f\in H^s$.
* $E_d$, the projection on polynomials of degree below $s$ on $d$ equal cells of $[0,1]$, and $D_d$ their end points.
* $Q=Q_m$, the projection on polynomials of degree at most $s$ on $m$ equal blocks of length $W=1/m$.
* $R_D$, the infimum of $L(V)$ over all cuts $V$ that contain the set $D$, and $R_d=R_{D_d}$.
* $C$ depends on $s$ only, and $C_f$ also on $f$. They may change from line to line.

Minima over $V$ are taken up to an error $\frac1n=o(h^{2s})$, over rational cuts. This gives the same infima, as in [learning](../../learning.md#setting).

Three known facts, for $m\to\infty$ and all $d$:
$$\|(I-Q_m)f\|^2=\omega_m m^{-2s},\ \ \omega_m\to0;\qquad \mathbb E\|E_d\xi\|^2\le\frac{s^2d}n;\qquad \mathbb E\|E_d\xi\|^4\le C\frac{d^2}{n^2}\ \ (d\le n). \tag{1}$$
The first is in the [proof of Theorem 2](../../learning.md#proof-of-theorem-2) there. For the others $E_d\xi$ is a mean of $n$ independent centred vectors in $L^2$, whose squared norm is at most $4s^2d$.

> **Lemma 1 (a few prescribed cuts cost little).** *Let $f\in H^s$ be a density. Put $\delta(\gamma)=\limsup_n\sup_D h^{-2s}\,\mathbb ER_D$ over all sets $D$, not random, with at most $\frac1{\gamma h}$ points in $(0,1)$. Then $\limsup_{\gamma\to\infty}\delta(\gamma)\le C^*J_s$.*

*Proof.* If $f$ is a polynomial of degree below $s$, then $J_s=0$, and the cuts $D$ alone have mean loss at most $\frac{s^2}n(\frac1{\gamma h}+1)$. Otherwise let $\delta_0>0$. The [proof of the upper bound](../../hindsight.md#proof-of-theorem-2) for the oracle gives, for large $n$, a division of $[0,1]$ that is not random. It has *good blocks* of length $Tu_j$, where the cuts are chosen from a finite list after seeing the sample, and single cells elsewhere.
All these lengths are at most $C_0h$, where $C_0$ and $T$ do not depend on $n$. The mean loss is at most $(C^*J_s+\delta_0)h^{2s}$.

Now add $D$. In each good block that contains a point of $D$ use instead $T$ equal cells, cut at $D$. Cut the other single cells at $D$. There are at most $(T+3)|D|$ new cells, and none is random, so each has mean noise at most $s^2F/n$, however short it is. Together this is at most $C_{f,T}\frac1{\gamma hn}=C_{f,T}h^{2s}/\gamma$.
The bias of single cells does not grow. That of the changed blocks is at most $CC_0^{2s}h^{2s}\int_H|f^{(s)}|^2$, where $H$ is their union, and $|H|\le C_0/\gamma$. So it is $h^{2s}$ times a number that tends to $0$ as $\gamma\to\infty$, uniformly in $n$ and $D$. Let $\gamma\to\infty$, then $\delta_0\to0$. $\square$

## 1. Prescribed cuts inside the blocks

**The rule.** Fix any $a,\kappa>0$, for example $\kappa=s+1$. Let $K$ be the largest power of two with $K\le an^{1/(2s+1)}$, and let $n$ be so large that $K\ge2$.

1. Among the powers of two $m\le K/2$ let $\hat m$ minimize
   $$\kappa\frac mn-\frac1{n(n-1)}\sum_{i\ne j}K_m(X_i,X_j),$$
   where $K_m$ is the kernel of $Q_m$. This is one number for each $m$, computed from sums of powers of the $X_i$ in each block.
2. Let $t$ be the largest power of two with $t\le\sqrt{K/\hat m}$, but at least $2$. Put $d=\hat mt$. So $d\le K$.
3. Among all $V$ with cuts at $D_d$ and anywhere else, let $\hat V$ minimize $\|\hat g_V-Q_{\hat m}\hat g_V\|^2$, up to $\frac1n$.

> **Theorem 1** (**Paper**). *For every density $f\in H^s$ and separate pieces of order $s\ge1$,*
> $$n^{\frac{2s}{2s+1}}\;\mathbb E\bigl(L(\hat V)-L_*\bigr)\to0,\qquad n^{\frac{2s}{2s+1}}\;\mathbb E\|Q_{\hat m}\hat g_{\hat V}-f\|^2\to0 .$$
> *So $n^{2s/(2s+1)}\,\mathbb EL(\hat V)\to C^*J_s$, and $\mathbb EL(\hat V)/\mathbb EL_*\to1$ unless $f$ is a polynomial of degree below $s$.*

> **Lemma 2.** *Let $d=mt$. Then $\|Q_m(I-E_d)\|=t^{-s}$.*

*Proof.* The norm is that of the adjoint, $(I-E_d)Q_m$. On a block a function in the range of $Q_m$ is $a_0\varphi+p$ with $\varphi$ the normalized Legendre polynomial of degree $s$ and $\deg p<s$. And $(I-E_d)p=0$. On an interval of length $u$ the distance from $\varphi$ to the polynomials of degree below $s$ depends only on its leading coefficient, and its square is $(u/W)^{2s+1}$. The sum over $t$ cells of length $W/t$ is $t^{-2s}$. So the norm is at most $t^{-s}$, and $\varphi$ attains it. $\square$

> **Lemma 3.** *$\mathbb E\|(I-Q_{\hat m})f\|^2+\mathbb E\hat m/n=o(h^{2s})$. In particular $\mathbb E\hat m/K\to0$.*

*Proof.* Let $b_m=\|(I-Q_m)f\|$ and add $\|f\|^2+2\int f\,\xi$ to the criterion. This does not change the choice. By expanding $K_m$ around its conditional means, the criterion becomes
$$b_m^2+\kappa\frac mn+2\int(f-Q_mf)\,\xi-U_m,$$
where $U_m$ is a degenerate $U$-statistic with $\mathbb EU_m^2\le\frac2{n(n-1)}\mathbb EK_m(X_1,X_2)^2\le CFm/n^2$, since $\int K_m(x,y)^2dy=K_m(x,x)\le(s+1)^2m$.
Let $Z^2$ be the maximum over $m$ of $b_m^{-2}(\int(f-Q_mf)\,\xi)^2$, with $0/0=0$. There are at most $C\log n$ values, so $\mathbb EZ^2\le CF\frac{\log n}n$. And $\mathbb E\max_m|U_m|\le(\sum_m\mathbb EU_m^2)^{1/2}\le C_f\sqrt K/n$. Both are $o(h^{2s})$. With $2Zb_m\le\frac12b_m^2+2Z^2$ we get for every candidate $m$
$$\tfrac12b_{\hat m}^2+\kappa\frac{\hat m}n\le\tfrac32b_m^2+\kappa\frac mn+4Z^2+2\max|U| .$$
Take $m=2^{-j}K$ for a fixed $j$. Then $b_m^2=o(h^{2s})$ and $\kappa m/n\le a\kappa2^{-j}h^{2s}$. Let $n\to\infty$, then $j\to\infty$. $\square$

*Proof of Theorem 1.* Write $Q=Q_{\hat m}$ and $X=\sqrt{L(\hat V)}$. Since $\hat V$ has cuts at $D_d$, the fit has the moments of the sample on these cells: $E_d(\hat g_{\hat V}-f)=E_d\xi$. So by Lemma 2
$$\|Q(\hat g_{\hat V}-f)\|\le\|E_d\xi\|+t^{-s}X. \tag{2}$$
For any $V'$ with cuts at $D_d$ the rule gives
$$\|(I-Q)\hat g_{\hat V}\|\le\|(I-Q)\hat g_{V'}\|+n^{-1/2}\le\sqrt{L(V')}+\|(I-Q)f\|+n^{-1/2}.$$
Add these, and $\|(I-Q)f\|$. For every sample
$$(1-t^{-s})\,X\le\sqrt{R_d}+Z_n,\qquad Z_n=\|E_d\xi\|+2\|(I-Q)f\|+n^{-1/2}. \tag{3}$$

*The remainder: $\mathbb EZ_n^2=o(h^{2s})$.* For $(I-Q)f$ this is Lemma 3. Next, $d/K\le\max(2\hat m/K,\sqrt{\hat m/K})\to0$ and $t\ge\frac12\sqrt{K/\hat m}\to\infty$ in probability. Let $A$ be a power of two. If $d\le K/A$ then $\|E_d\xi\|\le\|E_{K/A}\xi\|$, since the grids are nested, and its mean square is at most $C_ah^{2s}/A$. Otherwise $\|E_d\xi\|\le\|E_K\xi\|$, where $h^{-2s}\|E_K\xi\|^2$ has bounded second moment by (1), and the event has probability tending to $0$. Let $n\to\infty$, then $A\to\infty$.

*The main term: $\limsup h^{-2s}\,\mathbb E[(1-t^{-s})^{-2}R_d]\le C^*J_s$.* Always $R_d\le R_K\le L(D_K)$, the loss with $K$ equal cells, and $h^{-2s}L(D_K)$ has bounded second moment by (1). So events of vanishing probability do not matter, and we may assume $d\le K/A$ and $t\ge A$. Then $R_d\le R_{K/A}$, where the cuts are not random. By Lemma 1 the limsup is at most $(1-A^{-s})^{-2}\,\delta(A/a)$. Let $A\to\infty$.

Since $1-t^{-s}\ge\frac12$, (3) and the triangle inequality in $L^2(P)$ give $\limsup h^{-2s}\,\mathbb EX^2\le C^*J_s$. And $L(\hat V)\ge L_*$ with $\liminf h^{-2s}\,\mathbb EL_*\ge C^*J_s$, by [Theorem 2 on hindsight](../../hindsight.md#2-the-limit), or trivially if $J_s=0$. This is the first claim.
For the second, $\|Q\hat g_{\hat V}-f\|\le\|E_d\xi\|+t^{-s}X+\|(I-Q)f\|$ by (2). Here $h^{-2s}X^2\le8h^{-2s}(L(D_K)+Z_n^2)$ is a uniformly integrable variable, and $t\to\infty$ in probability. $\square$

**Notes.**

* *Fixed sequences.* Steps 1 and 2 can be replaced by any $m$ and $t$ with $t\to\infty$, $mth\to0$ and $\omega_m(mh)^{-2s}\to0$. Such sequences depend on $f$ through $\omega_m$. If $f\in H^{s+\delta}$ with $\delta>0$, then $\omega_m$ is a negative power of $m$, and $m\approx h^{-1}/\log n$ and $t\approx\sqrt{\log n}$ will do. With the criterion in step 1 no smoothness beyond $H^s$ is needed.
* *Computation.* Cuts on a grid. The moments of degree below $s$ of $\hat g_V$ on a block do not depend on $V$. So on each block the rule is $\min_u\min_V\|\hat g_V-u\varphi\|^2$, which is one dynamic program for each number $u$.
* *Any other orthogonal projection $Q$* works if $\|(I-Q)f\|=o(h^s)$, $\|Q(I-E_d)\|\to0$ and $dh\to0$. If $d$ is chosen from the sample, the proof also uses that the grids are nested.
* *No $\epsilon$ is needed*, since the prescribed cuts do its work. Without them and with $\epsilon=0$ the rule fails: with cuts at the block ends only, $\hat g_V=Q\hat g_V$, and the criterion is zero.

## 2. The conjectured rule

Let $m=\lceil1/(\beta h)\rceil$, so $W/h\to\beta$. Cuts are prescribed at the block ends only. Let $V_{n,\beta,\epsilon}$ minimize, up to $\frac1n$,
$$S_\epsilon(V)=\|\hat g_V-Q_m\hat g_V\|^2-\epsilon\|Q_m\hat g_V\|^2 .$$

> **Theorem 2** (**Paper**). *Let $f\in H^s$ be a density, $s\ge1$.*
>
> 1. $\displaystyle\lim_{\epsilon\to0}\ \limsup_{\beta\to\infty}\ \limsup_{n\to\infty}\ n^{\frac{2s}{2s+1}}\,\mathbb E\bigl(L(V_{n,\beta,\epsilon})-L_*\bigr)=0.$ *So there are $\beta_n\to\infty$ and $\epsilon_n\to0$, which may depend on $f$, for which the rule is sharp.*
> 2. *Let $f^{(s)}$ be Hölder continuous of some exponent $\alpha\in(0,1]$, and let $|\{0<|f^{(s)}|\le\lambda\}|\le C'\lambda^{\varrho}$ for some $C',\varrho>0$ and all $\lambda>0$. Then $\beta_n=\log n$ and $\epsilon_n=1/\log\log n$ are good for all such $f$.*

The second condition in part 2 holds, for example, if $f^{(s)}$ is analytic on $[0,1]$. Here $f$ may be any density in $H^s$, and $f^{(s)}$ may vanish on a set of positive measure.

*Idea.* Everything depends on one number for each block: $\theta$, the part of $\varphi$ that the cells miss. Typical blocks have $\theta$ of order $\beta^{-2s}$ at most, which makes the implied derivative right. Flat blocks gain at most a multiple of the noise and lose $\epsilon$ times a large number, unless $f^{(s)}$ is small there. Such blocks are rare, or $f^{(s)}$ is nearly zero on them and being flat does no harm.

### Proof

Fix a block $B$. Let $\varphi$ be its normalized Legendre polynomial of degree $s$, and
$$c=\int_Bf\varphi,\quad z=\int_B\varphi\,\xi,\quad e=(f-Qf)|_B,\quad x=x_V=\int_B\hat g_V\varphi,\quad \theta=\theta_V=\|\varphi-P_V\varphi\|_B^2,\quad\rho=\rho_V=c+z-x .$$

> **Lemma 4.** *For all cuts $V$ that contain the block ends:*
>
> 1. *$\theta=\sum_{I\subset B}(|I|/W)^{2s+1}$ over the cells.*
> 2. *$\rho=c\theta+\int_Be\,(\varphi-P_V\varphi)+\int_B(\varphi-P_V\varphi)\,\xi$.*
> 3. *$\|(I-Q)\hat g_V\|_B^2\ge x^2\,\frac\theta{1-\theta}$ if $\theta<1$. If $\theta=1$ there is no cut inside $B$, and $x=0$.*

*Proof.* 1 is the computation in Lemma 2. For 2, $x=\int P_V\varphi\,dF_n$, so $\rho=\int(\varphi-P_V\varphi)\,dF_n$. Put $f=p+c\varphi+e$ with $\deg p<s$. Then $\int p(\varphi-P_V\varphi)=0$ and $\int\varphi(\varphi-P_V\varphi)=\theta$.
For 3, let $v=P_V\varphi-(1-\theta)\varphi$. It is orthogonal to $\varphi$ and to polynomials of degree below $s$, so to the range of $Q$. Its squared norm is $(1-\theta)-(1-\theta)^2=\theta(1-\theta)$. And $\int\hat g_Vv=x-(1-\theta)x=\theta x$. Use Cauchy–Schwarz. $\square$

> **Lemma 5 (the noise in $\rho$).** *Let $D_J$ be the largest $|\xi(J')|$ over the intervals $J'\subset J$, and $N_V=\int_B(\varphi-P_V\varphi)\,\xi$.*
>
> 1. *$|N_V|\le CW^{-1/2}D_B$ for all $V$ at once.*
> 2. *Cut $B$ into intervals $J$ of length between $h$ and $2h$, and let $\Xi_B=c^2(h/W)^{2s}+\frac1h\sum_JD_J^2$. For all $V$ at once $|c|\,|N_V|\le\frac14c^2\theta_V+C\,\Xi_B$.*

*Proof.* On a cell $I$ the function $\varphi-P_V\varphi$ is $(|I|/W)^{s+1/2}$ times the normalized Legendre polynomial of degree $s$ on $I$, whose supremum and variation are at most $C|I|^{-1/2}$. So $|N_V|\le CW^{-s-1/2}\sum_I|I|^sD_I$. Since $\sum|I|^s\le W^s$, this gives 1.

For 2 put $k=|c|W^{-s-1/2}$. Then $\sum_Ik^2|I|^{2s+1}=c^2\theta$. Call a cell *short* if it meets at most two of the $J$. Always $D_I\le\sum D_J$ over the $J$ that meet $I$. The short cells that meet a given $J$ lie in an interval of length $10h$, so their $|I|^s$ add up to at most $(10h)^s$. Hence
$$k\sum_{\text{short}}|I|^sD_I\le Ck\sum_Jh^sD_J\le C\sum_J\bigl(k^2h^{2s+1}+D_J^2/h\bigr),$$
and there are at most $W/h$ of the $J$. A cell that meets $i\ge3$ of them has length at least $ih/3$, so for each $\eta>0$
$$k|I|^sD_I\le k|I|^s\Bigl(i\sum_{J\cap I\ne\emptyset}D_J^2\Bigr)^{1/2}\le\eta\,k^2|I|^{2s+1}+\frac{1}{\eta h}\sum_{J\cap I\ne\emptyset}D_J^2 .$$
Each $J$ meets at most two such cells. Take $\eta$ small. $\square$

**Sizes.** Let $\mu=\mu_B=|z|+\sup_V|N_V|+\|e\|_B$. Then by Lemma 4
$$|\rho-c\theta|\le\mu,\qquad x=c(1-\theta)+r\ \text{ with }|r|\le2\mu. \tag{4}$$
Since $\mathbb ED_J^2\le\frac Cn\int_Jf$, and since $c=\kappa_sW^{s+1/2}A_B$, where $\kappa_s$ is a constant and $A_B$ a weighted mean of $f^{(s)}$ over $B$ with density proportional to $\bigl((x-x_0)(x_1-x)\bigr)^s$, $x_0,x_1$ the ends of $B$ (integrate Rodrigues' formula by parts),
$$\mathbb E\sum_B\mu_B^2\le C\Bigl(\frac hW+\omega_m\Bigl(\frac Wh\Bigr)^{2s}\Bigr)h^{2s},\qquad\sum_Bc_B^2\le C_fW^{2s},\qquad\mathbb E\sum_B\Xi_B\le C_fh^{2s}. \tag{5}$$

**The competitor.** Let $\gamma\ge1$ and $t=\lceil\beta/\gamma\rceil$. Cut each block in $t$ equal parts, of length $W/t$, which is at most $2\gamma h$ for large $n$. Let $V'$ contain these cuts, and in each block have the least loss with them, up to $\frac1{nm}$. So $L(V')\le R_{mt}+\frac1n$. Quantities for $V'$ have a prime. By Lemma 4, $\theta'\le t^{-2s}$.

For fixed $\beta,\epsilon,\gamma$ let $n\to\infty$, then $\beta\to\infty$. We call a sum over blocks *negligible* if $h^{-2s}$ times its mean tends to zero in this double limit. By (5), $\sum\mu_B^2$ is negligible. So is $\sum c^2\theta'^2\le C_fW^{2s}(\gamma/\beta)^{4s}$.

On each block $S_\epsilon(V)\le S_\epsilon(V')+\tau_B$ with $\tau_B\ge0$ and $\sum\tau_B\le\frac1n$, as the criterion is a sum over blocks. The part of $Q\hat g_V$ of degree below $s$ does not depend on $V$. So with $M=\|(I-Q)\hat g_{V'}\|_B^2+\tau_B$
$$\|(I-Q)\hat g_V\|_B^2\le M+\epsilon(x^2-x'^2). \tag{6}$$

**Step 1: $\sum_Bc^2\theta^2$ is negligible.** Assume $\epsilon\le1$ and $t\ge3$, so $\theta'\le\frac18$.

*Blocks with $|c|\le16\mu$* give at most $256\sum\mu^2$.

*Other blocks.* Now $|r|,|r'|\le|c|/8$, so $|x'|\ge\frac34|c|$.

* If $\theta>\frac12$, then $\frac\theta{1-\theta}>\epsilon$. So (6) and Lemma 4 give $\epsilon x'^2\le M$, hence $c^2\le2M/\epsilon$.
* If $\theta\le\frac12$, then $|x|\ge\frac38|c|$. From (4), $x^2-x'^2\le8|c|\mu+2c^2\theta'$. So (6) and Lemma 4 give $c^2\theta\le8T$ with $T=M+\epsilon(8|c|\mu+2c^2\theta')$.

Since $c^2\theta^2\le c^2$ and $c^2\theta^2=(c^2\theta)^2/c^2$, in both cases
$$c^2\theta^2\le64\min\Bigl(c^2,\frac{T^2}{\epsilon^2c^2}\Bigr)\le C\min\Bigl(c^2,\frac{M^2}{\epsilon^2c^2}\Bigr)+C\mu^2+Cc^2\theta'^2 .$$
The last two are negligible.

*A bound for $M$.* We have $M\le2L_B(V')+2\|e\|_B^2+\tau_B$, where $L_B$ is the loss on $B$. Let $\ell_B$ be the loss on $B$ if each of the $t$ parts is cut into equal cells of length between $h/2$ and $h$. Then $L_B(V')\le\ell_B+\frac1{nm}$. So $M\le2\ell_B+\sigma_B$ with $\sum\sigma_B\le2\|(I-Q)f\|^2+\frac3n$. Since $\min(c^2,\frac{\sigma^2}{\epsilon^2c^2})\le\sigma/\epsilon$, the part from $\sigma_B$ is at most $\frac C\epsilon\sum\sigma_B$, which is negligible. What is left is
$$\sum_B\min\Bigl(c^2,\frac{C\ell_B^2}{\epsilon^2c^2}\Bigr).$$

*As an integral.* On $B$ define the constants $u=\frac{c^2}{h^{2s}W}$ and $\lambda=\frac{\ell_B}{h^{2s}W}$. Then $h^{-2s}$ times this sum is $\int_0^1\min(u,\frac{C\lambda^2}{\epsilon^2u})$, with the value $0$ where $u=0$. The bias of $\ell_B$ is at most $Ch^{2s}\int_B|f^{(s)}|^2$. Its noise is the squared norm of a mean of $n$ independent centred vectors, each of squared norm at most $C/h$ and not zero only with $X_i\in B$, before centring. So with $p=\int_Bf\le FW$ the noise has second moment at most
$$C\Bigl(\frac{p^2}{n^2h^2}+\frac p{n^3h^2}\Bigr)\le C_fh^{4s}W^2\Bigl(1+\frac1{nW}\Bigr).$$
So $\lambda\le C\bar a+N$ with $\bar a$ the mean of $|f^{(s)}|^2$ over $B$, and $\mathbb EN^2\le C_f$. As $y\mapsto\min(u,y)$ is concave, Jensen's inequality gives
$$h^{-2s}\,\mathbb E\sum_B\min\Bigl(c^2,\frac{C\ell_B^2}{\epsilon^2c^2}\Bigr)\le C\int_0^1\min\Bigl(u,\frac{\bar a^2}{\epsilon^2u}\Bigr)+C\int_0^1\min\Bigl(u,\frac{C_f}{\epsilon^2u}\Bigr). \tag{7}$$

*The limit.* As $n\to\infty$ we have $W\to0$ and $A_B\to f^{(s)}$ in $L^2$. So $u=\kappa_s^2(W/h)^{2s}A_B^2\to\kappa_s^2\beta^{2s}|f^{(s)}|^2$ and $\bar a\to|f^{(s)}|^2$ in $L^1$, and almost everywhere along subsequences. The integrands are at most $u$, which converges in $L^1$, so we may pass to the limit. Where $f^{(s)}=0$ the limits of the integrands are $0$. Elsewhere the first is at most $C\epsilon^{-2}\beta^{-2s}|f^{(s)}|^2$.
The second is at most $C_f/\epsilon$, and tends to $0$ at every point as $\beta\to\infty$. So by dominated convergence (7) is negligible. This proves step 1.

**Step 2: the price of $\epsilon$.** *$\sum_B(x^2-x'^2)\le C\sum_B(\Xi_B+c^2\theta')$ plus a negligible sum.* With $y=c+z$ we have
$$x^2-x'^2=2y\rho'-2y\rho+\rho^2-\rho'^2\le2c\rho'-2c\rho+2\mu|\rho'|+2\mu|\rho|+\rho^2 .$$
The last three terms are at most $C(\mu^2+c^2\theta^2+c^2\theta'^2)$, which is negligible by step 1. By Lemma 4, Lemma 5 and $|c|\|e\|\sqrt\theta\le\frac14c^2\theta+\|e\|^2$,
$$-2c\rho\le-2c^2\theta+c^2\theta+2\|e\|^2+C\,\Xi_B\le2\mu^2+C\,\Xi_B,\qquad 2c\rho'\le3c^2\theta'+2\mu^2+C\,\Xi_B .$$
By (5) and $\theta'\le t^{-2s}$, the mean of $\sum(\Xi_B+c^2\theta')$ is at most $C_f(1+\gamma^{2s})h^{2s}$ for large $n$.

**Step 3: the end.** Since $x-c=z-\rho$,
$$L(V)=\|E_m\xi\|^2+\sum_B(z-\rho)^2+\|(I-Q)(\hat g_V-f)\|^2 .$$
The first two terms are negligible, as $|z-\rho|\le2\mu+|c|\theta$. By (6) the third is at most
$$\Bigl(\Bigl[(\sqrt{L(V')}+\|(I-Q)f\|)^2+\tfrac1n+\epsilon\sum_B(x^2-x'^2)\Bigr]_+^{1/2}+\|(I-Q)f\|\Bigr)^2 .$$
By Lemma 1 with $mt\le\frac1h(\frac1\gamma+\frac2\beta)$ for large $n$, and step 2,
$$\limsup_{\beta\to\infty}\limsup_{n\to\infty}h^{-2s}\,\mathbb EL(V_{n,\beta,\epsilon})\le\sup_{\gamma'\ge\gamma/2}\delta(\gamma')+C_f\,\epsilon\,(1+\gamma^{2s}).$$
Here $\beta\ge2\gamma$ was used. The left side does not depend on $\gamma$. Let $\epsilon\to0$, then $\gamma\to\infty$. By Lemma 1 the limit is at most $C^*J_s$, and $h^{-2s}\,\mathbb EL_*\to C^*J_s$. This is part 1. The sequences come from a diagonal choice.

**Part 2.** Now $\beta=\log n$, $\epsilon=1/\log\log n$ and $\gamma$ is fixed. Negligible means $o(h^{2s})$ in mean as $n\to\infty$. By the Hölder condition $\|(I-Q)f\|^2\le C_fW^{2s+2\alpha}$. Divided by $\epsilon h^{2s}$ this still tends to zero, so all terms with $e$ and $\sigma$ are negligible. The terms in (5) with $h/W$ and the term $c^2\theta'^2$ are fine too, since $\beta\to\infty$. In (7) $\bar a$ is bounded, so both integrals are at most $C_f\int\min(u,\frac1{\epsilon^2u})$.
Let $\lambda=\beta^{-s/2}$. We have $|A_B-f^{(s)}|\le C_fW^\alpha$, which is less than $\lambda/2$ for large $n$.

* Where $|f^{(s)}|>\lambda$, $u\ge c\beta^{2s}\lambda^2=c\beta^s$, and the integrand is at most $C\epsilon^{-2}\beta^{-s}\to0$.
* Where $0<|f^{(s)}|\le\lambda$, it is at most $\frac1\epsilon$, on a set of measure at most $C'\beta^{-s\varrho/2}$. The product tends to zero.
* Where $f^{(s)}=0$, it is at most $u\le C_f\beta^{2s}W^{2\alpha}\to0$.

So step 1 holds, and step 2 as before. In step 3 $\epsilon(1+\gamma^{2s})\to0$ for each fixed $\gamma$. Let $\gamma\to\infty$ at the end. $\square$

**Why the sequences in part 1 depend on $f$.** The blocks that may be flat are those with $c^2\le2M/\epsilon$. Their share is small only if $\{0<|f^{(s)}|\le\lambda\}$ is small for a $\lambda$ that depends on $\beta,\epsilon$, and this can happen as slowly as we like. Also $\omega_m\beta^{2s}$ has to be small. We have not shown that one pair of sequences cannot serve all $f\in H^s$.

## 3. A cap on the cells, also for smooth splines

Here both families are allowed. $\mathcal V_w$ are the spaces of the family with cells of length at most $w$, as in [Theorem 4](../../learning.md#3-only-the-derivative-of-order-s-matters). Let $Q=\bar Q_m$ now be the projection on *smooth* splines of order $s+1$ on $m$ equal cells. So its functions are in $H^s$, and no cut is prescribed.

> **Theorem 3** (**Paper**). *Let the family and $f$ be as in Theorem 2 on hindsight, with $f\in H^s$: separate pieces of any order, or continuous lines.*
>
> 1. *Let $mh\to0$, $\|(I-\bar Q_m)f\|^2=o(h^{2s})$, $w/h\to\infty$ and $mw\to0$. Let $V\in\mathcal V_w$ minimize $\|\hat g_V-\bar Q_m\hat g_V\|^2$ over $\mathcal V_w$, up to $\frac1n$. Then $n^{2s/(2s+1)}\,\mathbb E(L(V)-L_*)\to0$.*
> 2. *Choose $\hat m$ as in step 1 of the rule in section 1, with $a=1$ and the kernels of $\bar Q_m$. Let $w=2^jh$ with $j$ the integer part of $\frac12\log_2\frac1{\hat mh}$. Then $n^{2s/(2s+1)}(L(V)-L_*)\to0$ in probability.*
>
> *For smooth splines with $s\ge3$ the same holds with $\inf_{\mathcal V_w}L$ in place of $L_*$.*

*Proof.* Let $q$ be in the range of $Q$ with $\|q\|=1$. Then $\|q^{(s)}\|\le Cm^s$. By Lemma 1 and Lemma 2 of [learning](../../learning.md#proof-of-theorem-4)
$$\int q\,(\hat g_V-f)=\int q\,\xi-(-1)^s\int G_Vq^{(s)}\le\|Q\xi\|+C(mw)^s\bigl(\sqrt{L(V)}+N_w\bigr),\qquad\mathbb EN_w^2\le\frac C{nw},$$
for all $V\in\mathcal V_w$. This replaces (2), and as in (3)
$$\bigl(1-C(mw)^s\bigr)\sqrt{L(V)}\le\sqrt{\inf_{\mathcal V_w}L}+\|Q\xi\|+C(mw)^sN_w+2\|(I-Q)f\|+n^{-1/2}.$$

*Part 1.* We have $\mathbb E\|Q\xi\|^2\le(s+1)^2m/n=o(h^{2s})$ and $\mathbb EN_w^2=o(h^{2s})$. And $h^{-2s}\,\mathbb E(\inf_{\mathcal V_w}L-L_*)\to0$ by the end of the [proof of Theorem 4](../../learning.md#proof-of-theorem-4).

*Part 2.* Lemma 3 holds for $\bar Q_m$: the kernel has $K_m(x,x)\le(s+1)^2m$, since the range is contained in separate pieces, and $\|(I-\bar Q_m)f\|^2=o(m^{-2s})$, since this holds for smooth functions, which are dense in $H^s$. So $\hat mh\to0$ in probability. Hence $w/h\to\infty$ and $\hat mw\le\sqrt{\hat mh}\to0$ in probability.
The ranges are nested, so $\|\bar Q_{\hat m}\xi\|\le\|\bar Q_m\xi\|$ for all powers of two $m\ge\hat m$. This gives $\|\bar Q_{\hat m}\xi\|=o_P(h^s)$. The sum of $\mathbb EN_w^2$ over $w=2^jh$, $j\ge i$, is at most $C2^{-i}h^{2s}$, so $N_w=o_P(h^s)$ for the chosen $w$. And $\inf_{\mathcal V_w}L\le\inf_{\mathcal V_{2^ih}}L$ if $w\ge2^ih$, where $\limsup_nh^{-2s}\,\mathbb E(\inf_{\mathcal V_{2^ih}}L-L_*)\to0$ as $i\to\infty$, again by the end of that proof. Let $n\to\infty$, then $i\to\infty$. $\square$

Convergence in mean for part 2 would need $C(\hat mw)^s\le\frac12$ always. This holds if only $m\le c_sn^{1/(2s+1)}$ are candidates, with a small $c_s$ that we have not computed.

**The cap cannot be dropped for free.** With this $Q$, or with that of section 1, the spline without cuts is in the range of $Q$. So its criterion is zero, the least possible value.

## 4. Finite samples

**Simulation.** Mean loss over the mean loss of the oracle, for the same samples, separate pieces. Cuts on a grid of 384 or 768 places, also for the oracle, with 100, 60, 20 and 10 samples. Standard errors are mostly 2 to 7 percent of the entry ([all numbers](no-pilot/table.txt), [code](no-pilot/own.cpp), [how to run](no-pilot/run.sh)).

* *Parts* is the rule of section 1 with the best $m\le32$ and $t\in\{2,3,4,6\}$ on a list, found with $f$ known.
* *With $\epsilon$* is the rule of section 2 with $\epsilon=0.2$ and the best $m\le32$ on the list, found with $f$ known. For two peaks and large $n$ the best $m$ is often $32$, so a longer list would do better for both.
* *Real, $a$* is the full rule of section 1, which sees only the sample, with $\kappa=s+1$.

| | $n$ | Histogram: parts | with $\epsilon$ | real, $a=1$ | real, $a=4$ | Lines: parts | with $\epsilon$ | real, $a=1$ | real, $a=4$ |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Beta(4,4) | $10^3$ | 1.84 | 1.79 | 2.62 | 2.94 | 3.24 | 2.71 | 6.90 | 4.30 |
|  | $10^4$ | 1.79 | 1.58 | 1.91 | 2.05 | 2.32 | 1.97 | 12 | 3.00 |
|  | $10^5$ | 1.55 | 1.49 | 1.62 | 1.60 | 1.83 | 1.61 | 1.89 | 2.14 |
|  | $10^6$ | 1.33 | 1.29 | 1.36 | 1.39 | 1.56 | 1.46 | 1.95 | 1.97 |
| Two peaks | $10^3$ | 2.04 | 2.01 | 28 | 2.43 | 2.68 | 2.52 | 90 | 7.68 |
|  | $10^4$ | 1.62 | 1.49 | 27 | 1.73 | 2.59 | 2.42 | 185 | 2.59 |
|  | $10^5$ | 1.60 | 1.39 | 2.15 | 1.75 | 3.29 | 2.59 | 232 | 4.63 |
|  | $10^6$ | 1.32 | 1.15 | 1.32 | 1.26 | 2.32 | 1.94 | 1192 | 16 |

* **The theorem is about the limit.** With $a=1$ there are at most $8$ prescribed cells for lines at $n=10^6$, and $\hat m$ is at its largest allowed value $K/2=4$. The explicit pilot on 4 blocks already has a squared error of about $0.08$, more than a thousand times the oracle's loss, since it cannot see the narrow peak. The choice of cuts cannot repair this. So the range of $m$ is to blame.
* **With $a=4$ it is much better for two peaks**, but for lines it is still $16$ times the oracle's at $n=10^6$. For Beta$(4,4)$ it makes little difference.
* **With the best $m$ on the list** the rule with $\epsilon$ does a little better than the one with parts.
* For practice we would still take the [two-step rule](../../learning.md#7-how-it-goes-with-real-sample-sizes).

[A check](no-pilot/check.py) of the identities in Lemmas 2 and 4 for random cuts and samples, $s\le4$, finds errors below $10^{-14}$ ([output](no-pilot/check.txt)).

## What is open

* **Singular points.** For a jump, kink or pole $\|(I-Q)f\|$ is not small enough on equal blocks. Blocks from a tree may help, but then the tree is close to a pilot.
* **Sequences for Theorem 2 from the sample**, and the best rate of $\epsilon_n$, and whether one pair $(\beta_n,\epsilon_n)$ serves all $f\in H^s$ in Theorem 2.
* **Theorem 3, part 2, in mean**, with an explicit $c_s$.
* **How fast** the ratio tends to one, and a version with a larger range for $m$ that is good at moderate $n$.
* **Lean.** Theorem 1 is the natural one to try. Lemma 2, (2) and (3) are a few lines of linear algebra. Lemma 1 needs the limit theorem on hindsight.

## Where the proofs are most likely to be wrong

* **Lemma 1** uses the inside of the proof of Theorem 2 on hindsight, not only its statement: that the blocks are not random, and that no block is longer than a multiple of $h$.
* **Step 1 in section 2**, where three limits are taken in a fixed order. The crucial point is that the second integral in (7) is over a fixed function $f^{(s)}$.
* **Theorem 3** rests on Lemma 2 of learning, which no human has checked.
