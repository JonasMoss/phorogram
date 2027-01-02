# The excess of a pilot whose slope error varies

*Written by an AI agent. No human has read this. A second AI agent has refereed section 1, Lemmas 1 to 6, Theorem 1, Corollaries 2 and 3 and the arithmetic in section 6, and found them correct ([report](../reviews/varying-slope-referee.md)). Its small additions are included. The plans in sections 6 and 9 are not proved. No literature search was done. It continues [the quadratic bound](quadratic-bound.md), called [Q] here, and uses its notation and its Lemmas 2 to 5.*

## The answer

Let the pilot in the local model have the slope $1+e(u)$ with $|e|\le\eta$, and let $e$ change by at most $\sigma$ over unit length. Then the mean excess on $[0,T]$ is at most
$$
K\int_0^Te^2+K_\varepsilon T(\eta\sigma)^{5/6-\varepsilon}\qquad\text{for every }\varepsilon>0 .
$$
* For *every* measurable $e$ this gives $K_\varepsilon T\eta^{5/3-\varepsilon}$. I cannot reach $\eta^2$. Simulation finds no $e$ for which $\eta^2$ fails.
* The old bound had $\sigma$ in place of $(\eta\sigma)^{5/6}$. In the orders that a good pilot has, the new bound is $o(n^{-1/3})$ per natural length for every smoothness $\beta>\frac74$. So in the local model, variation of the slope error is no longer an obstacle. Densities are still open (section 6).

**Why.** Shrink the noise heights of the best bins by a factor $1-\theta$. This map keeps the best partition best, and gives it a margin over each rival $P'$ of $\theta$ times the squared distance of the heights. The map loses little probability. So near-ties are rare, in the right metric. And for two partitions that are best for similar scores, close heights force close edges.

## 1. Setting

$e$ is measurable, $|e|\le\eta$, $d(u)=\int^ue$ and $g(u)=u+d(u)$. $H_P$ is the projection on functions that are constant on the bins of $P$, and $\xi=dW$, so $H_P\xi=\Delta W/h$. For $\psi$ with $|\psi|\le1$ and $D_\psi=\int\psi$ put
$$
Q_\psi(P)=\langle D_\psi-H_PD_\psi,\;u+\xi\rangle .
$$
It is linear in $\psi$ and only bins that meet the support of $\psi$ count. The pilot minimizes $S_e=c+2Q_e$. Up to a term without $P$,
$$
S_e(P)=N^e(P)+G(P),\qquad N^e=\|H_P(\xi-d)\|^2,\quad G=\|g-H_Pg\|^2 .\tag{1}
$$
A constant added to $d$ changes nothing, so $d$ may be centred in the window at hand.

**The penalty.** Let $|P|$ be the number of bins, $0\le\omega\le\omega_0$ with a small absolute $\omega_0$, and let $P_{e,\omega}$ be the best partition for $S_e+\omega|P|$ on a mesh of width $\delta\le\delta_0$. No constant depends on $\delta$ or $\omega$. $P_e=P_{e,0}$.

**[Q] with a penalty and a varying slope.** Lemmas 2, 3 and 4 of [Q] hold for $S_e+\omega|P|$ if $|e|\le\frac14$ in Lemma 2 and $|e|\le\eta_0$ in the others. The changes are these:

* $|B_e|\le\eta B$ in each bin. Refining $P$ changes $B_e$ by at most $\eta$ times the fall of $B$, since $u\pm D_\psi$ is nondecreasing.
* By parts $M_e(P)=-\int e\,(W-L_P)$, where $L_P$ joins the points of $W$ at the cuts by lines. So $|M_e(P)-M_e(P')|\le\eta\int|L_P-L_{P'}|$. This is the bound for trapezoids that [Q] uses.
* So in Lemma 2 four pieces lower $B+2B_e$ by at least $(1-2\cdot\frac14)\,0.077h^3\ge0.035h^3$, as before.
* The first comparison in Lemma 4 adds at most five cuts, which costs $5\omega_0$. The second does not add cuts. It moves the two outer bins by $|n_1|$ and $|n_k|$, so there $B_e$ changes by at most $K\eta(|n_1|+|n_k|)$ and $M_e$ by at most $K\eta(v_1+v_k)$. Cutting a long bin in Lemma 2 costs $3\omega_0$.
* The event $E$ depends only on $W$, and the score is a sum over bins. So two windows with the same $e$ have the same best bins between common cuts.

For constant slopes the drift and the scale leave $|P|$ alone. So Theorem 1 of [Q], parts 1 and 2, and the bounds for $V_T'$ in its proof, also hold with $\omega|P|$ added to all scores.

## 2. Results

All **Paper**.

**Theorem 1.** *For every $\varepsilon>0$ there is $K_\varepsilon$, $C_\varepsilon$, and there are absolute $K,\eta_0>0$, with the following property. Let $e$ be deterministic, $|e|\le\eta\le\eta_0$, $|e(x)-e(y)|\le\sigma$ for $|x-y|\le1$, $0<\sigma\le2\eta$, and $T\ge C_\varepsilon\log^2\frac2{\eta\sigma}$. With all edges allowed, let $V(e)=\mathbb E\inf_PS_e(P)$. Then*
$$
2V(e)-V(0)-V(2e)\le K\int_0^Te^2+K_\varepsilon T(\eta\sigma)^{5/6-\varepsilon}.
$$
*So if $S_e(P)\le\inf S_e+\varpi$, then $\mathbb E[c(P)-\inf c]\le2\mathbb E\varpi$ plus the right side.*

The last sentence is the proof of Corollary 2 in [Q]: $c=2S_e-S_{2e}$.

**Corollary 2.** *For every measurable $e$ with $|e|\le\eta\le\frac1{16}$ the excess is at most $K_\varepsilon T\eta^{5/3-\varepsilon}$, if $T\ge C_\varepsilon\log^2(2/\eta)$.* (Take $\sigma=2\eta$. For $\eta\ge\eta_0$ the left side of Theorem 1 is at most $KT$ by Lemma 2 of [Q].)

**Corollary 3.** *If $e$ is random, independent of $W$, and satisfies the hypotheses surely, Theorem 1 holds with $\mathbb E\int e^2$.* (Condition on $e$.)

## 3. Near-ties are rare

**Lemma 1 (the shrinking map).** *Let $G$ be any function on the partitions of a finite mesh, $0<\theta\le\frac12$, $\kappa=\frac1{1-\theta}$. Let $P_0$ be best for $N^e+G$ and $P^\kappa$ for $N^e+\kappa G$. Write $a_P=H_P(\xi-d)$. Then with probability at least $1-\theta(\mathbb E|P^\kappa|+\|d\|^2)$*
$$
(N^e+G)(P')-(N^e+G)(P_0)\ \ge\ \tfrac\theta5\|a_{P'}-a_{P_0}\|^2\qquad\text{for all }P'.
$$

*Proof.* On $\{P^\kappa=P\}$ put $\mathcal T\xi=\xi-\theta a_P$. Let $a=a_P$, $a'=a_{P'}$ at $\xi$. As $\langle a',a\rangle=\langle a',H_{P'}a\rangle$,
$$
N^e(P';\mathcal T\xi)-N^e(P;\mathcal T\xi)=(1-\theta)(\|a'\|^2-\|a\|^2)+\theta\|a-a'\|^2-\theta^2\|a-H_{P'}a\|^2 ,
$$
and the last norm is at most $\|a-a'\|$. Since $(1-\theta)\kappa=1$, the score $N^e+G$ at $\mathcal T\xi$ prefers $P$ to $P'$ by at least $(1-\theta)\theta\|a-a'\|^2$. At $\mathcal T\xi$ the heights differ by $(a-a')-\theta(a-H_{P'}a)$, at most $(1+\theta)\|a-a'\|$ in norm, and $(1-\theta)/(1+\theta)^2\ge\frac15$. So at $\mathcal T\xi$ the claim holds with $P_0=P$. (The referee notes that $\frac\theta5$ can be replaced by $\theta$.)

Hence the images of the sets $\{P^\kappa=P\}$ are disjoint up to null sets. On each, $\mathcal T$ is linear up to a shift. It shrinks $|P|$ coordinates by $1-\theta$. So the image has the probability
$$
\mathbb E\bigl[\mathbf 1\{P^\kappa=P\}(1-\theta)^{|P|}e^{\theta\langle\xi,a\rangle-\theta^2\|a\|^2/2}\bigr],\qquad\langle\xi,a\rangle=\|a\|^2+\langle d,a\rangle ,
$$
and the exponent is at least $-\theta\|d\|^2/3$. Sum over $P$. $\square$

**Lemma 2 (few cells with cuts).** *Let $|e|\le\frac18$, $0<r\le1$, $T\ge C_\varepsilon\log\frac4r$. For the best $P$ of $N^e+\kappa(G+\omega|P|)$, $\kappa\in[1,2]$, let $n(r)$ be the number of cells $[jr,(j+1)r)$ with a cut. Then $\mathbb En(r)\le K_\varepsilon Tr^{-1/2-\varepsilon}$.*

*Proof.* **Heights.** Merging two neighbours $I,J$ must not pay. This lowers $N^e$ by $\frac{|I||J|}{|I|+|J|}(a_I-a_J)^2$, raises $G$ by the same with the means of $g$, and saves a penalty. So $|a_I-a_J|\le2(m_J-m_I)$. Take a window of length $\ell=C\log\frac4r$, with $d$ centred there, and let $\Omega$ be the oscillation of $W$ in it. Lemma 2 of [Q] holds also for $\kappa\in[1,2]$, as cutting a bin lowers $G$. If the window meets no bin longer than $\ell/3$, its extreme cuts are at least $\ell/3$ apart, so some height is at most $K(\ell+\Omega)$, and then all are. So $W$ restricted to the cuts is Lipschitz with a constant $\lambda=K(\ell+\Omega)$. Outside an event of probability $K_mr^m$ we have $\lambda\le K\log^2\frac4r$ and no long bins. On it use $n\le T/r$.

**Lipschitz sets are thin.** Let $Z$ be *any* set in the window on which $W$ is $\lambda$-Lipschitz, $\lambda\ge2$. Let $r_0=\lambda^{-4}$ and $r_{j+1}=\max(\lambda^2r_j^2,r)$. In a cell of length $r_j$ the values of $W$ on $Z$ lie within $\lambda r_j\le\sqrt{r_{j+1}}$ of one level. By the Markov property the number of cells of length $r_{j+1}$ in it where $W$ comes within $2\sqrt{r_{j+1}}$ of a given level has mean at most $K\sqrt{r_j/r_{j+1}}$ from every start, and so exceeds $2mK\sqrt{r_j/r_{j+1}}$ with probability at most $2^{-m}$. Take $m=C\log\frac4r$ and a union over cells and a grid of levels. Both are fixed before $W$ is seen, so $Z$ may depend on the path. So in each step the number of cells that $Z$ meets grows at most by the factor $K\sqrt{r_j/r_{j+1}}\log\frac4r$. The roots telescope. There are $J\le K+\log_2\log\frac4r$ steps, as $\lambda^2r_j$ is squared each time, and $(K\log\frac4r)^J\le K_\varepsilon r^{-\varepsilon}$. $\square$

**Lemma 3 (the price of the penalty).** *For $T\ge C_\varepsilon\log\frac4\omega$ and $\kappa\in[1,2]$, $|e|\le\frac18$:*
$$
0\le\mathbb E\min\bigl(N^e+\kappa(G+\omega|P|)\bigr)-\mathbb E\min(N^e+\kappa G)\le K_\varepsilon T\omega^{5/6-\varepsilon},
$$
*and the best partition for the first score has $\mathbb E|P|\le K_\varepsilon T\omega^{-1/6-\varepsilon}$.*

*Proof.* Take the best $P$ without penalty and $r=\omega^{1/3}$. In each cell of length $r$ keep only the first and the last cut. At most $2n(r)+1$ bins remain. $N^e$ falls, and $G$ rises by at most $r^3$ per cell. So the price is at most $K\mathbb E[\omega n(r)+\omega+r^3n(r)]$. And $\omega|P|$ for the penalized best partition is at most the price. $\square$

## 4. Close heights, close partitions

**Lemma 4.** *On a window of length $\ell\ge1$ let $|e|,|e'|\le\frac18$, $s=\|e-e'\|_\infty\le\frac18$, $P=P_{e,\omega}$, $P'=P_{e',\omega}$ and $\epsilon=\|a_P-a_{P'}\|$ with $a_P=H_P(\xi-d)$. Then for all $|\psi|\le1$*
$$
|Q_\psi(P)-Q_\psi(P')|\le K\bigl(\ell^{3/2}\epsilon+\omega(|P|+|P'|)\bigr).
$$

*Proof.* As $u+\xi=g+(\xi-d)$, the difference is $-\langle D_\psi,a_P-a_{P'}\rangle-\langle D_\psi,H_Pg-H_{P'}g\rangle$. The first term is at most $\ell^{3/2}\epsilon$. For the second let $R$ have the cuts of both. Since $\frac43g\pm D_\psi$ is nondecreasing and a covariance of two nondecreasing functions is not negative,
$$
|\langle D_\psi,H_Rg-H_Pg\rangle|\le\tfrac43\|H_Rg-H_Pg\|^2=\tfrac43\bigl(G(P)-G(R)\bigr),\tag{2}
$$
and the same for $P'$. So we must bound $G(P)-G(R)$ and $G(P')-G(R)$.

*One more cut.* Let $I'$ be a bin of $P'$ of length $h$, and $z$ a cut of $P$ inside, at distance $t\le h/2$ from the nearer end. Let $A=\int(\xi-d)$ and let $L,L'$ join its points at the cuts of $P,P'$. Then $A(z)=L(z)$, and $L$ and $L'$ have the slopes $a_P,a_{P'}$ and start at the same point. So $f:=(L-L')(z)$ has $|f|\le\sqrt\ell\,\epsilon$. Adding $z$ to $P'$ raises $N^e$ by $f^2(\frac1t+\frac1{h-t})\le2f^2/t$ and lowers $G$ by some $b\ge\frac1{20}th^2$. The score of $P'$ has in addition $2Q_{e'-e}$, which by the same two steps changes by at most $2s(\frac43b+h|f|)$. As $P'$ is best for its score,
$$
\tfrac23b\le\tfrac{2f^2}t+\tfrac14h|f|+\omega,\qquad\text{hence}\qquad th^2\le K(h|f|+\omega).\tag{3}
$$
(If $2f^2/t$ is the largest term, then $th\le K|f|$.) The same holds with $P,P'$ exchanged, with $s=0$.

*All cuts.* Let $z_1$ be the last cut of $P$ in the left half of $I'$ and $z_2$ the first in the right half, at distances $t_1,t_2$ from the ends. All other cuts of $P$ in $I'$ are nearer to the ends. So $G$ falls in $I'$ by at most $2h^2(t_1+t_2)\le K(h\sqrt\ell\,\epsilon+\omega)$. Sum over the bins, $\sum h=\ell$. $\square$

The number of cuts plays no role in the main term. This is why short bins do no harm here.

**Lemma 5 (stability).** *In Lemma 4 let $\ell\ge C_\varepsilon\log\frac4\omega$ and $0<s\le\frac18$. Then*
$$
\mathbb E|Q_\psi(P)-Q_\psi(P')|\le K_\varepsilon\,\ell^{K}(s\omega)^{-\varepsilon}\bigl[s\,\omega^{-1/6}+(s\omega)^{1/2}\omega^{-1/6}+\omega^{5/6}\bigr].
$$

*Proof.* Let $\mathcal S=S_e+\omega|\cdot|$ and $\mathcal D=\mathcal S(P')-\mathcal S(P)$. As $P'$ is best for $\mathcal S+2Q_{e'-e}$, Lemma 4 gives
$$
\mathcal D\le2\bigl[Q_{e'-e}(P)-Q_{e'-e}(P')\bigr]\le Ks\bigl(\ell^{3/2}\epsilon+\omega n\bigr),\qquad n=|P|+|P'| .
$$
Let $\Theta\le\frac12$ be the largest number with $\mathcal D\ge\frac\Theta5\epsilon^2$. Lemma 1 with $G+\omega|\cdot|$ in place of $G$, and Lemma 3, give $\Pr(\Theta<\theta)\le\theta k$, where $k=K_\varepsilon\ell^K\omega^{-1/6-\varepsilon}$. So
$$
\epsilon\le Ks\,\ell^{3/2}\Theta^{-1}+K(s\omega n\Theta^{-1})^{1/2}.
$$
On $\{\Theta\ge s\}$ use $\mathbb E[\Theta^{-1};\Theta\ge s]\le2+k\log\frac1s$, $\mathbb En\le k$ and Cauchy and Schwarz. On $\{\Theta<s\}$, of probability at most $sk$, use Hölder with a high moment of $\epsilon$. All moments of $\epsilon$ are at most powers of $\ell$, as $\|a_P\|^2\le(N^e+G+\omega|\cdot|)(P)$, which is at most the value at bins of length about $1$. For $a_{P'}$ use the same with $e'$, and $\|d-d'\|\le\ell^{3/2}$. Insert in Lemma 4. $\square$

## 5. Proof of Theorem 1

Let $\omega=\omega_0\eta\sigma$ and $L=C_\varepsilon\log^2\frac2{\eta\sigma}$. Errors $L^Ke^{-c\sqrt L}$ are then below $(\eta\sigma)^2$, and powers of $L$ go into $(\eta\sigma)^{-\varepsilon}$. Work on a mesh. All bounds are uniform in it, except in Lemma 6, where the mesh tends to zero.

**Step 1, penalty.** Let $V_\omega(e)=\mathbb E\min(S_e+\omega|P|)$. By Lemma 3 we may replace $V$ by $V_\omega$, at the price $K_\varepsilon T\omega^{5/6-\varepsilon}$. As in [Q], $t\mapsto V_\omega(te)$ is concave with derivative $2\mathbb EQ_e(P_{te,\omega})$. So
$$
2V_\omega(e)-V_\omega(0)-V_\omega(2e)=2\int_0^1\mathbb E\bigl[Q_e(P_{te,\omega})-Q_e(P_{(1+t)e,\omega})\bigr]dt .\tag{4}
$$

**Step 2, blocks.** Cut $[0,T]$ into blocks $J$ of lengths in $[L,2L]$, and let $w$ be $J$ with a margin $L$ on both sides, as far as $[0,T]$ goes. Then $Q_e=\sum_JQ_{e\mathbf 1_J}$. Lemma 3 of [Q], in the form of common cuts on both sides of $J$, says that the best partitions of $[0,T]$ and of $w$ have the same bins at $J$, up to probability $Ke^{-c\sqrt L}$. So each term may be computed in its window $w$, where Lemma 5 applies.

**Step 3, one block.** Let $e_0=e(x)$ for one $x\in J$. On $w$ we have $|e-e_0|\le\sigma'=KL\sigma$. Split $Q_{e\mathbf 1_J}=Q_{(e-e_0)\mathbf 1_J}+e_0Q_{\mathbf 1_J}$.

* The first part changes between $P_{te,\omega}$ and $P_{(1+t)e,\omega}$ by at most $\sigma'$ times Lemma 5 with $s=\eta$.
* In the second part replace $P_{te,\omega}$ by $P_{te_0,\omega}$, for $t$ and $1+t$. This costs at most $\eta$ times Lemma 5 with $s=\min(2\sigma',4\eta_0)$.
* What remains is $e_0\mathbb E[Q_{\mathbf 1_J}(P_{te_0,\omega})-Q_{\mathbf 1_J}(P_{(1+t)e_0,\omega})]$. By Lemma 6 it is at most $Ke_0^2|J|+(\eta\sigma)^2$.

Up to $(\eta\sigma)^{-\varepsilon}$ the first two cost $\eta\sigma\omega^{-1/6}$, $(\eta\sqrt\sigma+\sigma\sqrt\eta)\,\omega^{1/3}$ and $\eta\omega^{5/6}$. With $\omega=\omega_0\eta\sigma$ and $\sigma\le2\eta\le1$ all are at most $K(\eta\sigma)^{5/6}$. Finally $e_0^2|J|\le2\int_Je^2+2\sigma'^2|J|$ and $\sigma^2\le2\eta\sigma$. Sum over $J$, and let the mesh tend to zero. $\square$

**Lemma 6 (constant slopes).** *For $|q|,|q'|\le2\eta_0$ outside a countable set,*
$$
\limsup_{\delta\to0}\bigl|\mathbb E[Q_{\mathbf 1_J}(P^w_{q,\omega})-Q_{\mathbf 1_J}(P^w_{q',\omega})]\bigr|\le K(|q|+|q'|)|J|+L^Ke^{-c\sqrt L}.
$$

*Proof.* [Q], section 6, part 2, bounds $|V'_T(q)-V'_T(q')|$ on $[0,T]$ by $K((|q|+|q'|)T+e^{-c\sqrt T})$, where the limits of the meshes are differentiable. It holds for every $T\ge1$, since $V_T$ is concave in $q$ and continuous in $T$. Take the meshes $T/j!$ and let all ends of blocks and windows, and $T'$ below, be rational multiples of $T$. Then they are mesh points for large $j$. If $J=[0,T]$, the claim is this bound. If $w$ has both margins, then by Lemma 3 of [Q] the mean in question is $m_\delta(q)|J|$ up to $L^Ke^{-c\sqrt L}$, as it is additive in $J$ and invariant under shifts. And $\frac12V_{T'}'(q)=T'm_\delta(q)+O(L^K+T'L^Ke^{-c\sqrt L})$ on a long $[0,T']$. Divide by $T'$, let $\delta\to0$ and then $T'\to\infty$. If $J$ is at an end, use $T'=|J|+2L$ or more, cut into a copy of $J$ at each end and a middle part. The two ends contribute the same by reflection, and the middle part has just been bounded. $\square$

(In (4) only countably many $t$ are exceptional if $e_0\ne0$. For them, and in the limit, use bounded convergence.)

## 6. What it gives for densities

Let $1<\beta\le2$, $f\in\mathcal F_\beta$ ([problem 8](../open-problems.md#a-the-next-term)), and let $g$ be a kernel pilot with bandwidth $b=n^{-1/(2\beta+1)}$. Up to logarithms, per natural length:

* $\eta=b^{\beta-1}=n^{-(\beta-1)/(2\beta+1)}$.
* The noise in $g'$ varies over the length $b$. It contributes $\eta n^{-1/3}/b$ to $\sigma$. This is $n^{-1/3}$ for $\beta=2$.
* $f'$ itself varies by $n^{-(\beta-1)/3}$. For $\beta=2$ this is the same, and for $\beta<2$ it is larger. So $\sigma=n^{-(\beta-1)/3}$.

Wanted is $o(n^{-1/3})$. The term $\eta^2$ needs $\beta>\frac74$. The old linear term $\sigma$ would need $\beta>2$. The new term needs
$$
\tfrac56(\beta-1)\Bigl(\tfrac1{2\beta+1}+\tfrac13\Bigr)>\tfrac13,\qquad\text{that is }\beta>1.716 .
$$
So $\eta^2$ decides, as it should. At $\beta=2$ the new term is $n^{-4/9}$. Corollary 2 alone gives $n^{-1/3+\varepsilon}$ there, which is just not enough.

**What is left for the theorem in problem 8:**

1. *The truth is a line here.* In a density the truth is curved and the noise level varies. Lemmas 1, 3 and 4 seem to allow a curved truth with nearly constant slope. A noise level that varies changes $N$ to first order by $2\sum\frac{\Delta W}h\int_I(\psi-\bar\psi)\,dW=-2\int\psi'H_P\xi\,(W-L_P)$. This too is controlled by the distance of the heights. I have not written this out.
2. *Counts in place of Brownian motion.* A coupling changes scores by about $n^{-1/3}$ per natural length, which is charged linearly. Lemma 1 should be redone for counts. This is the main gap.
3. *A pilot from the same data.* Corollary 3 covers a split sample only.

## 7. Checks

**Simulation**, [program](../sim/varying-slope/check.cpp), [output](../sim/varying-slope/output.txt), [commands](../sim/varying-slope/run.sh).

* **Lemma 1.** In 400 random cases the map never changed the best partition, and the margin held for all 20,351 rivals tried. On $[0,8]$ the chance of a near-tie is about $2.1\,\theta$ for $\theta$ from $0.025$ to $0.2$ (among rivals tried).
* **Lemma 4.** In 1143 pairs with rough $e,e'$ and $\omega=0$ the ratio of the two sides, without $K$, was at most $0.26$. In (2) the ratio reached $1.10$, where the proof allows $1.33$.
* **Rough errors.** $X/(\eta^2T)$ with $T=32$, mesh $\frac1{32}$, at $\eta=0.1$, $0.05$, $0.025$:

| $e$ | $0.1$ | $0.05$ | $0.025$ |
|:--|--:|--:|--:|
| constant | 2.44 | 2.46 | 2.37 |
| square wave, period 8 | 0.89 | 0.87 | 0.87 |
| square wave, period 2 | 0.070 | 0.068 | 0.067 |
| independent signs on cells of length 4 | 1.59 | 1.61 | 1.62 |
| independent signs on cells of length 1 | 0.66 | 0.68 | 0.64 |

There is no resonance, and the constant error is the worst. So $K\eta^2T$ for every $e$ is a reasonable **Conjecture**.

## 8. Dead ends and doubts

* **A time change that varies** (with $\tau'=(1+e)^{-2/3}$) leaves the term $\int_I(\frac{h^2}{12}-(u-m)^2)\,e$ per bin. It has mean zero if the law is stationary, but for rough $e$ no choice of $\tau$ removes it. Lemma 4 makes the time change unnecessary.
* **Symmetry** removes the first order in the gradient only if $e$ has a continuous derivative. For $\beta\le2$ it has none.
* **Counting bins.** With a bounded mean number of bins per length, $\omega$ would not be needed and Theorem 1 would give $\eta^2$ up to logarithms for all $e$. But in simulation the number grows from $1.36$ to $3.39$ as the mesh goes from $\frac18$ to $\frac1{512}$, about like $\delta^{-0.2}$. In fact it cannot be bounded uniformly in $\delta$ and $T$: then the price of the penalty at $e=0$ would be at most $KT\omega$, against [Theorem 2 on few cuts](few-cuts.md#theorem-2-free-knots-with-a-price-paper). This is where $\frac56$ comes from.
* **Least certain** before the referee: that Lemmas 2 to 4 and part 2 of [Q] carry over with the penalty and with $e$, and the passage through $\log\log$ scales in Lemma 2. The referee wrote both out and found no gap.

## 9. Next step

Lemma 1 for counts: shrinking the noise heights means moving observations between bins, and the cost is again one factor $1-\theta$ per bin. To reach $\eta^2$ for all $e$ one must bound the near-ties by something smaller than the number of bins. A better exponent in Lemma 2 is not the way. With any exponent below $\frac12$, Lemma 3 would contradict the lower bound $c_s\theta^{5/6+s}$ of [Theorem 2 on few cuts](few-cuts.md#theorem-2-free-knots-with-a-price-paper).
