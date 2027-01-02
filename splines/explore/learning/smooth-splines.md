# A sharp rule for smooth splines also knows the derivative

*Written by an AI agent. No human has read this. Another AI agent refereed it and found that the theorem stands for all $s\ge2$. Its repairs are worked in, but have not been reread. No literature search was made, so nothing here is claimed to be new.*

## The answer

[Theorem 5 on learning](../../learning.md#4-a-rule-that-matches-the-oracle-knows-the-derivative) says that no choice of cuts is nearly best both for $f^{(s)}$ and for a wrong derivative. It was proved for separate pieces. **It also holds for smooth splines of every order $s\ge2$**, in particular for continuous lines.

| | Result | Status |
|:--|:--|:--|
| [Theorem A](#the-theorem) | Theorem 5 for smooth splines of every order $s\ge2$ | Paper |
| [Check](#numerical-check) | The algebra of Lemma 1 and of the two curves | Simulation |

**The idea.** A change of knots in one window changes the fit everywhere. But we may first put a full break on each side of the window, and then the window is on its own. Three things make this work.

* *A break has a price that does not depend on the length $L$ of the window.* The effect of a break decays geometrically in the number of knots. It is cheap if it is put in a cell that is not very short, and near which the loss is not large.
* *Such cells exist.* If all cells in a stretch are very short, the fit follows the noise and the loss there is large. And if the loss near the window is large at every distance, then it would grow geometrically with the distance. That is impossible, so at some distance it pays to replace the whole stretch.
* *The gain from the two curves of Theorem 5 grows like $L$.* So it beats the price of two breaks when $L$ is large.

## The theorem

The setting is that of [learning](../../learning.md#setting) and [hindsight](../../hindsight.md#setting). The family is that of smooth splines of order $s\ge2$: $s-2$ continuous derivatives, simple knots. $K_\sigma(V)=\|\hat g_V\|^2+2(-1)^s\int G_V\sigma$, and $E_\sigma(V)=K_\sigma(V)-\inf K_\sigma$, with the infimum over all finite sets of knots.

> **Theorem A** (**Paper**). *Let $s\ge2$, let $f\in H^s$ be a density, and let $\mathcal K\subset L^2[0,1]$ be compact. For all $\delta,\eta>0$ there is a $c>0$ such that with probability tending to one the following holds for all smooth splines $V$ of order $s$ and all $\sigma\in\mathcal K$:*
> $$|\{f^{(s)}\ne0,\ |\sigma-f^{(s)}|\ge\delta\}|\ge\eta\quad\Longrightarrow\quad E_{f^{(s)}}(V)+E_\sigma(V)\ge c\,n^{-\frac{2s}{2s+1}}.$$
> *The same holds for $V\in\mathcal V_w$ with both infima over $\mathcal V_w$, if $wn^{1/(2s+1)}\to\infty$.*

**Consequence** (**Paper**). The [corollary of Theorem 5](../../learning.md#4-a-rule-that-matches-the-oracle-knows-the-derivative) holds for smooth splines with the same proof, since that proof uses only the displayed inequality. So a sharp rule for continuous lines reveals $f''$ where it is not zero, given a compact set that contains it.

Theorem A does not need [Theorem 2 on hindsight](../../hindsight.md#2-the-limit), which is open for smooth splines with $s\ge3$.

## Proof

### Step 0: conventions

**Breaks.** A knot of multiplicity $s$ is a full break. Spaces with such knots are limits of smooth splines as in [Proposition 3](../../hindsight.md#continuous-pieces-can-copy-separate-ones), if the break is not an observation: fits converge in $L^2$, so $K_\sigma$ converges for every $\sigma$. The infima do not change if we allow them. We always place breaks where there is no observation. In $\mathcal V_w$ this is the same, since our new cells are short.

**One wrong derivative at a time.** As for Theorem 5, it is enough to find for each $\sigma_0\in\mathcal K$ with $|\{f^{(s)}\ne0,\ \sigma_0\ne f^{(s)}\}|>0$ a neighbourhood in $L^2$ and a $c$ that serves for all $\sigma$ in it. Since $f^{(s)}=0$ almost everywhere on $\{f=0\}$, there are $a_0,s_0>0$ and a set $S$ with $|S|\ge s_0$ on which
$$a_0\le f\le a_0^{-1},\qquad |f^{(s)}|\ge a_0,\quad |\sigma_0-f^{(s)}|\ge a_0,\quad|f^{(s)}|,|\sigma_0|\le a_0^{-1}.$$
Let $\rho>0$ be small, to be chosen last. By Lebesgue's and Vitali's theorems there are finitely many disjoint intervals $I_j$ with centres $x_j\in S$ and $\sum|I_j|\ge s_0/2$, such that with $a_j=f^{(s)}(x_j)$ and $t_j=\sigma_0(x_j)$ we have $|f/f(x_j)-1|\le\rho$ on $I_j$, and the means of $|f^{(s)}-a_j|^2$ and $|\sigma_0-t_j|^2$ on $I_j$ are at most $\rho^4$.
The neighbourhood is $\|\sigma-\sigma_0\|^2\le\rho^4\min|I_j|$. Put $r=|f^{(s)}-a_j|^2+|\sigma-t_j|^2$ on $I_j$, so the mean of $r$ on $I_j$ is at most $5\rho^4$.

Many intervals are used, and not one, so that $s_0$ does not depend on $\rho$.

**Local units.** $h_n=n^{-1/(2s+1)}$. Lengths are measured in units $h_n$ and heights in units $h_n^s$. Then derivatives of order $s$ keep their value, $n\int(\cdot)^2dx=\int(\cdot)^2dv$, and we write $nK$ as $K$. $Z$ is the distribution function of the noise $\xi$ in these units. Near $x_j$ it is close to a Brownian motion with variance $f$ per unit.
Let $D=\hat g_V-f$, and $R=dZ-D\,dv$. So $\int v\,dR=0$ for $v\in V$. For a set $c$ write $\operatorname{mass}(c)=\int_cD^2$.

**A bound on the loss.** With probability tending to one $nL_*\le C_{00}/h_n$. To see this take about $1/h_n$ equal cells, with separate pieces. The bias is at most $C/h_n$. The noise $n\|P\xi\|^2$ has mean at most $C/h_n$, and its variance is $O(1/h_n+h_n^{-2}/n)$, as one sees by writing it as a double sum with the kernel of $P$.
If $E_{f^{(s)}}(V)\ge n^{-2s/(2s+1)}$ there is nothing to prove. So from now on
$$\int_0^{1/h_n}D^2\,dv\le C_0/h_n. \tag{A1}$$

**Constants.** $C,c$ depend on $s$, $a_0$ and $C_T$ (Step 2) only, unless we say otherwise. We take $B_0\ge3$ and $\kappa\le\varkappa$. $A$ depends also on $C_0$ and $s_0$, and so on $f$. The $\varepsilon$ in Step 3 and the $\lambda_0$ in Step 4 are chosen between $H$ and $\kappa$. The further constants are chosen in this order, and each may depend on the earlier ones:
$$C_T,\ B_0,\ q_1,\ \rho_1,\ C_8;\quad K,\ \eta_0,\ M,\ C_*;\quad L,\ \varkappa,\ \pi;\quad A,\ H,\ \kappa,\ \rho;\quad n .$$
Here $\eta_0$ depends on $s$ and $a_0$ only.

### Step 1: the price of a break

B-splines of $V$ belong to $s+1$ consecutive knots, where the ends of the interval count $s$ times. $\tilde N_i$ is the B-spline scaled to have norm one in $L^2$, and $\ell_i$ is the length of its support. Two facts, for all knots with multiplicities at most $s$ and $s\ge2$:

* **(S)** $c_s\sum a_i^2\le\|\sum a_i\tilde N_i\|^2\le C_s\sum a_i^2$. So $|\tilde N_i|\le C\ell_i^{-1/2}$, and its total variation is at most $C\ell_i^{-1/2}$, since B-splines rise and then fall.
* **(Q)** There is a linear map $Q$ from $L^2$ to $V$ with $\|G-QG\|_c\le C|c^*|^s\|G^{(s)}\|_{c^*}$ for every cell $c$, where $c^*$ is the union of the cells at most $s-1$ places from $c$.

By (S) the Gram matrix $\Gamma$ of the $\tilde N_i$ has its spectrum in $[c_s,C_s]$, and it is a band matrix with $\Gamma_{ij}=0$ for $|i-j|\ge s$. So $\Gamma=C_s(1-O)$ with $\|O\|\le1-c_s/C_s$. In the Neumann series for $\Gamma^{-1}$ only powers of at least $|i-j|/(s-1)$ reach the entry $(i,j)$. Hence $|(\Gamma^{-1})_{ij}|\le Cq^{|i-j|}$ with $q=(1-c_s/C_s)^{1/(s-1)}<1$, which depends on $s$ only, whatever the knots.

*Proof of (S) and (Q).* Let $N_i$ be the B-spline with $\sum N_i=1$, with the knots $t_i\le\dots\le t_{i+s}$ and support of length $\ell_i$, and let $I_i$ be the longest cell in the support. So $|I_i|\ge\ell_i/s$. A polynomial $p$ of degree below $s$ is $\sum_ip[t_{i+1},\dots,t_{i+s-1}]N_i$, where $p[\dots]$ is its polar form: symmetric, affine in each variable, and $p[x,\dots,x]=p(x)$. For a spline in $V$ the coefficient of $N_i$ is the polar form of its piece on any cell in the support.
For $g\in L^2$ let $\lambda_i(g)$ be the polar form at $t_{i+1},\dots,t_{i+s-1}$ of the projection of $g$ on polynomials of degree below $s$ on $I_i$. All $t$'s are within $s|I_i|$ of $I_i$, so by scaling $|\lambda_i(g)|\le C|I_i|^{-1/2}\|g\|_{I_i}$.

* (S): for $v=\sum a_iN_i$ we have $a_i=\lambda_i(v)$, so $a_i^2\ell_i\le C\|v\|_{I_i}^2$. Each cell lies in at most $s$ supports. Sum over $i$. The upper bound is clear, and $c\,\ell_i\le\|N_i\|^2\le\ell_i$.
* (Q): let $Q g=\sum\lambda_i(g)N_i$. It keeps polynomials of degree below $s$. If $c$ lies in the support of $N_i$, then $|c|\le|I_i|$, so $\|Qg\|_c\le C\|g\|_{c^*}$. Apply this to $G$ minus its Taylor polynomial. $\square$

*For $s=2$ this is elementary.* If $\tilde N_i$ has the cells $h,h'$, its products with the two neighbours are at most $\frac12\sqrt{h/(h+h')}$ and $\frac12\sqrt{h'/(h+h')}$, with sum at most $2^{-1/2}$. So $q=2^{-1/2}$.

> **Lemma 1.** *Let $Y$ be a finite set of points inside cells of $V$, and $V^Y$ the space with full breaks added at $Y$. Let $e=\hat g_{V^Y}-\hat g_V$. For $y\in Y$ let $b_y$ be the vector of the numbers $\int\tilde N_i\,dR$ for the at most $2s$ B-splines of $V^Y$ that have $y$ among their knots. Let $\sigma\in L^2$, and $G$ with $G^{(s)}=\sigma-f^{(s)}$. Then $\|e\|^2\le C\sum_Y|b_y|^2$ and*
> $$K_\sigma(V^Y)-K_\sigma(V)\le C\sum_{y\in Y}\Bigl(|b_y|^2+\sum_cq^{|c-y|}\bigl(\operatorname{mass}(c)+\|G-QG\|_c^2\bigr)\Bigr).$$
> *Here $c$ runs over the cells of $V$, and $|c-y|$ is the number of knots of $V$ between $c$ and $y$.*

*Proof.* $e$ is the projection on $V^Y$ of $dF_n-\hat g_V$, that is of $R$. So $e=\sum e_i\tilde N_i$ with $e=\Gamma^{-1}b$ and $b_i=\int\tilde N_i\,dR$. A B-spline of $V^Y$ without a point of $Y$ among its knots is a B-spline of $V$, so $b_i=0$. Hence $|e_i|\le C\sum_yq^{|i-y|}|b_y|$.
Let $g=f+G$, so $g^{(s)}=\sigma$. By Lemma 1 on learning $K_\sigma=\|\hat g-g\|^2$ up to a constant, and
$$K_\sigma(V^Y)-K_\sigma(V)=\|e\|^2+2\langle e,\hat g_V-g\rangle=\|e\|^2+2\langle e,D-(G-QG)\rangle .$$
We used that $e$ is orthogonal to $V\ni QG$. Expand $e$, use $2|e_i|\,\|X\|\le$ squares, and that each support has at most $s$ cells. $\square$

Call the bracket for $y$ the *price* of $y$: $\operatorname{price}_\sigma(y)$. For $\sigma=f^{(s)}$ we have $G=0$.

### Step 2: short cells cost much

Let $W$ be a Brownian motion on $[0,\infty)$ with variance per unit in $[a_0/2,2/a_0]$, and $Y_k=[k,k+1)$. Let
$$\Omega_k=\sup_{I\cap Y_k\ne\emptyset}\frac{(\operatorname{osc}_IW)^2}{|I|^{1/2}+|I|^{3/2}},$$
with $I$ an interval in $[0,\infty)$. It has all moments, with bounds that do not depend on $k$.

> **Lemma 2.** *There are random $\tau_k\ge1$ with bounded moments such that for every $\lambda>0$ and every $V$ for which all cells that meet $Y_k$ have length at most $\lambda$,*
> $$\lambda^{-1}\le\tau_k\bigl(1+\operatorname{mass}(Y_k)\bigr).$$

*Proof.* $V$ is a spline space and $D=\hat g_V-f$ for the noise $W$. Let $\theta$ be small and $\lambda\le\theta r/(s+1)$ with $r=2^{-i}$. Cut $Y_k$ into $1/r$ groups of length $r$. The first and the last part of length $\theta r$ of a group each contain $s$ knots. There $G_V$ is zero. By Rolle's theorem $G_V^{(s-2)}$ has two zeros in each of the two parts. Between them the mean of $G_V^{(s-1)}=W-\int D+\text{const}$ is zero. This is where $s\ge2$ is used.
So there are intervals $J_1,J_2$ in the two parts for which the means of $W$ differ by at most $\int|D|\le\sqrt r\,\|D\|$ over the group. For small $\theta$ they differ by at least $c\sqrt r$ with probability at least $\frac12$, for all such $J_1,J_2$ at once, since $W$ changes by $2c\sqrt r$ over the group and little in the two parts. Then the group has mass at least $c^2$.
The groups are independent. So with probability at least $1-e^{-c/r}$ at least a quarter of them are such, and $\operatorname{mass}(Y_k)\ge c/r$. This event does not depend on $V$. Let $r_*$ be the largest $2^{-i}$ such that it holds for all $r=2^{-i'}\le r_*$. Then $P(r_*<r)\le Ce^{-c/r}$. If $\lambda\le c\,r_*$, then $\operatorname{mass}(Y_k)\ge c/\lambda$. Otherwise $\lambda^{-1}\le C/r_*$. So $\tau_k=C(1+1/r_*)$ will do. $\square$

Put $T_k=(1+\Omega_k)^2(1+\tau_k)$. These are bounded by a stationary sequence with finite mean. By the maximal ergodic theorem there is a $C_T$ such that with probability at least $\frac34$
$$\sum_{k\le x}T_k\le C_T(1+x)\qquad\text{for all }x\ge0. \tag{A2}$$

### Step 3: windows

A window is an interval $[0,L]$ in local units, around a point of the middle half of some $I_j$, with $L$ an even integer. Its surroundings $U$ have length $H$, and the window is in their middle. The $U$ of different windows are disjoint. There are $N_w\ge cs_0/(Hh_n)$ windows in all.

**Two curves**, as in the [proof of Theorem 5](../../learning.md#proof-of-theorem-5), with cells of length $h=1$. Let $\vartheta=KL^{-s}\le1$, $d=\vartheta(t_j-a_j)$, and
$$q(v)=d\,\bigl(\tfrac{v^s}{s!}-\text{its projection on polynomials of degree below }s\text{ on }[0,L]\bigr),\qquad\|q\|_{[0,L]}^2=c_sK^2(t_j-a_j)^2L .$$
Let $\nu$ be the noise defined there. It is a polynomial of degree below $s$ on each $[i,i+1]$. On the *even* cells $[2i,2i+2]$ it is orthogonal to polynomials of degree below $s$. On the *odd* cells $[0,1],[1,3],\dots,[L-1,L]$ it has the same moments as $q$. Let $\zeta=\int_0\nu$. It may be large, of a size that depends on $K$ and $L$. This does not matter.

**Good windows.** A window is good if there is a continuous path $W$ on $U$ with $|Z-W|<\kappa$ on $U$, both zero at the left end of the window, and

* (a) $|W-\zeta|\le\varkappa$ on $[0,L]$, where $\varkappa^2L\le1$,
* (b) (A2) holds up to the ends of $U$ for the path $W(L+\cdot)-W(L)$ on the right, and for the mirrored path on the left.

(b) uses only what is outside the window. For Brownian motion (a) and the two parts of (b) are independent. By the Cameron–Martin formula (a) has probability at least $e^{-\|\nu\|^2/a_0}P(\sup_{[0,L]}|W|\le\varkappa)$, since this set is symmetric. So all three have probability at least $2\pi>0$, where $\pi$ depends on $K,L,\varkappa$, and not on $H$.

*With probability tending to one at least $\pi N_w$ windows are good.* Let $\mathcal G$ be the set of paths with (a) and (b), and $F(Z)=(1-\operatorname{dist}(Z,\mathcal G)/\kappa)_+$ in the supremum norm. $Z$ on $U$ converges in law to Brownian motion, uniformly over the windows, and for two different windows the limits are independent. (If not, take a subsequence on which $f$ and $d$ at the windows converge.)
In detail: the limits of finitely many values follow from Lindeberg's theorem, and the covariance of the noise in two disjoint windows is $O(h_n)$. Tightness in the supremum norm follows from $\mathbb E|Z(u)-Z(v)|^4\le C(|u-v|^2+\frac{|u-v|}{nh_n})$ for points on a grid, and monotonicity between them. $F$ is bounded and continuous, so its means and covariances converge along each such subsequence.
So $\liminf\mathbb EF\ge2\pi$ uniformly, and the covariances of $F$ for two windows tend to zero uniformly. By Chebyshev's inequality the mean of $F$ over the windows is at least $\pi$ with probability tending to one. Windows with $F>0$ are good.

**Tame windows.** This depends on $V$ and $\sigma$. A window is tame if for every interval $I$ with $U\subset I\subset I_j$
$$\int_ID^2\le A|I|,\qquad\int_Ir\le\rho^2|I| . \tag{A3}$$
By (A1) and the maximal inequality, the surroundings of windows that fail the first part have total length at most $CC_0/(Ah_n)$. So their share is at most $CC_0/(As_0)$, whatever $H$ is. We take $A$ so large that this is at most $\pi/4$. The share of those that fail the second part is at most $C\rho^2/s_0\le\pi/4$. So *at least $\frac\pi2N_w$ windows are good and tame*, for all $V$ and $\sigma$ at once.

**Facts on a good and tame window.** We take $\rho$ so small that $\rho^2H^{2s+1}$ is as small as we like. "Tiny" means at most a constant times this.

* *Long cells cost.* $\hat g_V$ is a polynomial of degree below $s$ on a cell, and $f$ is a polynomial of degree below $s$ plus $a_jv^s/s!$ plus an error. So for a cell, or a part $c$ of a cell, in $U$
$$\operatorname{mass}(c)\ge c_0|c|^{2s+1}-\text{tiny}. \tag{A4}$$
  This does not involve the noise. So all cells in $U$ have length at most $C(AH)^{1/(2s+1)}$.
* *The term with $G$.* Let $G^{(s)}=\vartheta(\sigma-f^{(s)})$. By (Q) and (A4), for a cell near the window $\|G-QG\|_c^2\le C|c^*|^{2s+1}+\text{tiny}\le C\operatorname{mass}(c^*)+\text{tiny}$.
* *What is far away does not matter.* For $y$ at distance at most $H/8$ from the window, the cells at distance above $H/4$ contribute at most $1$ to $\operatorname{price}(y)$.

*Proof of the last fact.* Let $\varepsilon>0$. Let $c$ be a cell, or its part in $I_j$, whose far end is at distance $x\ge H/8$. By (A3), and the calculation for (A4), $c_0|c|^{2s+1}\le CAx+C|c|^{2s}\rho^2x$. So $|c|\le\varepsilon x$ if $H$ is large and $\rho$ small. So there are at least $1/(4\varepsilon)$ knots between the distances $x$ and $2x$. A cell at distance between $2^iH/4$ and $2^{i+1}H/4$ then has the weight $q^{|c-y|}\le2^{-P(i+1)}$ with $P=\log_2(1/q)/(4\varepsilon)$.
By (A3) and (Q) the cells there have $\operatorname{mass}(c)+\|G-QG\|^2_c$ at most $CA\,2^iH+C(2^iH)^{2s+1}$ in all. The sum over $i$ is small if $P\ge C\log(AH)$. So take $\varepsilon=c/\log(AH)$, which is allowed for large $H$. Cells outside $I_j$ have $i$ with $2^iH\ge c|I_j|/h_n$, so the weight is at most $C_{H,\rho}h_n^P$, while the sum of all $\operatorname{mass}(c)+\|G-QG\|_c^2$ is at most $C_0/h_n+Cn\|\sigma-f^{(s)}\|^2$. With $P>2s+1$ this tends to zero. $\square$

### Step 4: either a gain, or a small loss near the window

Fix a good and tame window. Write $x$ for the distance from the window.

**Ticks.** These are the places where we may put a break. Call a cell *long* if it is longer than $B_0$. Let $z$ be the $s$-th knot to the right of $L$.

* For each long cell to the right of $z$: one tick, in its middle third.
* For each $k\ge B_0+1$ such that $L+Y_k$ is to the right of $z$ and meets no long cell: one tick, in the middle third of the longest cell that meets $L+Y_k$.

So a cell has at most $B_0+2$ ticks. Let $y_0^+\le y_1^+\le\cdots$ be the ticks in order, and $x_j^+$ their distances. In the same way $y_j^-$ on the left, from the left end of the window. Let $J_j=[y_j^-,y_j^+]$, $m_j=\operatorname{mass}(J_j)$ and $\Delta_j=m_{j+1}-m_j$. We use ticks with $x\le H/8$, and $j\le K_H$. By the bound on the cells, $K_H\ge cH/(AH)^{1/(2s+1)}-C_{B_0}$, a power of $H$.

**The price of a tick.** Let $y$ be a tick that belongs to $Y_k$ (for a long cell, the $Y_k$ that contains $y$), in a cell of length $\lambda$. A B-spline with $y$ among its knots has a support of length $\ell\ge\lambda/3$. There are $s$ knots between $y$ and the window, so the support does not touch the window. Integrate by parts:
$$\Bigl|\int\tilde N_i\,dR\Bigr|^2\le C\,\frac{\operatorname{osc}(Z)^2}\ell+2\operatorname{mass}(\operatorname{supp}\tilde N_i)
\le C\,\Omega_k\bigl(\ell^{-1/2}+\ell^{1/2}\bigr)+C\,\frac{\kappa^2}\ell+2\operatorname{mass}(\operatorname{supp}\tilde N_i).$$
For $\Omega_k$ we extend the support by the cell of $y$, so that it meets $Y_k$, and its length is still at most $4\ell$. Now $\Omega_k\ell^{1/2}\le\Omega_k^2+\ell$, and $\ell\le C(1+\operatorname{mass}(\operatorname{supp}\tilde N_i))$ by (A4). If $\lambda\le1$, then
$\Omega_k\lambda^{-1/2}\le\Omega_k^2\tau_k+1+\operatorname{mass}(L+Y_k)$ by Lemma 2. So
$$\operatorname{price}(y)\le C\Bigl(T_k+1+\operatorname{mass}(L+Y_k)+\sum_cq^{|c-y|}\operatorname{mass}(c)\Bigr), \tag{A5}$$
where the third term is absent for a long cell. This holds for $\sigma=f^{(s)}$ and for the $m$ of Step 5.

*Lemma 2 for the sample.* $Z$ is only within $\kappa$ of $W$. The means in the proof change by at most $2\kappa$, which does not matter for cells above a length $\lambda_0$, if $\kappa\ll\sqrt{\lambda_0}$. In a tame window the mass is at most $AH$ and $\tau_k\le C_T(1+H)$, so for suitable $\lambda_0(A,H)$ it is impossible that all cells that meet $L+Y_k$ are shorter than $\lambda_0$. Hence Lemma 2 holds with $2\tau_k$, and $\kappa^2/\ell\le1$, if $\kappa$ is small given $A$ and $H$.

*In ticks.* Between a cell that lies between ticks $i$ and $i+1$ and the tick $j$ on the same side there are at least $|i-j|/(B_0+2)-2$ knots. If it is on the other side there are more. And $L+Y_k$ lies within $3(B_0+2)$ ticks of its tick, or before tick $0$. So with $q_1=q^{1/(B_0+2)}$ and $C'$ that depends on $B_0$
$$\operatorname{price}(y_j^-)+\operatorname{price}(y_j^+)\le C'\Bigl(T_j^-+T_j^++1+q_1^j\,m_0+\sum_{i\ge0}q_1^{|i-j|}\Delta_i\Bigr). \tag{A6}$$
$T_j^\pm$ are the $T_k$ of the two ticks. Different ticks on a side have different $k$. The cells beyond tick $K_H$, up to distance $H/4$, count with weight at most $C'q_1^{K_H-j}$, and have mass at most $AH$.

**The competitor.** Let $V'$ be $V$ with breaks at $y_j^\pm$, and with separate pieces between them: the even cells in $[0,L]$, and cells of length between $1$ and $2$ outside. On even cells the fit does not see $\zeta$, so by (a) and (b) its loss on $J_j$ is at most
$$C(L+x_j^-+x_j^+)+C\sum_{k\le x_j^\pm+1}\Omega_k\le C_5(L+x_j^-+x_j^+), \tag{A7}$$
where $C_5$ depends on $C_T$, but not on $B_0$, $K$ or $L$. With $D^Y=D+e$ for the space with the two breaks, $\|D^Y\|_{J_j}^2\ge\frac12m_j-\|e\|^2_{J_j}$. So by Lemma 1, $V'$ has lower loss than $V$ by at least
$$\tfrac12m_j-C_5(L+x_j^-+x_j^+)-C\bigl(\operatorname{price}(y_j^-)+\operatorname{price}(y_j^+)\bigr). \tag{A8}$$

*Case I: for some $j\le K_H$ this is at least $1$.*

*Case II: it is less than $1$ for all $j\le K_H$.* We show that then $m_L\le2C_8L$, where $C_8$ depends on neither $K$ nor $L$.

*Distances.* The stretch up to $y_j^+$ consists of long cells, of at most $C_{B_0}+(s+2)B_0$ units near the window, and of units with a tick. Units that meet a long cell without lying in it are at most two per long cell. By (A4), long cells satisfy $|c|\le CB_0^{-2s}\operatorname{mass}(c)+\text{tiny}$, also for the part up to $y_j^+$ of the cell of $y_j^+$. So $x_j^\pm\le C_{B_0}+j+CB_0^{-2s}m_j$. Choose $B_0$ such that the last term, times $2C_5$, is at most $\frac18m_j$. Case II gives, for $L\ge C_{B_0}$ and $j\le K_H$,
$$m_j\le C_6(L+j)+C_6\bigl(\operatorname{price}(y_j^-)+\operatorname{price}(y_j^+)\bigr). \tag{A9}$$

*Sum with weights.* Let $\sqrt{q_1}\le\rho_1<1$ and $0\le j_0\le K_H/2$, and
$$S=\sum_{j=j_0}^{K_H}\rho_1^{\,j-j_0}m_j .$$
Insert (A6) in (A9) and sum. Write $E$ for the sum of all terms at the far end, which is at most $\rho_1^{K_H-j_0}$ times a power of $AH$, with a constant that may depend on $\rho_1$. With constants $C_7$ that do not depend on $\rho_1$:

* The terms $L+j$ give at most $C_7(1-\rho_1)^{-2}(L+j_0)$.
* The terms $T_j$: by (A2) their partial sums up to $j$ are at most $C(1+x_j+B_0)\le C_7(L+j+m_j)$. Summation by parts gives at most $(1-\rho_1)C_7S+C_7(1-\rho_1)^{-2}(L+j_0)+E$.
* The terms $q_1^jm_0$ and $\Delta_i$ with $i<j_0$ give at most $q_1^{j-j_0}m_{j_0}$ each, so at most $C_7m_{j_0}$ in all.
* The terms $\Delta_i$ with $i\ge j_0$: since $\rho_1\ge\sqrt{q_1}$, they give at most $C_7\sum_{i\ge j_0}\rho_1^{i-j_0}\Delta_i+E\le C_7(\rho_1^{-1}-1)S+2E$, by summation by parts.

The $m_j$ increase, so $m_{j_0}\le2(1-\rho_1)S$. So all terms with $S$ on the right add up to at most $C_7'(1-\rho_1)S$. Choose $\rho_1$ so close to $1$ that this is at most $\frac12S$. Then $S\le C(L+j_0)+2E$. And $E\le1$ if $H$ is large, since $K_H$ is a power of $H$ while $j_0$ will be at most $L$. This gives
$$m_{j_0}\le C_8(L+j_0),\qquad\sum_{i\ge j_0}\rho_1^{\,i-j_0}\Delta_i\le C_8(L+j_0)\qquad(j_0\le L). \tag{A10}$$

### Step 5: two curves, in Case II

Let $m=(1-\vartheta)f^{(s)}+\vartheta\sigma$, with the same $\vartheta=KL^{-s}$ for all windows. So $K_m=(1-\vartheta)K_{f^{(s)}}+\vartheta K_\sigma$, and for all $V,V'$
$$K_m(V)-K_m(V')\le E_{f^{(s)}}(V)+E_\sigma(V). \tag{A11}$$
Near the window $m=f^{(s)}+d$ up to an error with square integral at most $C\rho^2H$. So up to polynomials of degree below $s$, which do not matter between two breaks, the target with derivative $m$ is $f+q+\text{tiny}$.

**Two cheap breaks near the window.** Let $\eta_0$ be small, to be chosen from $s$ and $a_0$. Consider the units $L+Y_k$ with $B_0+1\le k\le\eta_0L$ that are to the right of $z$ and do not meet a cell longer than $M$. Here $M$ is a new, larger bound. The ticks up to distance $\eta_0L$ are fewer than $L$, so this stretch lies within $J_L$, and $m_L\le2C_8L$.
By (A4) the parts of cells in this stretch that are longer than $M$ have total length at most $CM^{-2s}m_L+1$. So for $M$ and then $L$ large, at least $\frac12\eta_0L$ units remain. For each take $y$ in the middle third of the longest cell that meets it. (A5) holds for these $y$. Sum it over them:

* $\sum T_k\le C_T(1+\eta_0L)$, and $\sum\operatorname{mass}(L+Y_k)\le m_L$.
* Each cell has at most $M+2$ of these $y$, so the last terms with $c\subset J_L$ give at most $C(M+2)m_L$.
* The cells beyond tick $L$ give at most $C(M+2)C'\sum_{i\ge L}q_1^{i-L}\Delta_i+CL\le C_ML$ by (A10) with $j_0=L$. (Here $CL$ stands for the cells beyond distance $H/4$, and $q_1\le\rho_1$.)

So the mean price is at most some $C_*$, which depends on $M$ and $\eta_0$ but not on $L$. Take $y^+$ with at most this price, and $y^-$ in the same way on the left. Let $J=[y^-,y^+]$. Its length outside the window is at most $2\eta_0L+2M\le3\eta_0L$.

**The gain.** Let $V^Y$ be $V$ with the two breaks. Then $K_m(V^Y)\le K_m(V)+CC_*$ by Lemma 1, and $\|e\|^2\le CC_*$. By (A10) $\|D\|^2_J\le2C_8L$. Since $\|q\|^2_{[0,L]}\ge c_sa_0^2K^2L$, for $K$ large and then $L$ large
$$\|\hat g_{V^Y}-(f+q)\|_J\ge\tfrac{15}{16}\|q\|_{[0,L]}-\|e\|_J,\qquad\text{so}\qquad\|\hat g_{V^Y}-(f+q)\|_J^2\ge\tfrac9{16}\|q\|_{[0,L]}^2-4\|e\|_J^2 .$$
Here we used $(x-y)_+^2\ge\frac34x^2-3y^2$.
Let $V'$ have, between $y^-$ and $y^+$, separate pieces on the *odd* cells in $[0,L]$, and on cells of length between $1$ and $2$ outside.

* On $[0,L]$ the noise $\nu$ acts like $q$. So the fit is the projection of $f+q$, up to noise of squared norm at most $C\varkappa^2L\le C$. Its squared distance to $f+q$ is at most $C(|a_j|+|d|)^2L+C\le CL$.
* Outside, the fit has squared distance at most $CL$ to $f$, as in (A7). And $|q|\le C|d|L^s=CK|t_j-a_j|$ there, so $\|q\|^2\le C\eta_0K^2(t_j-a_j)^2L\le\frac1{32}\|q\|^2_{[0,L]}$ for a small $\eta_0$ that depends on $s$ only.

So $K_m(V^Y)-K_m(V')\ge(\frac9{16}-\frac1{16})\|q\|^2_{[0,L]}-CL-4\|e\|_J^2$, and
$$K_m(V)-K_m(V')\ge\tfrac12c_sa_0^2K^2L-CL-CC_*\ge1$$
if $K$ is large, and then $L$ is large.

### Step 6: all windows together

There are at least $\frac\pi2N_w$ good and tame windows. Let $n_1$ and $n_2$ be the numbers in Case I and Case II.

Change $V$ in all windows of Case I at once: first add all the breaks, then replace the pieces between each pair. In Lemma 1 the price is a sum over the breaks, and $\sum\|e\|^2_{J}\le\|e\|^2\le C\sum|b_y|^2$ over the different intervals $J$. The intervals $J\subset U$ are disjoint, and between breaks $K_\sigma$ is a sum. So the gains add up, and $nE_{f^{(s)}}(V)\ge n_1$.
For Case II use $K_m$ and (A11), and add the breaks of all these windows at once. Now $e$ comes from all breaks together, so $\|e\|_J^2$ may be large for some windows. But only the sum over the windows matters, and $\sum_J4\|e\|_J^2\le C\sum_Y|b_y|^2\le Cn_2C_*$. So the gains add up to at least $n_2$ as in Step 5, and $n(E_{f^{(s)}}(V)+E_\sigma(V))\ge n_2$. So
$$E_{f^{(s)}}(V)+E_\sigma(V)\ge\frac{\pi N_w}{4n}\ge\frac{c\,\pi s_0}{H}\,n^{-1+\frac1{2s+1}} .$$

For $\mathcal V_w$ nothing changes. The new cells have length at most $2h_n<w$, and the other cells are only cut. And (A1) holds since $E_{f^{(s)}}$ within $\mathcal V_w$ small implies $nL(V)\le C_0/h_n$: the equal cells in Step 0 are in $\mathcal V_w$. $\square$

## Where the proof was attacked

* **Dependence of the constants.** $A$ must not depend on $H$ or $\rho$. That is why there are many intervals $I_j$, and why the maximal inequality is used for windows with disjoint surroundings. $\pi$ must not depend on $H$: (b) holds with a fixed probability at all distances at once.
* **The good windows are rare, and $V$ is chosen with the sample.** So a bound on the average loss says little about the loss at good windows: it may be as large as $A\approx C/\pi$ per unit there. Step 4 gets rid of $A$. It uses only that no replacement in the surroundings pays. $A$ enters through $E$ alone, and $H$ is chosen after it.
* **Large noise in the window.** $\zeta$ grows with $L$. So no tick may have a B-spline that reaches into the window. That is why ticks have $s$ knots between them and the window.
* **Clusters of knots.** They give no trouble, since breaks are put only into the longest cell of a unit, and the decay counts knots and not distance. A long cell does, as the decay does not see its length. Hence one tick per long cell, and (A4).
* **Order $s=1$.** Lemma 2 is false there: the noise of a histogram may be zero at many cuts close together. The proof is for $s\ge2$ only. For $s=1$ there is the proof in Lean.

## Numerical check

[Code](smooth-splines/check.py), [output](smooth-splines/check.txt) (**Simulation**). In the local model with random knots, whose gaps range from $0.01$ to $3$, and $s=2,3,4$: the numbers $b_i$ away from the break are zero up to rounding, $e$ decays at least like $0.73^{|i|}$, and for $\sigma=1.3\,f^{(s)}$ the change of $K_\sigma$ stays below the bound in Lemma 1 with $C=1$, weights $0.8^{|c-y|}$ and $|c|^{2s+1}$ in place of $\|G-QG\|_c^2$.
For $s=2,3$ the even cells do not see $\nu$, and the odd cells see $q$. This tests the algebra, not the theorem. For $s=4$ the bound is so generous that the test says nothing, and breaks were put only in cells longer than $0.1$.

## What is open

* **Other smoothness.** With knots of a fixed multiplicity between $1$ and $s$ the proof seems to go through for $s\ge2$, with zeros of $G_V$ counted with multiplicity. This was not checked in detail (**Conjecture**).
* **The limit for smooth splines with $s\ge3$.** Lemma 1 has the decay that [Lemma 2 on hindsight](../../hindsight.md#proof-of-theorem-2) lacks for $s\ge3$. Whether it gives Theorem 2 there was not tried.
* **The size of $c$.** The proof gives a very small constant.
* **Lean.** Nothing here is in Lean. For $s=2$ Lemma 1 is the natural start.
