# Ranking the bin rules for regular histograms at second order

For classical likelihood AIC see [section 13](#13-classical-aic-and-forward-kl). The [joint proposition](#15-the-second-order-cost-of-correcting-expected-optimism) compares classical AIC and least-squares CV with exact expected optimism over all positive integer counts.

Status of sections 0–12: paper proof by an AI. An independent AI referee found no error in the theorems, and its repairs are included. No human has read it. **On $[0,1]$ Lean verifies Theorem 1 for local forms with fixed lag weights, with $\rho$ given by formula (1) and not as a limit of correlations ([`share_law`](../lean/RegularSecond/Share/Main.lean)), Theorem 6 ([`plug_in_share`](../lean/RegularSecond/Share/PlugIn.lean)), Theorem 2 with $\hat B=0$, Theorem 3(a), and that hindsight is worth $\gamma_n(1+o(1))$ in expectation** ([details](regular-second-order-lean.md)). P1 to P8 are in [regular-second-order.md](regular-second-order.md), Q1 to Q10 in [regular-second-order-line.md](regular-second-order-line.md). Cited, not proved: KMT (through P2), Giné-Latała-Zinn (through Q2), Bernstein, Gaussian concentration. P5 is not used. Section 3 replaces it.

## 0. Setting

$\Omega$ is $[0,1]$, $[0,\infty)$ or $\mathbb R$. $f$ is a nonuniform density in $H^1(\Omega)$ with **(S)**: $\omega(\delta)=O(\delta^{1/2})$ for the $L^2$ modulus $\omega$ of $f'$. No tail condition. $f(0)>0$ is allowed.

*Menu:* origin $0$ and $m=1/h$ an integer in $[n^{1/3}/\log n,\ n^{1/3}\log n]$. Infima of $M$ are over all grids of [regular-second-order-line.md](regular-second-order-line.md).

$$A=\int f'^2,\quad m_0^3=\tfrac{An}6,\quad\gamma_n=\frac{\|f\|\sqrt{m_0\log m_0}}n,\quad V=\frac{2\|f\|^2m_0}{n^2},\quad r=\frac{\int f'^2f}{A\|f\|^2},\quad\ell=\sqrt{\tfrac32\log m_0}.$$

So $\sqrt{V/3}\,\ell=\gamma_n$. Bin $j$ has count $N_j$, probability $p_j$, $\xi_j=N_j-np_j$. $D=L-M$. Put $k=m-m_0$ and
$$M^\circ(G)=\frac1{nh}+\frac{Ah^2}{12}.$$

By Q1 and (S), $M=M^\circ-\|f\|^2/n+O(h^{5/2}+n^{-1})$, and $\inf M=\min M^\circ-\|f\|^2/n+O(n^{-5/6})$ with $n^{-5/6}=o(\gamma_n)$. For $|m/m_0-1|\le\frac12$,
$$\frac{ck^2}{m_0n}\le M^\circ-\min_{h>0}M^\circ\le\frac{Ck^2}{m_0n}.\tag{0}$$

"With high probability" (whp) means off an event of probability $O(n^{-C})$, for any $C$ fixed in advance.

$$T_l=\frac1{n^2h}\sum_jN_jN_{j+l},\qquad S_l=\frac1{2n^2h}\sum_{j,\,j+l\text{ both bins}}(N_{j+l}-N_j)^2,\qquad W(G)=(P_n-P)(f_G-f).$$

## 1. Results

**Theorem 1 (selection).** Let $\hat G$ minimize $C(G)$ over the menu, where
$$C(G)=c_n+\alpha_nM^\circ(G)+Z(G)+R(G),$$
$c_n$ is random but the same for all $G$, $\alpha_n\ge\alpha>0$, $\alpha_n=n^{o(1)}$, $Z$ is a local form (section 4) with $s_Z>0$, and

- (R1) $\sup_{\rm menu}|R|/(\alpha_nM^\circ)=o_p(1)$,
- (R2) for each $\theta>0$, uniformly on $|m/m_0-1|\le\frac12$, $|R|\le\theta\alpha_n(M^\circ-\min M^\circ)+o_p(\gamma_n)$.

Then
$$\frac{\inf M-L(\hat G)}{\gamma_n}\to\rho\quad\text{in probability},\qquad\rho=\lim\mathrm{corr}(\tilde Z(G),\tilde D(G)),$$
with $\tilde{\ }$ meaning "minus the average over the window $|k|\le m_0^{3/4+\eta}$". The limit $\rho$ does not depend on $\eta$ and is given by (7).

We call this limit $\rho$ the *share* of the rule.

**Theorem 2 (lag rules).** Fix $a_l=a_{-l}$, $a_l=0$ for $|l|>K$, not all $0$, and $s=\sum_{l\in\mathbb Z}a_l$. Let
$$C_a=sT_0-2\sum_{l=1}^Ka_lS_l+\frac\beta{nh}+\frac{\hat Bh^2}{12},\qquad\hat B=B+o_p\big(n^{-1/12}(\log n)^{1/4}\big),$$
with constants $\beta,B$ such that
$$\alpha:=a_0+\beta=\frac BA-s-12\sum_{l\ge1}l^2a_l>0.$$
Then the share is
$$\rho=\frac{a_0-a_1}{\sqrt{\sum_{l\ge0}(a_l-a_{l+1})^2+3rs^2}}.\tag{1}$$

On $\mathbb R$, $S_l=T_0-T_l$ and $C_a=\sum_{l\in\mathbb Z}a_lT_l+\dots$. **On $[0,1]$ and $[0,\infty)$ with $f(0)>0$ the raw form $\sum a_lT_l$ is wrong**, since the lost pairs shift its mean by order $f(0)^2h\gg M$.

| rule | $C_a$ | $\rho$ |
|---|---|---|
| least squares cross-validation | $a_0=-1,\ \beta=2,\ B=0$ | $-(1+3r)^{-1/2}$ |
| $\|\hat f_G\|^2+\hat Ah^2/6$, $\hat A$ free of $G$ | $a_0=1,\ \beta=0,\ B=2A$ | $(1+3r)^{-1/2}$ |
| same with $\hat A_G=2(S_1-\frac1{nh})/h^2$ | $a_0=\frac43,\ a_1=-\frac16,\ \beta=-\frac13,\ B=0$ | $9/\sqrt{82+108r}$ |
| biased cross-validation, times 12 | $a_0=2,\ a_1=-1,\ \beta=10,\ B=0$ | $3/\sqrt{10}$ |
| $\|\hat f_G-\hat f_{G/2}\|^2-\frac1{4nh}$ | (section 6) | $-\frac16\big/\sqrt{\frac13(\frac23+\frac34r)}$ |

**Theorem 3 (best weights).** Let $\Sigma_K=\sum_{l=1}^K(2l+1)^2=\frac{(K+1)(2K+1)(2K+3)}3-1$ and
$$\rho_K=\sqrt{\frac{\Sigma_K}{\Sigma_K+1}}=\sqrt{1-\frac3{(K+1)(2K+1)(2K+3)}}.$$

- (a) Among the rules of Theorem 2 with $s=0$ and at most $K$ lags, the largest share is $\rho_K$. It is attained, up to a factor, only by $a_l=-\frac{(K+1)^2-l^2}{\Sigma_K}$ for $1\le l\le K$, $a_0=-2\sum_{l\ge1}a_l$. Then $B=0$ and $\alpha=\frac{2K(K+1)(K+2)(2K+1)(2K+3)}{5\Sigma_K}$. $K=1$ is biased cross-validation.
- (b) For given $r$, over all $s$, the largest value of (1) is $\big(1-\frac1{1+\Sigma_K+1/(3r)}\big)^{1/2}>\rho_K$, at $a_l-a_{l+1}\propto-\frac{2l+1}{\Sigma_K+1/(3r)}$, $1\le l\le K$, with $a_0-a_1\propto1$. A rule that estimates $r$ consistently attains it.
- (c) For fixed weights with $s\ne0$, $\inf_f\rho\le0$ over the densities under (S). So $\rho_K$ is the largest share that fixed weights guarantee for every $f$ under (S).
- (d) Let $w_G(i,j)=w_G(j,i)$ be any bounded deterministic weights, which may depend on $i$ and $G$, with $w_G(i,j)=0$ for $|i-j|>K$ and $\sum_jw_G(i,j)=0$. Let $Z(G)=\frac1{n^2h}\sum w_G(i,j)(\xi_i\xi_j-\mathbb E\xi_i\xi_j)$. Then, with $\langle\cdot\rangle$ the average over the window,
$$\big\langle\mathrm{Cov}(\tilde Z,\tilde D)\big\rangle\le\rho_K\big\langle\mathrm{Var}\tilde Z\big\rangle^{1/2}\big\langle\mathrm{Var}\tilde D\big\rangle^{1/2}+o(V).$$

**Theorem 4 (many lags).** For the weights in 3(a) with $K=K_n\to\infty$, $K_n=n^{o(1)}$, the share is $1$.

**Theorem 5 (spline fitted to the histogram).** Let $\Pi$ be the $L^2(\Omega)$ projection on the continuous linear splines with knots $0,\delta,2\delta,\dots$ (all multiples on $\mathbb R$; on $[0,1]$, $1/\delta$ an integer), $\delta\asymp n^{-1/4}$. The rule $\|\hat f_G-\Pi\hat f_G\|^2$ has share $1$.

**Theorem 6 (plug-in).** Let $\hat h/h_0-1=o_p(n^{-1/12}(\log n)^{1/4})$, $h_0=1/m_0$. Round $\hat h$ to a deterministic menu which has relative gaps $O(n^{-1/12})$ and $n^{o(1)}$ members in $h_0(1\pm n^{-1/12}(\log n)^{1/4})$, for example a geometric one with ratio $1+n^{-1/12}$ (rounded so that $1/h$ is an integer). The share is $0$.

**Theorem 7 (expectations).** $\big(\inf M-\mathbb EL(\hat G)\big)/\gamma_n\to\rho$ in Theorems 2 (deterministic $\hat B$), 3(a), 4 and 5, for the nested double bins, and for hindsight on the menu ($C=L$, share $1$).

## 2. Two facts about (S)

**(F1)** For every interval $I\subset\Omega$ of length $h\le\frac12$, $\int_If'^2\le Ch\log^2(1/h)$. So $\int_I|f'|\le Ch\log(1/h)$.

*Proof.* Let $u_i$ be the averages of $u=f'$ over cells of length $2^{-i}$. Then $\|u-u_i\|^2\le2\omega(2^{-i})^2\le C2^{-i}$. So $u_{i+1}-u_i$ has $L^2$ norm $\le C2^{-i/2}$ and is constant on cells of length $2^{-i-1}$, hence is bounded by $C$. So $\|u_i\|_\infty\le C(i+1)$. Take $2^{-i}\asymp h$. $\square$

**(F2)** If $\phi_j\ge0$ are densities on intervals $I_j$ of length $Ch$ with bounded overlap, $\phi_j\le1/h$, and $u_j=\int\phi_jf'$, then $h\sum_j\int\phi_j(f'-u_j)^2\le C\omega(Ch)^2\le C'h$.

*Proof.* $\int\phi_j(f'-u_j)^2\le h^{-2}\iint_{I_j^2}(f'(x)-f'(y))^2$. Sum over $j$ and integrate over $x-y$. $\square$

## 3. Maxima of linear plus quadratic Gaussian forms

Let $w$ be a standard normal vector, $X_i=w^\top A_iw-\mathrm{tr}A_i+b_i^\top w$, $i\le N$, $A_i$ symmetric. So $\mathrm{Var}X_i=2\|A_i\|_{HS}^2+|b_i|^2$. Let $q=\max\|A_i\|_{op}$.

**Lemma 1.** Let $N\to\infty$ and $q\le N^{-c}$, $c>0$ fixed.
- *Upper.* If $\max\mathrm{Var}X_i\le1+o(1)$, then $\max X_i\le(1+o_p(1))\sqrt{2\log N}$.
- *Lower.* If $\mathrm{Var}X_i=1+o(1)$ uniformly and $\max_{i\ne j}\mathrm{Cov}(X_i,X_j)\le o(1)$, then $\max X_i\ge(1-o_p(1))\sqrt{2\log N}$.

*Proof.* For $|\theta|q\le\frac14$, with $\lambda$ the eigenvalues of $A_i$,
$$\Lambda_i(\theta)=\log\mathbb Ee^{\theta X_i}=\sum_\lambda\big[-\tfrac12\log(1-2\theta\lambda)-\theta\lambda\big]+\tfrac{\theta^2}2b_i^\top(1-2\theta A_i)^{-1}b_i .$$
Differentiating termwise, with $v_i=\mathrm{Var}X_i$ and an absolute constant in $O$,
$$\Lambda_i=\tfrac{\theta^2}2v_i(1+O(\theta q)),\quad\Lambda_i'=\theta v_i(1+O(\theta q)),\quad\Lambda_i''=v_i(1+O(\theta q)).\tag{2}$$
We use $\theta=O(\sqrt{\log N})$, so $\theta q\to0$. All $o(1)$ below are uniform in $i,j$.

*Upper.* With $\theta=x\asymp\sqrt{\log N}$, $P(X_i\ge x)\le e^{-\frac{x^2}2(1-o(1))}$. Take $x=(1+\epsilon)\sqrt{2\log N}$ and sum.

*One variable, lower.* Let $x\asymp\sqrt{\log N}$, $\theta=(1+\epsilon)x$. Under the law with density $e^{\theta X_i-\Lambda_i(\theta)}$, $X_i$ has mean $\Lambda_i'(\theta)=\theta(1+o(1))$ and variance $\Lambda_i''(\theta)=1+o(1)$. By Chebyshev $|X_i-\theta|\le\epsilon x$ has tilted probability at least $\frac12$ for large $N$, and there $X_i\ge x$. So
$$P(X_i\ge x)\ge\tfrac12e^{\Lambda_i(\theta)-\theta(\theta+\epsilon x)}=\exp\big(-x^2[\tfrac12(1+\epsilon)^2+\epsilon(1+\epsilon)+o(1)]\big).$$
Hence $P(X_i\ge x)=e^{-\frac{x^2}2(1+o(1))}$.

*Two variables.* $X_i+X_j$ is a form with operator norm $\le2q$ and variance $\le2+o(1)$, whatever the sign of the covariance. By (2) with $\theta=x$,
$$P(X_i\ge x,X_j\ge x)\le P(X_i+X_j\ge2x)\le e^{-2x^2+x^2(1+o(1))}=e^{-x^2(1-o(1))}.$$

*Second moment.* Let $x=(1-\epsilon)\sqrt{2\log N}$ and $\nu=\#\{i:X_i\ge x\}$. Then $\mathbb E\nu=N^{1-(1-\epsilon)^2+o(1)}\ge1$ and $\mathbb E\nu^2\le\mathbb E\nu+N^{2-2(1-\epsilon)^2+o(1)}\le N^{o(1)}(\mathbb E\nu)^2$. By Cauchy-Schwarz
$$P(\max X_i\ge x)\ge(\mathbb E\nu)^2/\mathbb E\nu^2\ge N^{-\kappa_N},\qquad\kappa_N\to0.\tag{3}$$

*Concentration.* Let $\mathcal K=\{w:|2A_iw+b_i|\le3\ \forall i\}$. It is convex. Since $\mathbb E|2A_iw+b_i|^2=4\|A_i\|_{HS}^2+|b_i|^2\le2+o(1)$ and $w\mapsto|2A_iw+b_i|$ is $2q$-Lipschitz, $P(\mathcal K^c)\le Ne^{-c'/q^2}$, which is below every power of $1/N$. On $\mathcal K$ each $X_i$ has gradient at most $3$ and segments stay in $\mathcal K$. So $F=\max X_i$ is $3$-Lipschitz on $\mathcal K$. Let $F'$ be a $3$-Lipschitz extension to the whole space, with median $\mu$. Then $P(F'\ge\mu+y)\le e^{-y^2/18}$ and $P(F'\le\mu-y)\le e^{-y^2/18}$. By (3) $P(F'\ge x)\ge N^{-\kappa_N}-P(\mathcal K^c)\ge\frac12N^{-\kappa_N}$, so $\mu\ge x-\sqrt{18(\kappa_N\log N+\log2)}=x-o(\sqrt{\log N})$. With $y=(\log N)^{1/4}$, $F'\ge x-o(\sqrt{\log N})$ with probability tending to $1$, and $F=F'$ on $\mathcal K$. Let $\epsilon\to0$. $\square$

*Proved in Lean* ([Maxima](../lean/RegularSecond/Maxima/Main.lean)), under the weaker condition $q\sqrt{\log N}\to0$ and by a simpler route:
- *One variable.* Only the bounds on $\Lambda_i$ are needed, not $\Lambda_i',\Lambda_i''$. With $\theta=(1+s)x$ the parts of $\mathbb Ee^{\theta X_i}$ on $\{X_i<x\}$ and $\{X_i>(1+2s)x\}$ are each at most a quarter of it.
- *Concentration.* No convex set, Lipschitz extension or median. Let $S=\{\max X_i\ge x\}$. Gaussian concentration of the distance to $S$ gives $P(d(w,S)\ge\varrho)P(S)\le e^{-\varrho^2/5}$, so by (3) $w$ is within $o(\sqrt{\log N})$ of $S$ with high probability. Then for the nearest $a\in S$ use $X_i(a)=X_i(w)+(2A_iw+b_i)\cdot(a-w)+(a-w)^\top A_i(a-w)$, which needs the gradient bound only at $w$.

## 4. Local forms

**Definition.** Fix integers $p,K_0$ and a bounded function $w$. Split each bin of $G$ into $p$ equal cells and let $\xi_i$ be the centered count of cell $i$ of this finer grid. A *local form* is $Z=\mathcal Q+\mathcal L$ up to a remainder which is $o_p(\gamma_n)$ uniformly on $|m/m_0-1|\le\frac12$ and $o_p(M^\circ)$ on the menu, where:
- $\mathcal Q(G)=\frac1{n^2h}\sum_{i,j}w(i\bmod p,\,j-i)(\xi_i\xi_j-\mathbb E\xi_i\xi_j)$, symmetric in $(i,j)$, with $w=0$ for $|j-i|>K_0$.
- $\mathcal L(G)=(P_n-P)g_G$ with $\|g_G-hf'\,v(\{\cdot/h\})\|=o(h)$, $\|g_G\|_\infty\le Ch^{1/2}$ and total variation $\le C_R$ on $[-R,R]$ for each $R$. Here $v$ is bounded and piecewise continuous on $[0,1)$.

The kernel of $\mathcal Q$ is $\frac1{nh}q(\{x/h\},\frac{y-x}h)$, with $q(\varphi,t)$ bounded, supported in $|t|\le K_0+2$, piecewise constant on finitely many polygons. Let $\bar q(t)=\int_0^1q(\varphi,t)d\varphi$ and $\bar v=\int_0^1v$.

*Examples.* $D$ is the form with $q_D=1\{\lfloor\varphi+t\rfloor=0\}$, $\bar q_D=\Lambda$, $\Lambda(t)=(1-|t|)_+$, $v=0$. Next, $W$ has $g=f_G-f$ and $v=\frac12-\varphi$: by P1 $\|f-f_G-\bar u(x-c)\|\le Ch\omega(h)$, and $\|\bar u-f'\|\le\omega(h)$. Also $|f_G-f|\le h^{1/2}\|f'\|$ and the total variation is at most $2\int_{-R}^R|f'|$. In the same way $W(G/2)$ (bins of width $h/2$) has $v=\frac12(\frac12-\{2\varphi\})$.

### 4.1 Bounds on the menu, whp

*Quadratic part.* The canonical kernel of $n^2\mathcal Q$ has, on the sum scale, sup norm $O(m)$, squared row norm $O(nm)$, operator norm $O(n)$ (Schur), and Hilbert-Schmidt norm at most $Cn\sqrt m\,\|w\|_\infty\|f\|$. As in Q2, at level $u=C\log n$ and for all grids of the menu
$$|\mathcal Q(G)|\le C\Big[\frac{\sqrt{mu}}n+\frac un+\frac{\sqrt m\,u^{3/2}}{n^{3/2}}+\frac{mu^2}{n^2}\Big]\le C\frac{\sqrt{m\log n}}n .\tag{4}$$
The diagonal terms $X_i=X_k$ form a sum of $n$ independent variables with standard deviation $O(m/n^2)$ each, so $O(mn^{-3/2}\sqrt{\log n})$, which is $o(\gamma_n)$ near $m_0$ and $o(M^\circ)$ on the menu. (When the diagonal weights are constant, as for $D$ and the lag rules up to end bins, it is $O(n^{-3/2}\sqrt{\log n})$.)

*Restricted to bins outside $[-R,R]$* ($R$ an integer, so $\pm R$ are edges of every grid of the menu) the first term becomes $C(\int_{|x|>R}f^2)^{1/2}\sqrt{m\log n}/n$. The $O(K_0)$ pairs across $\pm R$ contribute $O(\log n/n)$, because $|\xi_j|\le C\sqrt{nh\log n}$ whp.

*Linear part.* By Bernstein, whp
$$|\mathcal L(G)|\le C\Big(h\sqrt{\tfrac{\log n}n}+h^{1/2}\tfrac{\log n}n\Big),\tag{5}$$
and restricted to $|x|>R$, for $h\asymp n^{-1/3}$, at most $C\big(\int_{|x|>R}f'^2\big)^{1/2}h\sqrt{\log n/n}+o(\gamma_n)$. Note $h_0\sqrt{\log n/n}\asymp\gamma_n$.

So whp $|Z|\le C\gamma_n$ for $|m/m_0-1|\le\frac12$, and $|Z|=o(\frac1{nh}+h^2)$ on the menu, since $\frac1{nh}+h^2\ge2\sqrt{h/n}$. The part of $Z$ outside $[-R,R]$ is at most $\epsilon_R\gamma_n+o(\gamma_n)$ with $\epsilon_R\to0$.

### 4.2 Gaussian replacement on $[-R,R]$, $h\asymp n^{-1/3}$

By KMT whp $F_n-F=n^{-1/2}\mathcal B(F)+O(\log n/n)$ uniformly, $\mathcal B$ a Brownian bridge. This needs no moments.
- Quadratic part: each $\xi_i$ changes by $O(\log n)$, there are $O_R(m)$ cells and $|\xi_i|\le C\sqrt{nh\log n}$. The change is $O_R\big(\frac{m^2}{n^2}\sqrt{nh}\log^{3/2}n\big)=O_R(n^{-1}\log^{3/2}n)$.
- Linear part: integrate by parts. The change is at most $C_R\log n/n$.
- Bridge to Brownian motion: $\xi_i$ changes by $\sqrt np_iW(1)$. The quadratic form changes by $O(\log n/n)$ whp and the linear part by $n^{-1/2}|W(1)||\int g_Gf|=O_p(n^{-1/2}h)=o_p(\gamma_n)$.

All these are $o_p(\gamma_n)$ uniformly. Let $Z_R$ be the result: a linear plus quadratic form in white noise on $[-R,R]$ with intensity $f$. For finitely many grids it is a form in a finite normal vector. By Schur the operator norm is $O(1/n)=O(m_0^{-1/2})\sqrt V$, also after averaging over grids.

### 4.3 Covariances

**Lemma 2.** Let $Z,Z'$ be local forms with data $(q,v)$, $(q',v')$. Fix $\eta<\frac14$ and $R$, and let $f_R=f1_{[-R,R]}$. Uniformly over $G,G'$ with $|k|,|k'|\le m_0^{3/4+\eta}$:
- *same grid:* $\mathrm{Cov}(Z_R,Z'_R)(G,G)=V\Big[\frac{\|f_R\|^2}{\|f\|^2}\iint qq'+3r_R\int vv'\Big]+o(V)$, where $r_R=\frac{\int_{-R}^Rf'^2f}{A\|f\|^2}$;
- *$|m-m'|\ge T$, $T\to\infty$:* $\mathrm{Cov}(Z_R(G),Z'_R(G'))=V\Big[\frac{\|f_R\|^2}{\|f\|^2}\int\bar q\bar q'+3r_R\bar v\bar v'\Big]+o(V)$;
- *always* $|\mathrm{Cov}|\le CV$.

*Proof.* Linear and quadratic parts are uncorrelated. For the quadratic parts, with $y=x+t/m$ and $q'(\{m'x\},m'(y-x))$,
$$\mathrm{Cov}=\frac{2m'}{n^2}\iint q(\{mx\},t)\,q'\big(\{m'x\},\tfrac{m'}mt\big)f_R(x)f_R(x+\tfrac tm)\,dt\,dx .$$
Replace $f(x+t/m)$ by $f(x)$ (error $O(h^{1/2})$, and $\int f=1$), $\frac{m'}mt$ by $t$ (error $O(|m'/m-1|)$ in $L^1(dt)$, since $q'$ has boundedly many jumps in $t$), and $m'$ by $m_0$. This leaves $\frac{2m_0}{n^2}\int f_R^2\,\Psi(\{mx\},\{m'x\})dx$ with $\Psi(\varphi,\varphi')=\int q(\varphi,t)q'(\varphi',t)dt$, which is bounded and Riemann integrable on the torus. Sandwich $\Psi$ between trigonometric polynomials. The mode $(a,b)\ne0$ has frequency $am+bm'=(a+b)m+b(m'-m)$. In absolute value this is at least $m-|b||m'-m|\to\infty$ if $a+b\ne0$, and at least $|m'-m|$ if $a+b=0$. By Riemann-Lebesgue for $f_R^2\in L^1$ only $\iint\Psi=\int\bar q\bar q'$ remains. For $m=m'$ use $\Psi(\varphi,\varphi)$ and the frequencies $am$.

For the linear parts $\mathrm{Cov}=\frac1n\int g_Gg_{G'}f_R=\frac{h^2}n\int_{-R}^Rf'^2f\,v(\{mx\})v'(\{m'x\})dx+o(\frac{h^2}n)$, and $f'^2f\in L^1$. The same argument applies, and $\frac{h_0^2}n\int f'^2f=\frac{6}{n^2h_0}r\|f\|^2=3rV$. $\square$

**Lemma 3.** Remove averages over $\mathcal W=\{|k|\le m_0^{3/4+\eta}\}$. There is $T_n\to\infty$, $T_n=n^{o(1)}$, with, uniformly on $\mathcal W$,
$$\mathrm{Cov}(\tilde Z_R(G),\tilde Z'_R(G'))=\begin{cases}V\Big[\frac{\|f_R\|^2}{\|f\|^2}\big(\iint qq'-\int\bar q\bar q'\big)+3r_R\big(\int vv'-\bar v\bar v'\big)\Big]+o(V)&G=G',\\o(V)&|m-m'|\ge T_n.\end{cases}\tag{6}$$

*Proof.* By Lemma 2 there is such a $T_n$ for which the second bullet holds with $T=T_n$. Pairs with $|m-m'|<T_n$, $G$ fixed, are a share $O(T_n/|\mathcal W|)$ of the window and have bounded covariance$/V$. So the average of $\mathrm{Cov}(Z_R(G),Z'_R(\cdot))$ is the second limit up to $o(V)$, uniformly in $G$, and so is the double average. Expand the covariance of the differences. $\square$

Let $R\to\infty$ in (6) and write the limits as $s_Z^2$, $\mathrm{Cov}(\tilde Z,\tilde D)$. For $D$ alone $s_D^2=V(1-\frac23)=\frac V3$. So
$$s_Z^2=V\Big[\iint q^2-\int\bar q^2+3r\Big(\int v^2-\bar v^2\Big)\Big],\qquad\rho=\frac{\iint qq_D-\int\bar q\Lambda}{\sqrt{s_Z^2/(3V)}} .\tag{7}$$

## 5. Proof of Theorem 1

*Localization.* Let $G_0$ be the grid of the menu nearest to $m_0$. By 4.1 and (R1), $C-c_n=\alpha_nM^\circ(1+o_p(1))$ on the menu, so $\hat m=m_0(1+o_p(1))$. For $|m/m_0-1|\le\frac12$, (R2) with $\theta=\frac12$ and $|Z|=O_p(\gamma_n)$ give
$$0\ge C(\hat G)-C(G_0)\ge\tfrac12\alpha_n\big(M^\circ(\hat G)-\min M^\circ\big)-O_p(\gamma_n).$$
By (0), $|\hat m-m_0|=O_p\big(m_0^{3/4}(\log m_0)^{1/4}\big)$. So $\hat G\in\mathcal W=\mathcal W_\eta$ with probability tending to $1$, for each $\eta>0$.

*Upper bound on the window.* For fixed $u=(u_1,u_2)$ apply Lemma 1 (upper) to $(u_1\tilde Z_R+u_2\tilde D_R)/s(u)$ with $N=|\mathcal W|\le3m_0^{3/4+\eta}$, where $s(u)^2=u_1^2s_Z^2+2u_1u_2\rho s_Zs_D+u_2^2s_D^2$. By (6) the variances are at most $1+\epsilon'_R+o(1)$, $\epsilon_R'\to0$. Add the outside part from 4.1 and let $R\to\infty$ after $n$:
$$\max_{\mathcal W}(u_1\tilde Z+u_2\tilde D)\le(1+C\eta+o_p(1))\,s(u)\,\ell .\tag{8}$$

*Lower bound.* Let $S_\eta=\{\lfloor m_0\rfloor+T_ni\}$ within $m_0^{3/4-\eta}$ of $m_0$, so $|S_\eta|=m_0^{3/4-\eta-o(1)}$. By (6) and Lemma 1 (lower) for $-\tilde Z_R/s_Z$, in the same way
$$\max_{S_\eta}(-\tilde Z)\ge(1-C\eta-o_p(1))\,s_Z\ell .\tag{9}$$
On $S_\eta$, $\alpha_n(M^\circ-\min M^\circ)\le n^{o(1)}m_0^{1/2-2\eta}/n=o(\gamma_n)$, so $R=o_p(\gamma_n)$ there.

*The minimizer.* The window average of $Z$ is the same for all $G\in\mathcal W$. Compare $\hat G$ with the maximizer in (9) and use (R2) with $\theta=\frac12$:
$$-\tilde Z(\hat G)\ge\tfrac12\alpha_n\big(M^\circ(\hat G)-\min M^\circ\big)+(1-C\eta-o_p(1))s_Z\ell .$$
By (8) with $u=(-1,0)$ the left side is at most $(1+C\eta+o_p(1))s_Z\ell$. So $M^\circ(\hat G)-\min M^\circ\le(C\eta+o_p(1))\gamma_n$ and $-\tilde Z(\hat G)\ge(1-C\eta-o_p(1))s_Z\ell$. By (8) with $u=(-1,\pm t)$, $0<t<\frac{s_Z}{2s_D}$ fixed (so $s(u)>0$ also when $\rho=\pm1$), with $\tau=ts_D/s_Z$ (bounded, since $s_Z\asymp s_D$),
$$\pm t\tilde D(\hat G)\le\Big[\sqrt{1\mp2\rho\tau+\tau^2}-1+C\eta+o_p(1)\Big]s_Z\ell\le\big[\mp\rho t+C(t^2+\eta)+o_p(1)\big]s_D\ell .$$
Divide by $t$. For given $\epsilon>0$ take $t$ small, then $\eta$ small compared with $\epsilon t$, then $n$ large. So $\tilde D(\hat G)=-(\rho+o_p(1))s_D\ell=-(\rho+o_p(1))\gamma_n$.

*Conclusion.* The window average of $D$ has variance $O(V)$ and is $o_p(\gamma_n)$. Since $L=M+D$,
$$L(\hat G)-\inf M=\big[M^\circ(\hat G)-\min M^\circ\big]+D(\hat G)+O(n^{-5/6})=-(\rho+o_p(1))\gamma_n .\qquad\square$$

*The oracle.* The same with $C=L$ (so $Z=D$, $\alpha_n=1$) gives $\inf M-\min_{\rm menu}L\sim\gamma_n$ without P5.

*A sufficient condition for (R2).* If $E_n=o_p(n^{-1/12}(\log n)^{1/4})$ then $E_n(h^2-h_0^2)$ satisfies (R2), and $E_nh_0^2$ goes into $c_n$. Indeed $|h^2-h_0^2|\le C|k|/n$ and
$$\frac{|E_nk|}n\le\theta\frac{k^2}{m_0n}+\frac{E_n^2m_0}{4\theta n},\qquad\frac{E_n^2m_0}n=o_p\big(n^{-5/6}\sqrt{\log n}\big)=o_p(\gamma_n).\tag{10}$$

## 6. Proof of Theorem 2

*Mean.* Let $u_j=(p_{j+l}-p_j)/(lh^2)$. Since $p_{j+l}-p_j=\int_{\text{bin }j}\int_0^{lh}f'(x+\sigma)d\sigma dx$, $u_j=\int\phi_jf'$ with $\phi_j$ a density on an interval of length $(l+1)h$. Over pairs inside $\Omega$, $h\sum_j\phi_j=1$ at distance $\ge lh$ from the ends of $\Omega$ and lies in $[0,1]$ elsewhere. So by (F1), (F2)
$$h\sum_ju_j^2=h\sum_j\int\phi_jf'^2-h\sum_j\int\phi_j(f'-u_j)^2=A+O\big(h\log^2\tfrac1h\big).$$
Also $\mathrm{Var}(N_{j+l}-N_j)=n[p_j+p_{j+l}-(p_{j+l}-p_j)^2]$, and the $l$ bins at each end that lie in only one pair cost $O(lh)$ of the total mass $2$. Hence for fixed $l$
$$\mathbb ES_l=\frac1{nh}+\frac{l^2Ah^2}2+O\Big(\frac1n+h^3\log^2\frac1h\Big),\qquad\mathbb ET_0=\|f\|^2+\frac1{nh}-\frac{Ah^2}{12}+O\Big(\frac1n+h^{5/2}\Big),\tag{11}$$
the second by P1. So with $\hat B$ replaced by $B$
$$\mathbb EC_a=s\|f\|^2+\frac{a_0+\beta}{nh}+\frac{h^2}{12}\Big[B-sA-12A\sum_{l\ge1}l^2a_l\Big]+O\Big(\frac1n+h^{5/2}\Big)=s\|f\|^2+\alpha M^\circ+O\Big(\frac1n+h^{5/2}\Big).$$

*Linear part.* From $sT_0$: $2s(P_n-P)f_G=2s(P_n-P)f+2sW$, and the first term belongs to $c_n$. From $S_l$: $(P_n-P)\Delta_{l,G}$ with
$$\Delta_{l,G}(x)=[f_G(x)-f_G(x-lh)]-[f_G(x+lh)-f_G(x)],$$
a bracket being dropped when its bin is missing. Where both are present, $\Delta_{l,G}$ is an average over $\sigma\in[0,lh]$ and over bins of $f'(\cdot-\sigma)-f'(\cdot+\sigma')$, times $lh$, so its norm is at most $Clh\,\omega(Clh)=O(h^{3/2})$. On the $l$ bins at an end only one bracket is left. By (F1) it is $O(h\log\frac1h)$, so the norm there is $O(h^{3/2}\log\frac1h)$. By Bernstein the term is $O(n^{-1/2}h^{3/2}\log^{3/2}n)=o(\gamma_n)$ whp. **(Here only the differences $S_l$ work.** For the raw $T_l$ the end bins carry a coefficient of order $f(0)$, hence a term of order $n^{-1/2}h^{1/2}\asymp M$. So biased cross-validation here means the sum over pairs of actual bins, not over all integers.)

*Quadratic part.* It is $\mathcal Q$ with $p=1$, $w=a_{j-i}$. At an end the coefficients of $O(K)$ terms $\xi_i^2/(n^2h)=O(\log n/n)$ differ.

So $C_a$ has the form in Theorem 1 with $Z=\mathcal Q_a+2sW$ and $R=(\hat B-B)(h^2-h_0^2)/12+O(\frac1n+h^{5/2})+o_p(\gamma_n)$. Use (10) for (R2). (R1) is clear.

*Share.* $q(\varphi,t)=a_{\lfloor\varphi+t\rfloor}$, so $\bar q(t)=\sum a_l\Lambda(t-l)$. For each $\varphi$, $\int qq'dt=\sum a_la'_l$. With $\int\Lambda^2=\frac23$ and $\int\Lambda\Lambda(\cdot-1)=\frac16$,
$$\iint qq'-\int\bar q\bar q'=\sum_l\Big[\frac13a_la_l'-\frac16a_l(a'_{l+1}+a'_{l-1})\Big]=\frac16\sum_{l\in\mathbb Z}(a_l-a_{l+1})(a_l'-a'_{l+1})=:\mathcal E(a,a').\tag{12}$$
By symmetry $\mathcal E(a,a)=\frac13\sum_{l\ge0}(a_l-a_{l+1})^2$ and $\mathcal E(a,\delta_0)=\frac13(a_0-a_1)$. For $2sW$, $v=2s(\frac12-\varphi)$, $3r\int v^2=rs^2$. Insert in (7). $s_Z=0$ only if all $a_l=0$. $\square$

*The table.* Exactly $\mathrm{LSCV}=\frac2{(n-1)h}-\frac{n+1}{n-1}T_0=\frac2{nh}-T_0-\frac2nT_0+O(\frac1{n^2h})$, with $T_0=\|f\|^2+O(M^\circ)+O_p(n^{-1/2})$, so the last terms are $O_p(1/n)$ up to logs. For the energy rule a suitable estimate from one fixed grid $1/h_1=\lceil n^{1/3}\rceil$ is $\hat A=2(S_1-\frac1{nh_1})/h_1^2=A+O_p(n^{-1/6})$, by (11) and the variances above. Using $\hat A_G$ from the same grid turns the rule into $T_0+\frac13(S_1-\frac1{nh})$.

*Nested double bins.* $\|\hat f_G-\hat f_{G/2}\|^2=T_0(G/2)-T_0(G)$ has mean $\frac1{nh}+\frac{Ah^2}{16}+O(\frac1n+h^{5/2})$, so $\frac43$ times it, minus $\frac1{3nh}$, has mean $M^\circ+\dots$ with $\alpha=1$, and
$$Z=\tfrac43\big[D(G/2)-D(G)+2W(G/2)-2W(G)\big].$$
This is a local form with $p=2$. $D(G/2)$ has $q=2\cdot1\{\text{same half}\}$, $\bar q=2\Lambda(2t)$. The integrals are $\iint q^2=2$, $\int\bar q^2=\frac43$, $\iint qq_D=1$, $\int\bar q\Lambda=\frac56$. So, over $V$ and without the factor $\frac43$: the quadratic part has variance $\frac23+\frac13-2\cdot\frac16=\frac23$, the linear part $r-\frac r4=\frac34r$ (as $f_{G/2}-f_G$ is orthogonal to $f_{G/2}-f$ up to $o(h)$), and the covariance with $D$ is $\frac16-\frac13=-\frac16$. $\square$

*Random weights.* If $\hat a_l\to a_l$ in probability, $\alpha>0$ is fixed, $\beta=\alpha-\hat a_0$ and $\hat B=\hat A(\alpha+\hat s+12\sum l^2\hat a_l)$ with $\hat A$ as above, Theorem 2 still holds: the condition on $\alpha$ is satisfied up to $\hat A-A=O_p(n^{-1/6})$, $\max_G|\mathcal Q_{\hat a}-\mathcal Q_a|\le\sum|\hat a_l-a_l|\,O_p(\gamma_n)$, the same for $W$, and $2\hat s(P_n-P)f+\hat s\|f\|^2$ is free of $G$.

## 7. Proof of Theorem 3

Let $d_l=a_l-a_{l+1}$, $0\le l\le K$. Then $a_l=\sum_{i\ge l}d_i$ and $s=\sum_{l=0}^K(2l+1)d_l$. A positive share needs $d_0>0$. Scale to $d_0=1$. We minimize $\sum_{l\ge1}d_l^2+3rs^2$. Let $x=\sum_{l\ge1}(2l+1)d_l=s-1$. By Cauchy-Schwarz $\sum_{l\ge1}d_l^2\ge x^2/\Sigma_K$, with equality only for $d_l=x(2l+1)/\Sigma_K$.

(a) $s=0$ is $x=-1$, so $\rho^2\le(1+\frac1{\Sigma_K})^{-1}$. Then $a_l=-\frac1{\Sigma_K}\sum_{i=l}^K(2i+1)=-\frac{(K+1)^2-l^2}{\Sigma_K}$, and $\alpha=-12\sum l^2a_l=\frac{12}{\Sigma_K}\sum l^2[(K+1)^2-l^2]$, which is the stated value and positive.

(b) $\min_x\big[\frac{x^2}{\Sigma_K}+3r(1+x)^2\big]=\frac1{\Sigma_K+1/(3r)}$ at $x=-\frac{\Sigma_K}{\Sigma_K+1/(3r)}$. It is attained by plugging in any consistent $\hat r$ and using the remark on random weights. One choice is $\hat r=\int g'^2|g|\big/\big(\int g'^2\int g^2\big)$ with $g$ the spline of P8, since $\|g-f\|_{H^1}\to0$ in probability.

(c) $r$ is unbounded under (S). Take $f=(1-p)f_0+H\psi((x-x_0)/w)$ with $f_0$ smooth, bounded and compactly supported ($f_0=1$ if $\Omega=[0,1]$), $\psi$ a fixed smooth bump inside $(0,1)$, $w=H^{-3}$, and $p=O(H^{-2})$ the mass of the bump. As $H\to\infty$, $A\sim\frac{H^2}w\int\psi'^2$, $\int f'^2f\ge(1-o(1))\frac{H^3}w\int\psi'^2\psi$ and $\|f\|^2=O(1)$. So $r\ge cH$. For $s\ne0$ fixed, (1) then tends to $0$. For $s=0$, (1) does not involve $f$. (For $s\ne0$ the condition on $\alpha$ with $B=0$ does not involve $f$ either, so these are rules, as least squares cross-validation shows.)

(d) Let $a^*$ be the weights in (a), $c=\rho_K^2=\frac{\Sigma_K}{\Sigma_K+1}$ and $x=\delta_0-ca^*$. Then $x_l-x_{l+1}=\frac{2l+1}{\Sigma_K+1}$ for $0\le l\le K$, and for $|l|\le K$
$$e_l:=\frac16(2x_l-x_{l+1}-x_{l-1})=\frac1{3(\Sigma_K+1)}=:e,\quad\text{the same for all }|l|\le K.\tag{13}$$
(For $l\ge1$ it is $\frac16$ of the difference of consecutive terms, for $l=0$ it is $\frac13(x_0-x_1)$.)

Write $\mathcal X=D-c\mathcal Q_{a^*}$ and work on $[-R,R]$ with the covariances of Gaussian counts. The rest is at most $\epsilon_RV$ by Cauchy-Schwarz, and the multinomial covariances differ only by the centering of the kernels (relative $O(h)$) and the diagonal ($O(m^2/n^3)$), both $o(V)$. The window average of the kernel of $\mathcal X$ is $\frac1{nh_0}\bar x(\frac{y-x}{h_0})$, $\bar x=\sum x_l\Lambda(\cdot-l)$, up to a kernel of norm $o(\sqrt V)$: expand the squared norm of the difference, and use Lemma 3 and its version with one phase. So $\mathrm{Cov}(Z(G),\tilde{\mathcal X}(G))$ is, up to $o(V)$,
$$\frac2{n^2h^2}\sum_{i,l}w_G(i,i+l)\int_{\text{bin }i}\!\int_{\text{bin }i+l}\Big[x_l-\bar x\Big(\frac{y-x}h\Big)\Big]ff .$$
Replace $f(x)f(y)$ by $f(ih)^2$, with error $O_R(h^{1/2})V$ in total. By the integrals before (12) the double integral of the bracket is $h^2(x_l-\frac23x_l-\frac16(x_{l+1}+x_{l-1}))=h^2e$. The sum is $\frac{2e}{n^2}\sum_if(ih)^2\sum_lw_G(i,i+l)=0$.

So $\mathrm{Cov}(Z(G),\tilde D(G))=c\,\mathrm{Cov}(Z(G),\tilde{\mathcal Q}_{a^*}(G))+o(V)$ uniformly. Average over the window. Since $\langle\tilde D\rangle=\langle\tilde{\mathcal Q}_{a^*}\rangle=0$, $Z$ may be replaced by $\tilde Z$ on both sides. By Cauchy-Schwarz and $\mathrm{Var}\tilde{\mathcal Q}_{a^*}\sim\frac V3(1+\frac1{\Sigma_K})=\frac V{3c}$,
$$\langle\mathrm{Cov}(\tilde Z,\tilde D)\rangle\le c\,\langle\mathrm{Var}\tilde Z\rangle^{1/2}\Big(\frac V{3c}\Big)^{1/2}+o(V)=\rho_K\langle\mathrm{Var}\tilde Z\rangle^{1/2}\Big(\frac V3\Big)^{1/2}+o(V).\qquad\square$$

*What this says.* Any criterion of the kind in (d) to which the argument of section 5 applies (variance and covariance with $\tilde D$ asymptotically the same for all $G$, off-diagonal covariances $o(V)$) has share at most $\rho_K$. Position dependence does not help. Zero row sums remove the part of order one of the linear coefficient for every $f$. A part $2hf'\sum_ll\,w_G(i,i+l)$ remains unless the first moments vanish too, as they do for symmetric weights that depend on $|i-j|$ only. It is of the order of $W$. Being linear it is uncorrelated with $D$ and only adds to $\mathrm{Var}\tilde Z$, so it can only lower the share. Not covered: cells finer than the bins of $G$, weights that depend on the data through more than consistent constants, and a criterion whose variance changes with $G$ at leading order.

## 8. Proof of Theorem 4

Now $\sum_l|a_l|=O(1)$, $a_0=1+a_1=1-O(\frac1K)$, $\sum_{l\ge1}a_l^2=O(\frac1K)$, $\alpha_n\sim\frac65K^2$, $s=0$. For $K\le n^{1/19}$ the steps of section 6 give, with $K$ explicit:
- mean: $\alpha_nM^\circ+O\big(\frac Kn+K^3h^3\log^2\frac1h\big)$, and $K^3n^{-1}\log^2n=o(\gamma_n)$;
- linear part: norm $O((Kh)^{3/2}\log\frac1h)$, so $O(K^{3/2}n^{-1}\log^{3/2}n)=o(\gamma_n)$;
- end terms of the quadratic part: $O(K\log n/n)$;
- $\mathcal Q_a-D$ has weights $a_l-1\{l=0\}$. Its operator norm is $O(1/n)$ and its variance $O(V/K)$. By (4) with these norms $|\mathcal Q_a-D|\le C\big(K^{-1/2}\sqrt{m\log n}+\log n\big)/n+o(\sqrt m/n)$ whp on the menu, which is $o(\gamma_n)$ for $m\asymp m_0$.

So $C_a=c_n+\alpha_nM^\circ+D+R$ with (R1), (R2). Theorem 1 with $Z=D$ gives share $1$ when $K=n^{o(1)}$. $\square$

*Too many lags.* If $K\asymp m_0^\kappa$, $0<\kappa<\frac3{19}$, then $\alpha_n\asymp m_0^{2\kappa}$ and only $|k|\le m_0^{3/4-\kappa+o(1)}$ competes. The proof of Theorem 1 with this window (and averages still over $\mathcal W$) gives the share $\sqrt{1-\frac{4\kappa}3}$. So here $K=n^{o(1)}$ is needed.

## 9. Proof of Theorem 5

Write $\hat f_G=f_G+\zeta_G$, $e=f-\Pi f$, $g=f_G-f$. For $\phi$ in the spline space, on each cell of length $\delta$, $\|\phi'\|\le\frac C\delta\|\phi\|$ and $\|\phi'\|_\infty\le C\delta^{-3/2}\|\phi\|$. Hence
$$\|\phi-\phi_G\|\le\frac{Ch}\delta\|\phi\|,\qquad\|\phi-\phi_G\|_\infty\le Ch\delta^{-3/2}\|\phi\|,\qquad\|\phi\|_\infty\le C\delta^{-1/2}\|\phi\|.\tag{14}$$
Let $I$ be nodal interpolation. $f'-(If)'$ is $f'$ minus its cell means and $f-If$ vanishes at the knots, so $\|(f-If)'\|\le C\omega(\delta)$, $\|f-If\|\le C\delta\omega(\delta)$. Since $\Pi f-If=\Pi(f-If)$,
$$\|e\|\le C\delta\omega(\delta)=O(\delta^{3/2}),\qquad\|e'\|\le C\omega(\delta)=O(\delta^{1/2}).$$

The criterion is $\|\hat f_G\|^2-\|\Pi\hat f_G\|^2=\|f_G-\Pi f_G\|^2+2\langle f_G-\Pi f_G,\zeta_G\rangle+\|\zeta_G\|^2-\|\Pi\zeta_G\|^2$.

*Deterministic part.* $f_G-\Pi f_G=e+g-\Pi g$ and $e\perp$ splines, so it is
$$\|e\|^2+\|g\|^2-\|\Pi g\|^2+2\langle e,g\rangle .$$
- $g$ has mean $0$ on bins, so $\langle\phi,g\rangle=\langle\phi-\phi_G,g\rangle$ and by (14) $\|\Pi g\|\le C\frac h\delta\|g\|=O(h^2/\delta)$. So $\|\Pi g\|^2=O(h^4/\delta^2)=O(n^{-5/6})$ for $m\asymp m_0$, and $o(h^2)$ on the menu.
- $\langle e,g\rangle=-\langle e-e_G,f-f_G\rangle$. On a bin with center $c$ write $f-f_G=\bar u(x-c)+\rho_1$ and $e-e_G=\bar v(x-c)+\rho_2$ with $\bar u,\bar v$ the mean slopes. By Poincaré $\|\rho_1\|\le Ch\omega(h)$ and $\|\rho_2\|\le Ch\|e'-(e')_G\|$. Now $e'=f'-(\Pi f)'$, and $(\Pi f)'$ is constant on knot cells with jumps $J_i$. Let $\sigma_i$ be its slopes and $\mu_i$ the cell means of $f'$. Then $\delta\sum(\sigma_i-\mu_i)^2\le\|e'\|^2$ and $\delta\sum(\mu_{i+1}-\mu_i)^2\le C\omega(2\delta)^2$, so $\sum J_i^2\le C$. Each bin holds at most one knot, so $\|e'-(e')_G\|^2\le C\omega(h)^2+h\sum J_i^2\le Ch$. Hence $\|\rho_1\|,\|\rho_2\|=O(h^{3/2})$ and
$$\langle e,g\rangle=-\frac{h^2}{12}\langle f',e'\rangle+O(h^{5/2}),\qquad|\langle f',e'\rangle|=O(n^{-1/8}).$$
So $2\langle e,g\rangle$ is constant plus a term as in (10).
- $\|g\|^2=\frac{Ah^2}{12}+O(h^{5/2})$ by P1.

*Linear part.* $\langle\phi,\zeta_G\rangle=(P_n-P)\phi_G$, and $(f_G-\Pi f_G)_G=(e-\Pi g)_G$, as $g_G=0$. Its $L^2$ norm is at most $\|e\|+\|\Pi g\|=O(n^{-3/8}+h^2/\delta)$, and its sup norm at most $h^{-1/2}$ times that. By Bernstein this part is $O(n^{-7/8}\sqrt{\log n})=o(\gamma_n)$ whp for $m\asymp m_0$, and $o(M^\circ)$ on the menu. So $W$ is absent.

*Quadratic part.* $\|\zeta_G\|^2=D+\frac1{nh}-\frac{\|f_G\|^2}n$. For an orthonormal basis $\phi_i$ of the splines
$$\|\Pi\zeta_G\|^2=\sum_i\big((P_n-P)(\phi_i)_G\big)^2,\quad\text{with kernel }k_G(x,y)=\sum_i(\phi_i)_G(x)(\phi_i)_G(y).$$
By (14) and duality $\sum_i\phi_i(x)^2\le C/\delta$, $\sum_i(\phi_i-(\phi_i)_G)(x)^2\le Ch^2/\delta^3$. So $|k_G|\le C/\delta$, $\int k_G(x,y)^2dy\le C/\delta$, and the operator norm is at most $1$. All bounds are free of the length of $\Omega$, since $\iint k_G^2ff\le\|f\|_\infty\sup_x\int k_G^2dy$.
- *Fluctuation.* By Giné-Latała-Zinn whp on the menu it is $O\big(\frac{\delta^{-1/2}\sqrt{\log n}}n\big)=O(n^{-7/8}\sqrt{\log n})$ up to smaller terms, among them the diagonal $O(n^{-3/2}\delta^{-1}\sqrt{\log n})$. So $o(\gamma_n)$.
- *Mean.* It is $\frac1n\big[\int k_G(x,x)f-\|\Pi f_G\|^2\big]$. The second term is $O(1/n)$. With $k$ the kernel of $\Pi$ and $\psi_i=\phi_i-(\phi_i)_G$,
$$|k_G(x,x)-k(x,x)|=\Big|\sum_i(2\phi_i\psi_i-\psi_i^2)\Big|\le C\Big(\delta^{-1/2}\frac h{\delta^{3/2}}+\frac{h^2}{\delta^3}\Big)\le\frac{Ch}{\delta^2}.$$
As $\int f=1$, the mean is $\frac1n\int k(x,x)f+O\big(\frac h{n\delta^2}+\frac1n\big)$: free of $G$ up to $O(n^{-5/6})$ for $m\asymp m_0$, and up to $o(M^\circ)$ on the menu.

So the criterion is $c_n+M^\circ+D+R$ with (R1), (R2). Theorem 1 with $Z=D$ gives $\rho=1$. $\square$

## 10. Proofs of Theorems 6 and 7

*Theorem 6.* With $\hat G$ the rounded grid, its relative distance to $h_0$ is still $o_p(n^{-1/12}(\log n)^{1/4})$ (rounding $1/h$ to an integer adds $O(n^{-1/3})$). By (0), $M^\circ(\hat G)-\min M^\circ=O(\frac{m_0}n)\,o_p(n^{-1/6}\sqrt{\log n})=o_p(\gamma_n)$. With probability tending to $1$, $\hat G$ is one of $n^{o(1)}$ deterministic grids. The bound in 4.1 at level $u=o(\log n)$, $u\to\infty$, gives $\max|D|\le C\sqrt{m_0u}/n=o(\gamma_n)$ over these. $\square$

*Theorem 7.* In the listed cases all bounds in 4.1, 6, 8 and 9 hold whp, with $R$ bounded by a deterministic $o(\alpha_nM^\circ)$ on the menu and, near $m_0$, by $\frac12\alpha_n(M^\circ-\min M^\circ)+C\gamma_n$. So the localization in section 5 holds whp and gives $M^\circ(\hat G)-\min M^\circ\le C\gamma_n$. As $|D|\le C\gamma_n$ near $m_0$ whp, $|\inf M-L(\hat G)|\le C\gamma_n$ off an event of probability $O(n^{-2})$. On that event $0\le L\le2(m+\|f\|^2)\le Cn^{1/3}\log n$, which costs $o(\gamma_n)$. The ratio is bounded off that event and converges in probability. $\square$

For random $\hat B$ the same holds if for each $\epsilon>0$ $P\big(|\hat B-B|>\epsilon n^{-1/12}(\log n)^{1/4}\big)=O(n^{-2})$.

## 11. Simplifications found in the Lean proof

The [Lean proof](../lean/RegularSecond/Noise/Main.lean) on $[0,1]$ is simpler than the text above in several places.

- **One form is enough.** $u_1Z+u_2D$ is again a local form, with weights $u_1a+u_2\delta_0$ and slope part $u_1v$. So the loss, the criteria and every direction in section 5 are instances of one statement about one form, and hindsight is the case $u=(0,-1)$.
- **The excess risk is explicit.** With $t=m/m_0$, $M^\circ-\min M^\circ=\frac{m_0}n\cdot\frac{(t-1)^2(2t+1)}{2t^2}$, so (0) needs no expansion.
- **(F1) is not needed.** Averaging over $\sqrt m$ neighbouring bins gives $\int_If'^2\le C/\sqrt m$ for every bin, which is enough.
- **The noise near $m_0$ may be bounded up to any small power of $m_0$**, since that bound only serves the localization.
- **Expectations need no uniform integrability.** Above: off an event of probability $O(1/n)$ the shortfall is $O(\gamma_n)$ for every $m$, and it is never more than $\inf M$. Below: $L(G_0)-\min L\ge0$ and $\mathbb EL(G_0)=M(G_0)$, so Markov's inequality is enough.

- **Giné-Latała-Zinn is not needed on $[0,1]$.** Write a form as a function of the partial sums of the centered counts on a common refinement of the grids. If two sequences of partial sums differ by at most $d$, the forms differ by at most
$$C\Big[\frac dn+\frac{dm}n\sqrt{\frac mn+|D'_m|}+\frac{d^2m^2}{n^2}\Big],$$
where $D'_m$ is the noise of the loss for the second sequence (`phi_diff`). KMT gives $d=C\log n$, so for all $m$ on the menu at once a form differs from its Gaussian version by at most $(\log n)^5/n$. All bounds in 4.1 then follow from Gaussian moment generating functions and a union bound, up to powers of $\log n$ that do no harm away from $m_0$.
- **No Brownian motion in place of the bridge.** The Gaussian counts are a normal vector with one direction projected out, which changes covariances by an explicit rank-one term.

## 12. Checks

- [det_checks.py](../sim/regular/ranking/det_checks.py), exact: closed forms of $\Sigma_K,\alpha$ and (13) for $K\le8$ in rational arithmetic. Variation over $|k|\le m_0^{3/4}$ of the mean of the biased cross-validation criterion minus $12M^\circ$, over $12\gamma_n$, for $f=1+1.6(x-\frac12)$ at $m_0=10^2,10^3,10^4$: $0.055,0.006,0.001$ with $S_1$, but $183,2553,38708$ with raw $T_0,T_1$. In Theorem 5 the deterministic error is at most $0.004\gamma_n$ and the mean of $\|\Pi\zeta_G\|^2$ varies by $0.007$ to $0.022\,\gamma_n$ at $m_0=1600$ (linear, Beta(2,2), tent). The kink of the tent is a knot there, the favourable case. Off the knots the deterministic error is $0.029\gamma_n$.
- [ranking.py](../sim/regular/ranking/ranking.py): (1) against numerical integration for random weights, random search for $\rho_K$, the double bin integrals.
- [lemma2.py](../sim/regular/ranking/lemma2.py): largest of $-\tilde D/s_D$ over $889$ grids at $m_0=1000$: mean $3.28$ (0.02). Independent normals: $3.21$. $\sqrt{2\log N}=3.69$.
- By the referee: exact covariances on $[0,1]$ for the tent density, $m_0=400$ ([referee_cov.py](../sim/regular/ranking/referee_cov.py), [referee_cov2.py](../sim/regular/ranking/referee_cov2.py)): least squares cross-validation $-0.516$ against $-0.521$, biased cross-validation $0.944$ against $0.949$, double bins $-0.248$ against $-0.250$. Multinomial counts ([referee_mc.py](../sim/regular/ranking/referee_mc.py)), weights of period 12 in 3(d) ([referee_d.py](../sim/regular/ranking/referee_d.py)), the spline rule ([referee_spline2.py](../sim/regular/ranking/referee_spline2.py)).
- [sim_rules.py](../sim/regular/ranking/sim_rules.py), Brownian counts, 400 samples, $m_0=1000$. "Ratio" is $\frac{-\mathbb E\tilde D(\hat G)/s_D}{-\mathbb E\tilde Z(\hat G)/s_Z}$, which section 5 says tends to $\rho$.

| rule | Beta(2,2): gain$/\gamma_n$ (s.e.) | ratio | $\rho$ | $1+1.6(x-\frac12)$: gain$/\gamma_n$ (s.e.) | ratio | $\rho$ |
|---|---|---|---|---|---|---|
| hindsight | 0.796 (0.020) | | 1 | 0.812 (0.021) | | 1 |
| spline on histogram, $\delta=\frac12n^{-1/4}$ | 0.775 (0.021) | | 1 | 0.754 (0.021) | | 1 |
| biased cross-validation | 0.716 (0.021) | 0.954 | 0.949 | 0.740 (0.022) | 0.958 | 0.949 |
| best $K=2$ | 0.718 (0.021) | 0.993 | 0.986 | 0.721 (0.021) | 0.985 | 0.986 |
| best $K=4$ | 0.665 (0.021) | 1.000 | 0.997 | 0.675 (0.022) | 0.995 | 0.997 |
| energy, $\hat A_G$ of the same grid | 0.557 (0.024) | 0.741 | 0.772 | 0.491 (0.025) | 0.663 | 0.688 |
| energy, known $A$ | 0.433 (0.025) | 0.581 | 0.632 | 0.368 (0.026) | 0.518 | 0.537 |
| least squares cross-validation | -0.667 (0.028) | -0.623 | -0.632 | -0.570 (0.026) | -0.514 | -0.537 |

The best $K=4$ rule does worse than $K=1$ here although its $\rho$ is larger: its $\alpha\approx29$ (at $a_0-a_1=1$) narrows the choice, as at the end of section 8. The ranking by $\rho$ is a limit statement.

## 13. Classical AIC and forward KL

**Paper.** Classical AIC has hindsight share $-1/2$ for $f(x)=1/2+x$
on $[0,1]$. The same proof works for any fixed nonconstant $C^2$
density on this interval bounded away from zero. Three independent AI referees
checked this section at `d389ef57` and found no substantive gap.
One checked the covariance and extreme-value argument, one the
unrestricted search and empty cells, and one the uniform expansions,
Gaussian coupling and passage to expectations. The revision includes
the exact overlap calculation and clarifies existence of a hindsight
winner and the endpoint convention. No human has read this proof.

Take $n$ iid observations. For each positive integer $m$ use the
anchored grid of $m$ equal cells, counts $N_j$, masses $p_j$, empirical
masses $u_j=N_j/n$ and histogram $H_m$ of heights $mu_j$. Minimize
classical AIC over **all positive integers**, with any measurable tie-breaking rule.
In units of negative log likelihood per observation this score is
$$
 -\sum_j u_j\log(mu_j)+(m-1)/n,\qquad 0\log 0=0.
$$
Write $\hat m$ for the winner. For evaluation only, if a cell is empty
replace $H_m$ by $(1-1/n)H_m+1/n$. Denote the resulting forward KL
by $L_m$. Define
$$
 J=\int_0^1(f')^2/f,\quad a=(nJ/6)^{1/3},\quad
 M(m)=\frac{m}{2n}+\frac{J}{24m^2},\quad
 g=\frac{\sqrt{a\log a}}{2n},\qquad R^*=\inf_{m\ge1}E L_m .
$$
For the line $J=\log 3$. Then $R^*=M(a)+o(g)$ and
$$
 \frac{R^*-\inf_{m\ge1} L_m}{g}\longrightarrow 1,
 \qquad
 \frac{R^*-L_{\hat m}}{g}\longrightarrow -\frac12
 \qquad\text{in }L^1.
$$
Both limits also hold on the usual integer menu of section 0.
In particular AIC pays $3g/2+o(g)$ in expected regret against
hindsight while attaining it to first order. With **raw** forward
KL the probability limits relative to the same finite benchmark
still hold. Raw expected loss at the unrestricted AIC winner is
infinite for $n\ge2$. If all observations lie in the first quarter,
two bins beat one and every $m\ge2$ has an empty cell. This part is in Lean,
[`aic_kl_top`](../lean/SmallClaims/AicEmpty.lean). Even the
best fixed raw expected loss then has only the one-bin candidate
with finite expectation, so the benchmark convention matters.

### 13.1 Reduction to the integer menu

Put $f_m=mp_j$ on cell $j$, $b_m=\log(f/f_m)$, $B_m=P b_m$,
$W_m=(P_n-P)b_m$. Add the common $P_n\log f+1/n$ to AIC.
For evaluation let $v$ be the cell masses after the empty-cell rule.
The two exact decompositions are
$$
 C_m=B_m+W_m+m/n-D(u\Vert p),\qquad
 L_m=B_m+D(p\Vert v),
$$
where $D$ denotes discrete KL. Taylor expansion gives
$B_m=J/(24m^2)+O(m^{-3})$. Indeed in each cell the linear term
in $f-f_m$ integrates to zero and the quadratic term integrates to
$(f')^2/(24f m^3)+O(m^{-4})$ at its midpoint. Thus $B_m\asymp m^{-2}$
even for small $m$, since no grid represents this continuous
nonconstant density. Also $\|b_m\|_\infty=O(1/m)$.

Here the menu consists of integers between $n^{1/3}/\log n$ and
$n^{1/3}\log n$. Below, high probability means failure $O(n^{-A})$ for arbitrary
fixed $A$, with constants allowed to depend on $A$. Up to $m=n^2$,
Hoeffding and a union bound give
$|W_m|\lesssim \sqrt{\log n/n}/m=o(m^{-2}+m/n)$ uniformly.
For $m>n^2$, $C_m\ge m/n-\log m+\log\inf f$ excludes such counts
and guarantees existence of a minimum. Also $L_m\gtrsim\log n$
there since the empty cells have length at least $1-n/m$ and
density $1/n$ after mixing (use the nonnegative integrand
$f\log(f/H)-f+H$ with the evaluated height $H$).

Hindsight also has a minimizer at each fixed $n\ge2$. As $m\to\infty$
the occupied cells have total length at most $n/m$ and absolute log
heights $O_n(\log m)$. Hence $L_m\to L_1+\log n>L_1$. For $n=1$
all evaluated histograms are uniform.

For $m\le n^2$, first take independent $Y_j\sim\mathrm{Pois}(\lambda_j)$,
$\lambda_j=np_j$. Conditioning their sum to be $n$ costs at most
$O(\sqrt n)$ in probability. Write $d(y,z)=y\log(y/z)-y+z$.
For $Y\sim\mathrm{Pois}(\lambda)$,
$$
 P\{d(Y,\lambda)>t\}\le 2e^{-t},\qquad
 \sup_{\lambda>0}E d(Y,\lambda)<1 .
$$
The first bound is Chernoff on the two tails. For the second,
Poisson size bias and Jensen give
$E d=\lambda E\log((Y+1)/\lambda)\le\lambda\log(1+1/\lambda)<1$.
This tends to zero as an upper bound at zero. At infinity the
expectation tends to $1/2$ by the Poisson CLT, Taylor expansion
and uniform integrability from the tail bound. Bernstein for the
independent deviances, conditioning and a union bound now give,
for some $\epsilon>0$, simultaneously with high probability,
$$
 nD(u\Vert p)\le(1-\epsilon)m+O(\log n).
$$
Here the deviation $O(\sqrt{m\log n}+\log n)$ absorbs half the
uniform gap. Hence $C_m\gtrsim m^{-2}+m/n$ throughout this range.

For loss, $B_m$ already excludes the lower end. For
$n^{1/3}\log n\le m\le n^2$ we show
$nD(p\Vert v)\gtrsim\min(m,n)$ with high probability.
When $m\le n$, all $\lambda_j\ge\inf f$. With probability bounded
below uniformly, $Y_j\le\lambda_j-c\sqrt{\lambda_j}$ for some
fixed small $c>0$ (CLT at infinity and the zero atom on compact
ranges). The possible upward shift from mixing in count units is
at most $1/m$, so on that event $d(\lambda_j,nv_j)$ is bounded
below by a positive constant after conditioning, using
$d(x,z)\ge(x-z)^2/(2x)$ for $z\le x$.
When $m>n$, the zero atom has probability at least $e^{-\sup f}$
and there $nv_j=1/m\le\lambda_j/2$ eventually, giving cost at
least $\lambda_j/8\gtrsim n/m$. In either case independent
indicators give a positive fraction of successes except with
probability $e^{-\Omega(m)}$ before conditioning. This proves the
claim. Thus outside the menu both criteria exceed any fixed multiple
of $n^{-2/3}$ eventually with high probability. At the nearest
integer to $a$ both are $O(n^{-2/3})$ with high probability by
the next subsection. The same exclusion
holds for expected loss by nonnegativity.

### 13.2 Local expansion and Gaussian comparison

On the entire menu, with high probability,
$|N_j-np_j|\lesssim\sqrt{np_j\log n}$ simultaneously by Bernstein.
There are no empty cells. Set
$$
 Q_m=\frac1{2n}\sum_j\left(\frac{(N_j-np_j)^2}{np_j}-1\right).
$$
Both discrete divergences equal $m/(2n)+Q_m+o(g)$ uniformly.
The cubic error is $O((m/n)^{3/2}\log^{3/2}n)=o(g)$.
Consequently
$$
 L_m=M(m)+Q_m+o(g),\qquad C_m=M(m)-Q_m+W_m+o(g).
$$
The bias remainder is also $o(g)$. Since $E Q_m=-1/(2n)$,
$L_m\le\log n+O(1)$ and $Q_m$ is polynomially bounded on the
menu, this proves the claim about $R^*$ by rounding $a$.

Use the simultaneous KMT coupling of section 4.2. With $G$ Gaussian
white noise of control measure $P$, replace $Q_m,W_m$ by
$$
 D_m=\frac1{2n}\sum_j(G(I_j)^2/p_j-1),\qquad
 U_m=n^{-1/2}G(b_m).
$$
The errors are uniformly $o(g)$ with high probability. Indeed the
bridge approximation changes each count by $O(\log n)$, costing
$O((m/n)^{3/2}\log^{3/2}n)$ in the quadratic sum. Removing the
bridge constraint adds $G(1)^2/(2n)$. The total variation of
$b_m$ is bounded uniformly (sum the jumps of $\log f_m$), so the
linear errors are $O(\log n/n+B_m\sqrt{\log n/n})$.
Chi-square and normal tails give uniformly
$$
 |D_m|\lesssim(\sqrt{m\log n}+\log n)/n,\qquad
 |U_m|\lesssim\sqrt{\log n/n}/m
$$
with high probability. Thus both minimizers lie in $[a/2,3a/2]$
with high probability by the shape of $M$, and there both noises
are $O(g)$. Since $M(m)-M(a)\asymp(m-a)^2/(an)$ there, both
winners lie in $\mathcal W=\{|m-a|\le a^{3/4+\eta}\}$ for each
fixed $0<\eta<1/4$, with $M(m)-M(a)=O(g)$.

### 13.3 What survives comparison between grids

Write $V=a/(2n^2)$ and $Z_m=-D_m+U_m$. On $\mathcal W$,
$\operatorname{Var}D_m\sim V$ and
$\operatorname{Var}U_m\sim J/(12nm^2)\sim V$.
All linear and quadratic parts are uncorrelated. Uniformly for
$m,m'\in\mathcal W$ with $|m-m'|\ge\log n$,
$$
 \operatorname{Cov}(D_m,D_{m'})/V\to 2/3,\qquad
 \operatorname{Cov}(U_m,U_{m'})/V\to0 .
$$
Indeed the quadratic covariance is
$\sum_{i,j}P(I_i\cap I'_j)^2/(2n^2p_i p'_j)$.
On nonempty intersections the density factors cancel to relative
error $O(1/a)$ by Lipschitz continuity and positivity. Replace probabilities
by lengths and take $m\le m'$. With $d=\gcd(m,m')$ we have exactly
$$
 mm'\sum_{i,j}|I_i\cap I'_j|^2=m-\frac{m^2-d^2}{3m'} .
$$
Indeed each interior coarse boundary $i/m$ splits a fine cell at
fraction $r_i=\{im'/m\}$, reducing the sum of squares of fine lengths
by $2r_i(1-r_i)/m'^2$ (zero at a shared boundary). No fine cell
contains two interior coarse boundaries. Including $i=0$, the
fractions run through $0,d/m,\ldots,1-d/m$ each $d$ times, giving
$\sum_i r_i(1-r_i)=(m^2-d^2)/(6m)$. For distinct counts in the
window $d\le m'-m=o(a)$, so division of the identity by $a$ gives
$2/3+o(1)$ even for adjacent counts.

For the linear part use, almost everywhere,
$b_m(x)=(\{mx\}-1/2)f'(x)/(mf(x))+O(m^{-2})$.
Here we use separation. For $|m-m'|\ge\log n$ apply the trigonometric
sandwich in Lemma 2 with weight $(f')^2/f$ to the product of the two
sawtooths. Every fixed nonzero frequency pair gives a frequency
$um+vm'$ diverging in absolute value uniformly, since $m'/m\to1$
and $|m-m'|\to\infty$. The phase average is zero for separated
counts and the sawtooth second moment $1/12$ on the diagonal.

Subtract window averages as in Lemma 3. The $O(\log n)$ close
partners per row have negligible weight. The covariance matrix of
$(\tilde Z_m,\tilde D_m)$ divided by $V$ tends uniformly to
$$
 \begin{pmatrix}4/3&-1/3\\-1/3&1/3\end{pmatrix},
$$
and separated cross-covariances are $o(V)$. Thus the correlation
is $-1/2$. Subtraction removes two thirds of the quadratic variance
but leaves the linear variance intact.

For clarity, apply the **proof** in section 5 to these forms.
Every fixed nonzero linear combination after normalization has
quadratic operator norm $O(1/(n\sqrt V))=O(a^{-1/2})$, since each
unscaled quadratic operator is a projection divided by $2n$ before
window centering. All grids together involve a finite Gaussian vector.
Thus Lemma 1 applies on the window for upper bounds and on the
inner window $|m-a|\le a^{3/4-\eta}$ thinned at spacing
$\lceil\log n\rceil$ for lower bounds. There $M(m)-M(a)=o(g)$.
Put $s_D=\sqrt{V/3}$, $s_Z=2s_D$ and $\ell=\sqrt{(3/2)\log a}$,
so $s_D\ell=g$. The window averages are $O_p(\sqrt V)=o_p(g)$.
The two bounds (8) and (9), letting $\eta$ decrease to zero, give
$-Z_{\hat m}/(s_Z\ell)\to1$ and $M(\hat m)-M(a)=o_p(g)$.
For each fixed $t>0$ the upper bounds for
$-Z/s_Z\pm tD/s_D$ then give
$$
 \pm t D_{\hat m}/g\le\sqrt{1\pm t+t^2}-1+o_p(1).
$$
Let $t$ decrease to zero to get $D_{\hat m}/g\to1/2$ in probability.
Using $D$ itself as selection noise gives the hindsight gain $g$
by the same two bounds. The high probability localization bounds
both normalized gains by a constant except on events of arbitrarily
small polynomial probability. The global logarithmic loss bound
therefore gives $L^1$ convergence. With high probability both winners have occupied cells throughout.
Raw loss agrees there and is at least the evaluated loss on every grid. This proves the probability claim as well.

## 14. How much smoothness does AIC need?

**Paper.** Keep the experiment and notation of section 13, including
the empty-cell rule. Assume $f\in H^1[0,1]$ is nonconstant and
$\inf f>0$. Write $\omega$ for the intrinsic translation modulus of
$f'$ in section 0. The two limits of section 13 hold if
$$
 \omega(h)=o\big(\sqrt{h\log(1/h)}\big).
$$
This includes (S) and $H^{3/2}$. Replacing little-oh by big-oh can
fail. For any prescribed $0<\delta<1$ there is a single positive $C^1$ density in every $H^s$,
$1\le s<3/2$. Along one subsequence its hindsight and AIC gains
in units of $g$ tend in $L^1$ to $1-\delta$ and $-1/2-\delta$,
respectively. Along another
they tend to $1$ and $-1/2$. Thus even dividing by the *actual*
expected hindsight gain does not restore a universal share.
That ratio tends to $-(1/2+\delta)/(1-\delta)$ along the first
subsequence, which can be arbitrarily negative.
An independent AI referee checked sections 14.1–14.3 at `bf89ca59`,
including the two subsequences, the Gaussian comparison on sparse
sublevels and the passage to expectations. The referee found no
substantive gap. The explicit resonance calculation below and the
equality criterion at the end of section 14.3 were added in that
review and have no second review. No human has read these proofs.

### 14.1 What survives in all of positive H1

Put $h=1/m$, let $P_m$ be cell averaging in Lebesgue measure and
$T_m=1-P_m$. With $r=\sqrt f$ and $s_m(x)=\{mx\}-1/2$,
$$
 B_m=2\|T_m r\|_2^2+O(h^{5/2})
     =Jh^2/24+O\big(h^2(\omega(h)+\sqrt h)\big),
 \qquad
 b_m=h s_m f'/f+o_{L^2}(h).
$$
Indeed the oscillation of $f$ on a cell is $O(\sqrt h)$ and
$\|T_m f\|_2=O(h)$ by Poincaré. The integrated Taylor remainder
after the quadratic term $\int (T_m f)^2/(2f_m)$ is therefore
$O(h^{5/2})$. In that term replace $T_m f$ by
$2\sqrt{f_m}\,T_m r$ with $L^2$ error $O(h^{3/2})$, by expanding
$r^2$ around $\sqrt{f_m}$ and applying $T_m$.
For $u=f,r$, cellwise Poincaré after subtracting a line gives
$$
 \|T_m u-hs_m P_m u'\|_2\le C h\|T_m u'\|_2.
$$
Averaging squared differences bounds $\|T_m f'\|_2$ by $C\omega(h)$,
and $\|T_m r'\|_2$ by $C(\omega(h)+\sqrt h)$ since $r'=f'/(2r)$.
Use $\|s_m P_m r'\|_2^2=\|P_m r'\|_2^2/12$ and
$4\|r'\|_2^2=J$. The linear formula follows by expanding the log
with $L^2$ remainder $O(h^{3/2})$.

In sections 13.1–13.3 keep the exact deterministic curve
$F_m=B_m+m/(2n)$ in place of $M(m)$. Here are the changes.

* Bernstein gives $|W_m|\lesssim h\sqrt{\log n/n}+\sqrt h\log n/n$
  simultaneously up to $n^2$ with high probability. This is
  $o(h^2+m/n)$ uniformly. The Poisson and empty-cell bounds stand.
* The total variation of $b_m$ stays bounded since cell averaging
  does not increase variation and $f$ is bounded below. The coupling
  and discrete Taylor errors still give $o(g)$ on the whole menu.
  Thus there $L_m=F_m+D_m+o(g)$ and $C_m=F_m+Z_m+o(g)$ with high
  probability, and $R^*=\min_m F_m+o(g)$ by the same expectation
  argument. Since $F_m/M(m)\to1$ uniformly on the menu, both
  winners and every deterministic minimizer satisfy $m/a\to1$
  on these events. Both expected losses (AIC and hindsight) are
  asymptotic to $M(a)$ by the global logarithmic bound.
* In any deterministic window $m/a=1+o(1)$ the quadratic overlap
  calculation now has relative error $O(a^{-1/2})$. The linear
  expansion above suffices by Cauchy–Schwarz and the same phase
  averaging with integrable weight $(f')^2/f$. Thus the covariance
  and Gaussian maxima arguments still apply on such windows with
  polynomially many counts.

Under the displayed little-oh condition, $F_m=M(m)+o(g)$ uniformly
for $a/2\le m\le3a/2$. This is all the accuracy section 13 needs
after first-order localization, proving the sufficient condition.

### 14.2 A single exceptional grid

Adapt the [squared-error construction](regular-second-order.md)
to the square root of the density. Let $N_{j+1}=N_j^4$ for a large
integer $N_1$, and put
$$
 \alpha_j=K\sqrt{\log N_j/N_j},\quad
 w_j(x)=\frac{\alpha_j}{2\pi N_j}\sin(2\pi N_j x),\quad
 u=1+x+\sum_j w_j,\quad f=u^2/H,\quad H=\int u^2.
$$
Choose $N_1$ large enough that $\sum\alpha_j<10^{-3}$ for
$0\le K\le4$. Then $u>0$ is $C^1$,
$A=\int (u')^2=1+\sum\alpha_j^2/2$ and $J=4A/H$.
Choose $K$ such that $3K/(\pi^2 A)=\delta$. This is possible
by continuity since the ratio is zero at $K=0$ and exceeds one
at $K=4$. The derivative modulus even in sup norm is
$O(h+\sum_i\alpha_i\min(1,N_i h))=O(\sqrt{h\log(1/h)})$
for $u$ and hence for $f$. Split at $N_i=1/h$ and bound each
part by a constant times the term nearest the split, using the
growth of the frequencies. Integrating the squared modulus against
$h^{-1-2(s-1)}$ gives the claimed fractional Sobolev memberships
for $1<s<3/2$. To see the borderline directly, take $h=1/(2N_j)$.
The change in $u'$ is $-2\alpha_j\cos(2\pi N_j x)+o(\alpha_j)$
uniformly on $[0,1-h]$. Indeed the earlier terms cost at most
$2\pi h\sum_{i<j}N_i\alpha_i=o(\alpha_j)$ and the later ones at
most $2\sum_{i>j}\alpha_i=o(\alpha_j)$. Since $u$ is bounded below
and changes by $O(h)$, the $L^2$ change in $f'=2uu'/H$ is of order
$\alpha_j$ along this sequence.

Take $N=N_j$ and $n$ nearest to $6N^3/J$. Then $a=N+O(N^{-2})$
and $g\sim A\sqrt{\log N}/(3H N^{5/2})$. Uniformly for
$3N/4\le m\le5N/4$, write $v=1+x+\sum_{i<j}w_i$. We have
$$
 F_m=M(m)+\frac4H\langle T_m v,w_j\rangle+o(g).
$$
Indeed $\|v''\|_\infty=O(N^{1/4})$, so the line approximation
in section 14.1 costs $O(N^{1/4}m^{-3})$ in squared error.
Replacing $\int(v')^2$ by $A$ costs $O(m^{-2}\alpha_j^2)$.
The squared wave costs $O(\alpha_j^2/N^2)$ and the later waves
have total sup norm $O(N^{-4})$. All these errors are $o(g)$,
as is the $O(m^{-5/2})$ Taylor error.

For the slope, $\langle T_m x,w_j\rangle$ vanishes unless $m$
divides $N$ by geometric summation over cells. At $m=N$ it equals
$-\alpha_j/(4\pi^2 N^2)$. There $P_N w_j=0$, so the earlier waves
contribute zero by orthogonality. Thus
$$
 F_N=M(a)-\delta g+o(g),\qquad \delta=3K/(\pi^2 A).
$$
Away from $N$, put $k=N_i$ for $i<j$ and
$s(t)=\sin(\pi t)/(\pi t)$. On cell $l=0,\ldots,m-1$ the mean of
$\sin(2\pi kx)$ is $s(k/m)\sin(2\pi k(l+1/2)/m)$. By orthogonality
$\langle T_m w_i,w_j\rangle=-\langle P_m w_i,P_m w_j\rangle$.
The average of the two midpoint sines multiplied together is
$(D(k-N)-D(k+N))/2$, where $D(b)=(-1)^{b/m}$ if $m$ divides $b$
and zero otherwise. Since $k\le N^{1/4}$, in our range only
$m=N\pm k$ qualify eventually. At $N+k$ this average is $1/2$ and
at $N-k$ it is $-1/2$. Substituting $s(N/m)=\pm(k/N)s(k/m)$
with the same signs gives in both cases
$$
 \langle T_m w_i,w_j\rangle
 =-\frac{\alpha_i\alpha_j}{8\pi^2N^2}s(k/m)^2 .
$$
Thus each of the $O(j)=N^{o(1)}$ exceptional grids away from $N$
has a dip at most $\alpha_i/2$ times the main dip before the
uniform $o(g)$ remainder. The exceptional counts are distinct and
$\sum_i\alpha_i<10^{-3}$. Since $M(m)\ge M(a)$ and the minimizers
of $F_m$ lie in this range by section 14.1, $R^*=F_N+o(g)$.

On the ordinary grids section 13.3 applies unchanged. Deleting
$N^{o(1)}$ counts leaves the inner thinned set of the same logarithmic
size, and centering can still use the whole window. Thus the ordinary
minimum loss is $M(a)-g+o_p(g)$, the ordinary minimum score is
$M(a)-2g+o_p(g)$ and the loss at its winner is $M(a)+g/2+o_p(g)$.
On all exceptional grids including $N$, the maximum absolute noise
is $o_p(g)$ by the Gaussian tail bounds and a union bound.
Since $\delta<1$, both winners are ordinary with probability tending
to one. All normalized gains are bounded on the high probability
localization event by the same comparison with the nearest grid
as in section 13, since the deterministic deviations are $O(g)$.
This gives the stated $L^1$ limits.

Finally take $n$ nearest to $6(N_j^2)^3/J$. At $m\asymp N_j^2$
the partial sum through $j$ has second derivative $O(N_j)$, so the
squared error approximation costs $O(m^{-5/2})=o(g)$. The remaining
waves have sup norm $O(N_j^{-4})$ and derivative energy
$O(\log N_j/N_j^4)$, again giving $o(g)$ errors. This recovers
both smooth limits on the same density.

### 14.3 A count formula for all positive H1 densities

**Paper.** Under the assumptions at the start of section 14 without
the modulus bound, define
$$
 t_m=(F_m-\min_k F_k)/g,\qquad
 b(t)=\sqrt{\frac43\,\frac{\log\#\{m:t_m\le t\}}{\log a}},
 \qquad \Phi(q)=\sup_{t\ge0}\{q b(t)-t\}.
$$
These quantities depend on $n$. With $C_m$ shifted as in section 13.1,
the following differences tend to zero in $L^1$:
$$
 \frac{R^*-\inf_m L_m}{g}-\Phi(1),\qquad
 \frac{R^*-\min_m C_m}{g}-\Phi(2),\qquad
 \frac{R^*-L_{\hat m}}g+\frac{\Phi(2)+5t_{\hat m}}4 .
$$
In particular $\Phi(2)\ge 2\Phi(1)$ since $t\ge0$, so
$$
 E L_{\hat m}-R^*
 \ \ge\ \tfrac12(R^*-E\inf_m L_m)+\tfrac54 g E t_{\hat m}+o(g).
$$
Thus whenever the expected hindsight gain stays at least a positive
multiple of $g$, the limsup of the ratio of expected AIC gain to
expected hindsight gain is at most $-1/2$. The smooth case attains
this bound. When hindsight gain is $o(g)$ the error term need not
be small relative to that gain. This extends the
[regular squared-error counting argument](regular-formula.md).
The [review of section 14](#14-how-much-smoothness-does-aic-need)
covers this formula. No human has read this proof.

**Proof.** For bounded $t$ the sublevel sets lie in a deterministic
$o(a)$ neighborhood of $a$ by first-order localization. For $q=1,2$
the supremum can be restricted to a fixed bounded interval since
$m\le 2n(\min F+tg)\le C a(1+t)$ on the sublevel set, and $b(0)\ge0$.

Write $X=-Z/2$, $Y=D$, so each has centered variance asymptotic
to $V/3$ and the centered correlation is $1/2$. Center over an
interval of radius $o(a)$ containing all bounded sublevels in use
and at least $a^{1/2}$ counts. Its averages are $O_p(\sqrt V)=o_p(g)$
by the uniform variance bound. The centering interval is shared by
all sublevel sets, even a set containing only one count.
For any fixed $(u,v)\ne(0,0)$ and any bounded deterministic
sequence $t\ge0$,
$$
 \max_{t_m\le t}(uX_m+vY_m)/g
 =\sqrt{u^2+uv+v^2}\ b(t)+o_p(1).
$$
Indeed take subsequences on which the log cardinality divided by
$\log a$ converges. For a positive limit, thinning greedily at
spacing $\lceil\log n\rceil$ loses at most a logarithmic factor,
so Lemma 1 gives both bounds by section 14.1. For limit zero the
union bound at every fixed positive multiple of $g$ suffices by
(2), applied to both signs.

On the high probability events of section 14.1 both winners have
$t_m=O(1)$ by comparison with a minimizer of $F$ and the $O(g)$
noise bounds on $[a/2,3a/2]$. Round their levels up on a fixed
mesh of step $\epsilon$ covering this bounded range. For hindsight
use $-Y$, for AIC use $2X$. The last display at the mesh points
bounds each normalized gain in its own criterion above by
$\Phi(q)+\epsilon+o_p(1)$. For the lower bound use a deterministic
level within $\epsilon$ of the supremum in value. Letting
$\epsilon\downarrow0$ gives the first two formulas in probability.

For AIC the rounded level $t$ therefore satisfies
$X_{\hat m}/g\ge b(t)-\epsilon/2-o_p(1)$, since
$2b(t)-t\le\Phi(2)$. Apply the upper bounds for $X\pm sY$ on
the same mesh for fixed small $s>0$. Subtraction and division by
$s$ give
$$
 |Y_{\hat m}/g-b(t)/2|\le O(s+\epsilon/s)+o_p(1)
$$
by boundedness of $b$ there. Also $X_{\hat m}/g\le b(t)+o_p(1)$.
Let $\epsilon$ and then $s$ decrease to zero. Hence
$Y_{\hat m}/g=X_{\hat m}/(2g)+o_p(1)
=(\Phi(2)+t_{\hat m})/4+o_p(1)$, proving the last formula.
All three differences are bounded by constants on the high
probability events. Outside them $L_m\le\log n+O(1)$ and
$\hat m\le n^2$ eventually by the deterministic score bound and
comparison with one bin. Thus $F_{\hat m}$ and $|C_{\hat m}|$
are at most polynomial, which gives $L^1$ convergence.

**When is the share exactly $-1/2$?** **Paper.** Suppose
$\Gamma=R^*-E\inf_m L_m$ satisfies $\liminf\Gamma/g>0$.
The expected AIC gain divided by $\Gamma$ tends to $-1/2$ if and
only if $E t_{\hat m}\to0$. Equivalently the selected grid's
expected excess in the deterministic curve $F$ must be $o(g)$.
This corollary has not been independently refereed. No human has
read this proof.

Indeed, at the rounded winning level $t$ used above,
$$
 \Phi(1)\ge b(t)-t\ge X_{\hat m}/g-t_{\hat m}-\epsilon-o_p(1)
 =(\Phi(2)-t_{\hat m})/2-\epsilon-o_p(1).
$$
Both $\Phi$ values are bounded, and $t_{\hat m}\ge0$, so the
positive part of $\Phi(2)-2\Phi(1)-t_{\hat m}$ is bounded and tends
to zero in probability as we let $\epsilon$ decrease to zero.
Hence $0\le\Phi(2)-2\Phi(1)\le E t_{\hat m}+o(1)$. The count
formulas give
$$
 \frac{E L_{\hat m}-R^*-\Gamma/2}{g}
 =\frac{\Phi(2)-2\Phi(1)+5E t_{\hat m}}4+o(1).
$$
Use $\Gamma/g=\Phi(1)+o(1)$, bounded above and bounded away from zero.

## 15. The second-order cost of correcting expected optimism

The [squared-error row](#154-unconditional-squared-error-comparison-in-lean)
and the [likelihood row](#1515-the-expected-likelihood-cost-over-all-counts-in-lean)
are both proved in Lean, for the usual and the perfect corrections.

**Paper.** **Proposition.** Take iid observations on $[0,1]$ with a
nonconstant $H^1$ density bounded away from zero and satisfying (S)
of section 0, meaning the intrinsic $L^2$ translation modulus of
$f'$ is $O(\sqrt h)$. Search all empirical histograms $H_m$ on
$m$ equal bins anchored at zero, over
positive integer counts with measurable tie breaking, as $n\to\infty$. For each loss
separately put
$$
 R^*=\inf_m E L_m,\qquad \Gamma=R^*-E\inf_m L_m .
$$
In each row minimize the training contrast $T_m$ plus either the
usual correction or its **perfect** counterpart, the exact expected
test minus training contrast at that fixed count. All scores are per
observation. Write $f_m=E H_m$.

| Loss | Training contrast | Usual correction | Perfect correction |
|---|---|---|---|
| Forward KL | $-P_n\log H_m$ | $(m-1)/n$ | $E[P_n\log H_m-P\log G_m]$ |
| Integrated squared error | $-\lVert H_m\rVert_2^2$ | $2(m-\lVert H_m\rVert_2^2)/(n-1)$ | $2(m-\lVert f_m\rVert_2^2)/n$ |

Here $G_m$ is the histogram evaluated in section 13, with uniform
mass $1/n$ mixed in only if a cell is empty. This defines both
forward loss and the test contrast. The likelihood conclusion also
holds using $G_m$ in **both** terms of the perfect rule, including
its training contrast. The usual rules are classical AIC and exact
leave-one-out least-squares cross-validation (LSCV).

For either choice of correction, the selected count $\hat m$ satisfies
$$
 E L_{\hat m}=R^*+c_f\Gamma+o(\Gamma),\qquad
 c_f=
 \begin{cases}
  1/2 &\text{for forward KL},\\
  (1+3r)^{-1/2} &\text{for squared error},
 \end{cases}
 \qquad
 r=\frac{\int f(f')^2}{\|f'\|_2^2\|f\|_2^2}.
$$
In particular the expected loss exceeds the best fixed risk eventually,
while its ratio to expected hindsight loss tends to one. For the
line $f(x)=1/2+x$ the two costs in units of $\Gamma$ are $1/2$
and $\sqrt{13}/7$. The conclusion compares risks and does not
assert agreement of the selected counts.
An independent AI referee checked both rows at `bf89ca59`,
including the change of training convention, the large-count
exclusions and the expected loss on rare fine grids. The review
used sections 4–5, 10 and 13 for the menu argument and found no
substantive gap. No human has read this proof.

### 15.1 Why perfect likelihood correction gives the same cost

Write $p_j=P(I_j)$, $u_j=N_j/n$, $R_m=E L_m$, and denote the
perfect penalty by $p_m^*$. The raw training score plus this penalty,
shifted by the common $P_n\log f$, equals exactly
$$
 S_m=R_m+(T_m-E T_m)+(P_n-P)\log f .
$$
This identity also holds for the matched training and test convention
with its own $T_m$. On occupied cells $G_m/H_m$ lies between
$1-1/n$ and $1-1/n+1/m$. Mixing occurs only for $m\ge2$, and
$0\le P_n\log(G_m/H_m)-\log(1-1/n)$ is at most
$\sum_{u_j>0}u_j/(mn(1-1/n)u_j)\le1/(n-1)$.
Thus switching conventions changes $S_m$ uniformly by $O(1/n)$.

**Lean.** [<code>AIC.LogScore.mixing</code>](../lean/RegularSecond/AIC/Mixing.lean)
bounds the absolute training change by $1/(n-1)$ for any empirical
probability vector and $n>1$.
[<code>AIC.LogScore.perfect_mixing</code>](../lean/RegularSecond/AIC/Mixing.lean)
gives the almost sure $2/(n-1)$ bound for the corrected scores for
integrable training and test contrasts on a probability space.
Build with <code>lake build RegularSecond.AIC.Mixing</code>.
No human has read this proof.

**Lean.** The cellwise Taylor estimates in sections 13.2 and 15.1
are [<code>OracleCount.RegularSecond.AIC.LogScore.cell_bounds</code>](../lean/RegularSecond/AIC/LogExpansion.lean).
For $p,m>0$ and $|e|=|u-p|\le p/2$, the forward and reverse cell
deviances differ from $e^2/(2p)$ by at most $2|e|^3/p^2$ and
$4|e|^3/p^2$, respectively. The cubic approximation to
$e\log(mu)$ below has error at most $2|e|^4/p^3$. The probability
and expectation arguments that follow are on paper. No human has
read this proof. Build with <code>lake build RegularSecond.AIC.LogExpansion</code>.

**Paper.** **Local calibration.** Uniformly for $m\le n^{2/3}$,
$$
 p_m^*=(m-1)/n+O(m^2/n^2).
$$
Indeed, except with probability $O(m\exp(-c n/m))$ all
$|e_j|=|u_j-p_j|\le p_j/2$ by Bernstein. There the gap whose
expectation defines the penalty is
$$
 \sum_j e_j\log(mp_j)+\sum_j
 \left(\frac{e_j^2}{p_j}-\frac{e_j^3}{2p_j^2}
        +O\left(\frac{e_j^4}{p_j^3}\right)\right).
$$
The gap is $O(\log n)$ everywhere in this range and the polynomial
terms are polynomially bounded, so truncated moments can be replaced
by full moments at negligible cost. The first sum has mean zero,
the quadratic sum has mean $\sum_j(1-p_j)/n$, and the binomial
bounds $|E e_j^3|\le p_j/n^2$ and
$E e_j^4\lesssim p_j^2/n^2$ give the stated error since
$\sum 1/p_j\lesssim m^2$. The matching version agrees on the same
event.

Thus $S_m-C_m=O(1/n+m^2/n^2)$ with the shift of section 13.1.
This is $o(m^{-2}+m/n)$ up to $n^{2/3}$ and $o(g)$ on the menu.
The lower bound in section 13.1 therefore excludes off-menu counts
in this range. At the nearest integer to $a$ the score is
$O(n^{-2/3})$ with high probability.

**Larger counts.** For $n^{2/3}<m\le n^2$ section 13.1 gives
$R_m\gtrsim\min(m/n,1)$ by nonnegativity and its simultaneous
loss bound. Changing one observation changes
$$
 T_m=-\log(m/n)-n^{-1}\sum_j N_j\log N_j
$$
by $O(\log n/n)$ since only two counts change. Bounded differences,
a union bound and Hoeffding for $\log f$ give
$S_m=R_m+O(n^{-1/2}\log^{3/2}n)$ with high probability uniformly
there. This error is $o(n^{-1/3})$.

For $m>n^2$ we have $T_m-E T_m\ge-\log n$ deterministically.
Empty cells have probability mass at least $1-\|f\|_\infty n/m$,
and on occupied cells $G_m\le m$. Consequently
$$
 L_m\ge P\log f+\log n-\|f\|_\infty(n/m)\log(mn)
       \ge P\log f+\log n-o(1)
$$
uniformly. Hence $S_m\ge P\log f-o(1)>0$ with high probability
by strict Jensen. Both exclusions persist for matched training.
For existence at fixed $n\ge2$, eventually all observations are
in distinct cells almost surely. Then $T_m-E T_m\to0$ by dominated
convergence on the count term. The same holds after mixing since
the training change converges to the constant $-\log(1-1/n)$.
Thus $S_m\to S_1+\log n$ by section 13.1.

The perfect winner is therefore on the menu with high probability.
The comparisons in sections 13.2–13.3 allow a uniform $o(g)$
score perturbation, including at ties. Their expectation argument
uses the same global loss bound. This proves the KL assertion
since $\Gamma\sim g$. The argument also applies with the weaker
little-oh condition of section 14. The localization and local
calibration alone need only positive $H^1$ as in section 14.1.

### 15.2 Least squares and rare very fine grids

**Lean.** [<code>OracleCount.RegularSecond.AIC.calibration</code>](../lean/RegularSecond/AIC/Calibration.lean)
proves both exact expectation identities in the squared-error row
for every <code>UnitH1</code> density, $n>1$ and $m>0$. It uses the
integrated loss minus $\int f^2$ as test contrast.
[<code>AIC.leave_one_out</code>](../lean/RegularSecond/AIC/Calibration.lean)
identifies the resulting empirical score with the count formula
for leave-one-out CV for every sample in $(0,1]$.
Build with <code>lake build RegularSecond.AIC.Calibration</code>.
No human has read this proof.

**Paper.** Put $A_m=\lVert H_m\rVert_2^2$, $B_m=\lVert f_m\rVert_2^2$ in this subsection.
The test contrast is $A_m-2PH_m$. Since $P_nH_m=A_m$,
$E PH_m=B_m$ and $E A_m=B_m+(m-B_m)/n$, the table gives the exact
expected gap and an unbiased estimator of it. Leaving out observation
$i$ gives height $m(N_j-1)/(n-1)$ at $X_i\in I_j$.
Averaging and subtracting twice this average from $A_m$ gives
precisely the usual corrected score.

Compare both scores with $C_m^0=-A_m+2m/n$. The perfect score
differs by $-2B_m/n$ and LSCV by $2(m/n-A_m)/(n-1)$.
Write $E_m=\|f-f_m\|_2^2$ and $D_m=L_m-E L_m$. Exactly,
$$
 A_m=B_m+2(P_n-P)f_m+(m-B_m)/n+D_m .
$$
For $1\le m\le n^4$, simultaneously with high probability,
$$
 |D_m|\lesssim
 \frac{\sqrt{m\log n}}n+\frac{\log n}n+
 \frac{\sqrt m\log^{3/2}n}{n^{3/2}}+\frac{m\log^2n}{n^2}.
$$
Indeed the first inequality of (4) holds before imposing the menu
range. Apply it to the off-diagonal canonical kernel
$m1_{\{\text{same cell}\}}-f_m(x)-f_m(y)+B_m$, with the same
norms since $p_j\lesssim1/m$. The centered diagonal costs
$O(n^{-3/2}\sqrt{\log n})$ since its $m$ term cancels. Increase
the tail constant for $n^4$ counts. Likewise (5) holds for
$W_m=(P_n-P)(f_m-f)$ over this range. Both bounds are uniformly
$o(m^{-2}+m/n)$.

Thus after adding the common $\|f\|_2^2+2(P_n-P)f$ to the scores,
$C_m^0$ becomes $E_m+m/n+B_m/n-D_m-2W_m$. Also
$A_m=O(1+m/n)$ there. Both corrections to $C_m^0$ are negligible
relative to $m^{-2}+m/n$, and are $O(1/n)=o(\gamma_n)$ on the
menu. As $E_m\asymp m^{-2}$ by the cell approximation and
nonconstancy, this excludes off-menu counts through $n^4$ by
comparison with $m$ nearest $m_0$. It also excludes them for
hindsight since $L_m=E_m+(m-B_m)/n+D_m$.

For $m>n^4$ hindsight is excluded deterministically for large $n$
by $A_m\ge m/n$ and $PH_m\le\|f\|_\infty$. Let $U$ count unordered
same-cell pairs. Substituting $A_m=m/n+2mU/n^2$ into the scores
shows that beating or tying one bin (score $-1$) requires
$$
 U\ge n/2 + n(n-2B_m)/(2m)\quad\text{for perfect correction},
 \qquad
 U\ge\frac{n(n-1)}{2(n+1)}(1+n/m)\quad\text{for LSCV}.
$$
Both lower bounds exceed $n/4$ eventually since $B_m\le\|f\|_2^2$.
For every fixed integer $k>2$ this forces a forest of $k$ such
edges eventually. Indeed components of sizes $s_i$ with
$\sum_i(s_i-1)<k$ have at most $\binom{k}{2}$ pairs.
There are at most $n^{2k}$ ordered edge lists, and exposing each
forest from its roots gives probability at most
$(\|f\|_\infty/m)^k$. Since $L_m\le m+\|f\|_2^2$, the contribution
to expected selected loss beyond $n^4$ is at most
$$
 C_k n^{2k}\sum_{m>n^4}m^{1-k}=O_k(n^{8-2k}).
$$
Choose $k$ arbitrarily large. Winners exist almost surely for
$n>2$ since eventually every occupied cell is a singleton and
both scores tend to infinity.

On the menu the two perturbations of $C_m^0$ preserve (8)–(9)
and the localization argument of section 5. Thus Theorem 2 with
$a_0=-1$, $\beta=2$ gives the stated negative share. The expectation
argument of Theorem 7 applies since the perturbations are uniformly
$o(\gamma_n)$ with high probability, failures up to $n^4$ cost at
most polynomial loss, and the preceding sum controls the rest.
The same bounds for hindsight give $\Gamma\sim\gamma_n$.
Finally both losses have $R^*\asymp n^{-2/3}$ and
$\Gamma\asymp n^{-5/6}\sqrt{\log n}=o(R^*)$, proving the ratio claim.


### 15.3 Lean status of the second-order comparison

**Lean.** [<code>AIC.cv_menu</code> and <code>AIC.perfect_menu</code>](../lean/RegularSecond/AIC/Ranking.lean)
prove the negative least-squares share in probability for all
minimizers on the menu of section 0. The sample law is iid and
<code>UnitDensity</code> suffices, including densities with zeros.
[<code>shifted_ranking</code>](../lean/RegularSecond/Select/Ranking.lean)
allows a deterministic score change bounded by $P/n$ on that menu
for any fixed $P$. For LSCV multiply by $(n-1)/(n+1)$, which
preserves the ordering and gives $-A_m+2m/(n+1)$. Its difference
from $C_m^0$ has magnitude $2m/[n(n+1)]\le 2/n$ eventually on the
menu. For perfect correction use $B_m\le\int f^2$.
Build with <code>lake build RegularSecond.AIC.Ranking</code>.
No human has read this proof.

**Lean.** [<code>AIC.unrestricted_lower</code>](../lean/RegularSecond/AIC/Fine.lean)
proves the lower bound for the unrestricted search in squared error.
For every $0<c<(1+3r)^{-1/2}$ and all sufficiently large $n$, every
almost sure minimizer over all positive integers of either score
with measurable loss satisfies $E L_{\hat m}\ge R^*+c\Gamma$.
By [<code>AIC.unrestricted_cost</code>](../lean/RegularSecond/AIC/Cost.lean),
menu winners pay the cost in probability, and winners outside
the menu pay at least as much by the curvature bound on loss.
Integrate the nonnegative difference from hindsight, using the
known mean value of hindsight. This argument avoids imposing
any probability estimate on the event of selecting outside the menu.
The matching upper bound follows from the tilted estimates below.
Build with <code>lake build RegularSecond.AIC.Fine</code>.
No human has read this proof.

**Lean.** A common sufficient condition for the two
expected costs is [<code>AIC.TiltBound</code>](../lean/RegularSecond/AIC/Secants.lean).
Write $S$ for the corrected score and take $\sigma=2$ for KL or
$\sigma=\sqrt{1+3r}$ for squared error. For each fixed sufficiently
small signed $t$, suppose there is an integrable upper bound $D$
such that almost surely some positive integer $k$ satisfies
$$
 S_k-S_m+t(L_m-R^*)\le D\quad\text{for every }m\ge1,\qquad
 E D\le (\sqrt{\sigma^2+2t+t^2}-\sigma+o(1))\Gamma .
$$
The benchmark $k$ can depend on the sample. This is a bound on the
improvement obtained by minimizing a perturbed score, with no
assumption on the loss of any particular winner. Given eventual
positivity of $\Gamma$ and measurability of the selected loss,
[<code>AIC.secant_cost</code>](../lean/RegularSecond/AIC/Secants.lean)
proves eventual integrability and the expected cost $1/\sigma$ in
units of $\Gamma$. Indeed the winner satisfies
$t(L_{\hat m}-R^*)\le D$. Apply this at both signs and let $t$
approach zero. [<code>AIC.TiltBound.change</code>](../lean/RegularSecond/AIC/Secants.lean)
allows score perturbations uniformly bounded almost surely by a
deterministic $o(\Gamma)$. Section 15.4 uses this route for squared
error. Section 15.15 proves the likelihood costs without it. Build with
<code>lake build RegularSecond.AIC.Secants</code>.
No human has read this proof.

**Lean.** [<code>LogScore.ideal_difference</code>](../lean/RegularSecond/AIC/Experiment.lean)
specializes the mixing estimate to iid observations under
<code>UnitH1</code>. For $n>1$ the two perfectly corrected scores
differ by at most $2/(n-1)$ almost surely simultaneously for all
positive counts. Fixed-grid integrability follows because the
count vector has finite range. No human has read this proof.
Build with <code>lake build RegularSecond.AIC.Experiment</code>.

**Lean, conditional.** [<code>AIC.joint</code>](../lean/RegularSecond/AIC/Joint.lean)
applies this argument to the scores in the table, including both
training conventions for perfect likelihood correction. It assumes
<code>UnitDensity</code>, the four tilted bounds (classical AIC,
raw perfect likelihood, LSCV and perfect squared error), and
$1/n=o(\Gamma)$ and $\Gamma=o(R^*-\Gamma)$ with eventual positive
gain for KL. Section 15.4 supplies both squared-error bounds,
leaving only the KL hypotheses.
The two KL tilted bounds cannot hold, so this theorem says nothing
about likelihood (**Paper**, not refereed). Take $t>0$ fixed and
$m=n$. A positive fraction of cells is empty and each costs about $\log n$ times
its mass, so $L_n$ is of order $\log n$, while $S_k-S_n$ is bounded below
for every $k$ with high probability. Hence $D$ would be at least of order
$t\log n$. Section 15.15 replaces it for likelihood.
For every almost sure minimizing rule over all positive
integers with measurable selected loss, it gives eventual
integrability, strict excess over fixed risk, the cost limit in the
proposition and ratio one to expected hindsight. This implication
does not establish existence of minimizers. Build with
<code>lake build RegularSecond.AIC.Joint</code>.
No human has read this proof.

**Lean.** [<code>AIC.squared_separated</code>](../lean/RegularSecond/AIC/Joint.lean)
proves eventual positivity and $\Gamma=o(R^*-\Gamma)$ in squared
error under <code>UnitDensity</code>.
[<code>AIC.line_cost</code>](../lean/RegularSecond/AIC/Joint.lean)
evaluates the squared-error coefficient for the line and derivative
one on $[0,1]$ by computing the three integrals.
No human has read this proof.

**Where to resume.** Section 15.5 transfers the menu to a single
Gaussian bridge and gives the exact correction for removing the
bridge. Sections 15.6 and 15.7 give the quadratic and linear
correlation limits. Section 15.8 combines them on a common
refinement. Section 15.9 gives the centered Gaussian extrema.
Section 15.10 transfers them to differences of sample scores
after subtracting the deterministic risk differences. Section 15.11 gives
the sharp likelihood bias expansion under (S). Section 15.12 proves
the realized share on the critical band. Section 15.13 localizes
minimizers on the full menu and section 15.14 proves the realized
share there. Section 15.15 excludes the other counts and passes to
expectations, which completes the likelihood row.

### 15.4 Unconditional squared-error comparison in Lean

**Lean.** [<code>AIC.squared_costs</code>](../lean/RegularSecond/AIC/Squared.lean)
proves the squared-error row of section 15 under
<code>UnitDensity</code>, allowing zeros of the density. For either
score, take any sequence of almost sure minimizers over all positive
integer counts with measurable selected loss, for all sufficiently
large $n$. The selected loss is eventually integrable, its expectation
eventually exceeds $R^*$, its excess divided by $\Gamma$ tends to
$1/\sqrt{1+3r}$, and its ratio in expectation to hindsight tends to
one. [<code>AIC.squared_tilt</code>](../lean/RegularSecond/AIC/Squared.lean)
proves the two tilted bounds without additional assumptions.
[<code>AIC.ramp_lscv</code>](../lean/RegularSecond/AIC/Example.lean) writes the
result out for $f(x)=\tfrac12+x$, where the constant is $\sqrt{13}/7$.
Build with <code>lake build RegularSecond.AIC.Squared</code>.
No human has read this proof.

**Lean.** [<code>AIC.first_winner</code>](../lean/RegularSecond/AIC/Selector.lean)
constructs a measurable rule choosing the smallest minimizing count
for all sufficiently large samples almost surely. It returns one
if no minimizer exists.
[<code>AIC.negative_share</code>](../lean/RegularSecond/AIC/Selector.lean)
states the limit directly with the hindsight sign convention,
for **every** measurable choice of an almost sure minimizer.
[<code>AIC.selected_measurable</code>](../lean/RegularSecond/AIC/Selector.lean)
supplies measurability of the selected loss.
Build with <code>lake build RegularSecond.AIC.Selector</code>.
No human has read this proof.

**Lean.** For the very fine grids one can avoid counting forests.
Call a grid crowded if some $k$ cells contain at least $2k$
observations in total. For $1\le k\le m$, outside this event
[<code>AIC.sparse</code>](../lean/RegularSecond/AIC/Crowding.lean)
gives $\sum_j N_j^2\le n+4k^3$. Indeed fewer than $k$ cells
contain two or more points and each contains fewer than $2k$.
For iid data with a <code>UnitH1</code> density bounded by $F$,
[<code>AIC.crowded_bound</code>](../lean/RegularSecond/AIC/Crowding.lean)
bounds the event probability by $m^k n^{2k}(kF/m)^{2k}$ by
choosing the cells and the sample indices. Build with
<code>lake build RegularSecond.AIC.Crowding</code>.
No human has read this proof.

**Lean.** [<code>AIC.fine_envelope</code>](../lean/RegularSecond/AIC/Envelope.lean)
gives a nonnegative integrable $D_n$ such that $E D_n=O(n^{-4})$
and almost surely $m\le D_n$ on every crowded grid with $k=8$
and $m>n^4$. Sum $m$ times the crowding indicators. The expected
summands are bounded by $(8F)^{16}n^{16}/m^7\le (8F)^{16}/(n^4m^2)$.
Build with <code>lake build RegularSecond.AIC.Envelope</code>.
No human has read this proof.

**Lean.** [<code>AIC.fine_comparison</code>](../lean/RegularSecond/AIC/Fine.lean)
proves that for either squared-error score, eventually for every
$m>n^4$ and $|t|\le 1/10$, the improvement
$S_1-S_m+t(L_m-L_1)$ is at most $2m$ and is strictly negative
unless the grid is crowded. At $t=0$ all counts competitive with
one bin are thus bounded by $n^4+D_n$.
[<code>AIC.winners</code>](../lean/RegularSecond/AIC/Fine.lean)
deduces almost sure existence of unrestricted winners for all
sufficiently large $n$ and integrability of every measurable
selected loss, under <code>UnitH1</code>. Use
$L_m\le A_m+\int f^2\le m+\int f^2$.
Build with <code>lake build RegularSecond.AIC.Fine</code>.
No human has read this proof.

**Lean.** [<code>AIC.extend_tilt</code>](../lean/RegularSecond/AIC/Truncate.lean)
reduces the squared-error tilted bounds to the finite search
$1\le m\le n^4$. For either score under <code>UnitDensity</code>,
add $2D_n$ to the finite upper bound and compare each further
count to the one-bin term already included. The resulting extra
expectation is $o(\Gamma)$. The reduction is unconditional.
The proof of the finite estimate follows below.
Build with <code>lake build RegularSecond.AIC.Truncate</code>.
No human has read this proof.

**Lean.** [<code>AIC.grid_poisson</code>](../lean/RegularSecond/AIC/Clipped.lean)
bounds the upper tail for a Poisson sample of mean $n$.
Let $V=6Fn^2/m+2n$, where $F\ge1$ bounds the
<code>UnitH1</code> density. For $B\ge0$, $x>0$ and positive
$n,m$, the probability that
$\sum_j\min\{(N_j-np_j)^2,B\}\ge n+2(\sqrt{Vx}+xB)$
is at most $e^{-x}$. The exponential moment bound clips the
squares while retaining their original means and second moments.
Build with <code>lake build RegularSecond.AIC.Clipped</code>.
No human has read this proof.

**Lean.** [<code>AIC.upper_sum</code>](../lean/RegularSecond/AIC/Upper.lean)
removes clipping and returns to exactly $n$ iid observations.
With $B=4(nF/m+4x)x$, the probability that the sum of the
original squared deviations exceeds the same threshold is at
most $(K\sqrt n+2m)e^{-x}$. The first term pays for conditioning
on the sample size, the second for any cell exceeding the cap.
Taking $x=20\log n$, [<code>AIC.uniform_upper</code>](../lean/RegularSecond/AIC/Upper.lean)
gives simultaneous control through $n^4$ with failure probability
$O(n^{-12})$. Build with <code>lake build RegularSecond.AIC.Upper</code>.
No human has read this proof.

**Lean.** [<code>AIC.uniform_linear</code>](../lean/RegularSecond/AIC/Linear.lean)
controls the linear term in the same finite search. With any
$0<\theta\le 1/(2F)$, the bound
$|W_m|\le \theta F E_m+20\log n/(n\theta)$ holds for every
$1\le m\le n^4$ except with probability at most $2/n^{16}$.
It follows by bounding the second moment of $f_m-f$ under the
sampling law by $F E_m$.
Build with <code>lake build RegularSecond.AIC.Linear</code>.
No human has read this proof.

**Lean.** [<code>AIC.prices</code> and <code>AIC.radius_le</code>](../lean/RegularSecond/AIC/Scale.lean)
put these bounds on the same scale. Set $M=m_0$, $q=n\gamma_n$,
$a=q/M$, $x=20\log n$. Eventually $x^3\le q\le an$ and
$x\le Haq$ for a fixed $H$. The quadratic threshold above
the Poisson mean, multiplied by $m/n^2$, is then at most
$(2(6F+2)H+8F+32)(\gamma_n+am/n)$ for every $m\ge1$.
[<code>AIC.rate_small</code>](../lean/RegularSecond/AIC/Scale.lean)
gives $a\to0$. Build with <code>lake build RegularSecond.AIC.Scale</code>.
No human has read this proof.

**Lean.** [<code>AIC.control</code>](../lean/RegularSecond/AIC/Control.lean)
combines both tails of the quadratic term with the linear bound.
For every <code>UnitH1</code> density, except on an event of
probability $O(n^{-12})$, simultaneously for $1\le m\le n^4$,
$$
 |D_m|+|W_m|\le C\{\gamma_n+a(E_m+m/n)\}.
$$
Here $C$ depends only on the density. The lower tail uses
<code>Noise.loss_tail_one</code> with the same threshold.
Build with <code>lake build RegularSecond.AIC.Control</code>.
No human has read this proof.

**Lean.** [<code>AIC.outer_risk</code> and <code>AIC.inner_risk</code>](../lean/RegularSecond/AIC/Window.lean)
localize by fixed risk under <code>UnitDensity</code>. For each
$0<\eta<1/4$ and fixed $D>0$, eventually every positive count
with $R_m-R^*\le D\gamma_n$ lies in the outer window of radius
$M^{3/4+\eta}$. In the inner window of radius $M^{3/4-\eta}$,
the excess is uniformly $o(\gamma_n)$. Build with
<code>lake build RegularSecond.AIC.Window</code>.
No human has read this proof.

**Lean.** [<code>AIC.score_gain</code>](../lean/RegularSecond/AIC/Slack.lean)
gives an exact simplification. Up to a term common to the grids,
the score is $R_m-d(D_m+2W_m)$, with $d=1$ for perfect correction
and $d=1+2/(n-1)$ for LSCV. Write $b_m=R_m-R^*$.
[<code>AIC.moderate</code>](../lean/RegularSecond/AIC/Slack.lean)
bounds $|D_m|+|W_m|$ by $C\gamma_n+b_m/16$ through $n^4$,
under <code>UnitDensity</code>, except with probability $O(n^{-12})$.
Build with <code>lake build RegularSecond.AIC.Slack</code>.
No human has read this proof.

**Lean.** [<code>AIC.peaks</code>](../lean/RegularSecond/AIC/Peak.lean)
gives the sharp tilted maximum on the event of
<code>AIC.moderate</code>. For each fixed $|t|\le1/4$, with
probability tending to one on this event, the maximum over
$1\le m\le n^4$ of
$$
 d(D_m+2W_m)+tD_m-(1-t)b_m
$$
divided by $\gamma_n$ is within any fixed positive tolerance of
$\sqrt{(1+t)^2+3r}$, uniformly over $1\le d\le 1+2/(n-1)$.
[<code>AIC.gain_bounds</code>](../lean/RegularSecond/AIC/Peak.lean)
excludes $b_m>20C\gamma_n$ from the upper bound.
Use the window theorem with coefficient $1+t$ on the quadratic
noise and $2$ on the linear noise. Build with
<code>lake build RegularSecond.AIC.Peak</code>.
No human has read this proof.

**Lean.** [<code>AIC.typical</code> and <code>AIC.crude</code>](../lean/RegularSecond/AIC/Payment.lean)
give fallback bounds for $|t|\le1/4$ on the finite search.
Comparing to a count within $\gamma_n$ of the best fixed risk
costs at most $(10C+2)\gamma_n$ on the event of
<code>AIC.moderate</code>. Comparing to one bin costs $O(n^4)$
almost surely. [<code>AIC.charge</code>](../lean/RegularSecond/AIC/Payment.lean)
combines the sharp and fallback bounds using measurable supersets
of the exceptional events, allowing a negative sharp bound.
Build with <code>lake build RegularSecond.AIC.Payment</code>.
No human has read this proof.


**Lean.** [<code>AIC.finite_tilt</code>](../lean/RegularSecond/AIC/Squared.lean)
subtracts the untilted maximum from the tilted maximum. On the
main event this gives the difference of the two sharp coefficients
up to arbitrary tolerance. The two exceptional contributions are
$o(\gamma_n)$ by the preceding estimates, since $n^4 n^{-12} =
n^{-8}$. [<code>AIC.budget</code>](../lean/RegularSecond/AIC/Squared.lean)
uses $\Gamma/\gamma_n\to1$ to change scales for either sign of
the difference. Apply the infinite-tail reduction and the secant
argument of section 15.3. No human has read this proof.

### 15.5 Likelihood on the integer menu in Lean

**Lean.** [<code>LogScore.all_close</code>](../lean/RegularSecond/AIC/LogMenu.lean)
proves that under <code>UnitH1</code> with $f\ge c>0$ on $(0,1]$,
for all sufficiently large $n$, except with probability at most
$2/n^{18}$, every menu cell satisfies $|u_j-p_j|\le n^{-7/24}p_j$.
Indeed $4(20\log n)\le n^{-7/12}np_j$ throughout the menu.
Apply the single-cell bound and sum over at most $n^2$ cells.
Build with <code>lake build RegularSecond.AIC.LogMenu</code>.
No human has read this proof.

**Lean.** Write $Z_m=\sum_j(u_j-p_j)^2/(2p_j)$.
[<code>LogScore.local_scores</code>](../lean/RegularSecond/AIC/LogLocal.lean)
proves, on the preceding event with observations in $(0,1]$,
$$
 |-P\log G_m+P\log f_m-Z_m|\le 2n^{-7/8},\qquad
 |{-P_n\log f_m}-T_m-Z_m|\le4n^{-7/8}.
$$
Both training conventions agree there. Summing the Taylor
remainders uses $|u_j-p_j|^3/p_j^2\le n^{-7/8}p_j$.
[<code>LogScore.quadratic_mean</code>](../lean/RegularSecond/AIC/LogLocal.lean)
gives $E Z_m=(m-1)/(2n)$ exactly for any positive $m,n$ and
positive cell probabilities. Thus the $Q_m$ of section 13.2
has mean $-1/(2n)$. Build with
<code>lake build RegularSecond.AIC.LogLocal</code>.
No human has read this proof.

**Lean.** [<code>LogScore.global_scores</code>](../lean/RegularSecond/AIC/LogGlobal.lean)
bounds both absolute remainders by $3n^3$ for every sample in
$(0,1]^n$ when $1\le m\le n$ and $c\ge1/n$. Positive empirical
heights, mixed heights and population heights lie in $[1/n,n]$.
An empty raw cell contributes zero to training. Also $p_j\ge1/n^2$,
so $Z_m\le n^3$. Build with
<code>lake build RegularSecond.AIC.LogGlobal</code>.
No human has read this proof.

**Lean.** [<code>LogScore.envelope</code>](../lean/RegularSecond/AIC/LogExpected.lean)
bounds both remainders simultaneously over the integer menu by a
single integrable random variable with mean at most $10n^{-7/8}$.
Use $4n^{-7/8}$ plus $3n^3$ on a measurable cover of the exceptional
event. The latter costs at most $6/n^{15}$ in expectation.
[<code>LogScore.calibration</code>](../lean/RegularSecond/AIC/LogExpected.lean)
therefore gives, uniformly over the menu, for either training convention,
$$
 |E[-P\log G_m]+P\log f_m-(m-1)/(2n)|\le10n^{-7/8},\qquad
 |p_m^*-(m-1)/n|\le20n^{-7/8}.
$$
Here the linear training term has mean $-P\log f_m$ by
[<code>LogScore.linear_mean</code>](../lean/RegularSecond/AIC/LogExpected.lean).
This verifies calibration at the hindsight scale on the menu.
The sharper rate over the wider range in section 15.1 remains on paper.
Build with <code>lake build RegularSecond.AIC.LogExpected</code>.
No human has read this proof.

**Lean.** [<code>LogScore.tilted_menu</code>](../lean/RegularSecond/AIC/LogTilt.lean)
applies simultaneously to classical AIC and both perfectly corrected
scores $S_m$ in the unshifted convention. For $|t|\le1$ put
$$
 A_m(t)=-P_n\log f_m+(m-1)/n-t B_m-(1+t)Z_m,
 \qquad B_m=P\log f-P\log f_m.
$$
For all sufficiently large $n$ there is a single integrable $D_n$
with $E D_n\le40n^{-7/8}$ such that almost surely
$$
 |S_m-tL_m-A_m(t)|\le D_n
$$
for every menu count, score and tilt above. Take twice the preceding
envelope plus the penalty error bound. The factor $1+t$ comes from
the opposite signs of the training and test quadratic terms.
Build with <code>lake build RegularSecond.AIC.LogTilt</code>.
No human has read this proof.

**Lean.** On a common refinement of size $M$, put
$v_j=p_j+[H((j+1)M/m)-H(jM/m)]/n$. For the centered empirical
cumulative counts this recovers $u_j$ by
[<code>LogScore.grid_data</code>](../lean/RegularSecond/AIC/LogBridge.lean).
If $H$ differs from those counts by at most $d$ in supremum norm,
[<code>LogScore.linear_bridge</code>](../lean/RegularSecond/AIC/LogBridge.lean)
bounds the change in the linear term by $Cd/n$.
Summation by parts uses the bounded total variation of the log
heights, since $\log$ is $1/c$-Lipschitz above $c$.
[<code>LogScore.quadratic_bridge</code>](../lean/RegularSecond/AIC/LogBridge.lean)
bounds the change in $Z_m$ by $2n^{-7/8}$ when
$|u_j-p_j|\le\delta p_j$, $2d\le\delta^2np_j$ for every cell
and $\delta=n^{-7/24}\le1/2$. Indeed $|u_j-v_j|\le\delta^2p_j$,
so factoring the difference of squares costs at most $2\delta^3p_j$
per cell. Build with <code>lake build RegularSecond.AIC.LogBridge</code>.
No human has read this proof.

**Lean.** [<code>LogScore.transfer</code>](../lean/RegularSecond/AIC/LogTransfer.lean)
compares sample events to events for a single Gaussian bridge.
Take any common refinement $M$ of the integer menu, for example $n!$
for large $n$. Use the cumulative Gaussian bridge $H$ in count units
and the preceding $v_j$. Write
$$
 Z^H_m=\sum_j (v_j-p_j)^2/(2p_j),\quad
 L^H_m=B_m+Z^H_m,\quad
 S^H_m=-\sum_j v_j\log(mp_j)+(m-1)/n-Z^H_m.
$$
Suppose a measurable sample event $E$ forces a measurable cumulative
path event $S$ for every path satisfying, simultaneously over the menu,
$$
 |L_m-L^H_m|\le4n^{-7/8},\qquad
 |C_m-S^H_m|\le7n^{-7/8},\qquad
 |S_m-S^H_m|\le27n^{-7/8}
$$
on samples in $(0,1]^n$. Here $C_m$ is unshifted classical AIC and
the last inequality applies to both perfect scores. Then
$P(E)\le P(H\in S)+A/n^{18}$ for all sufficiently large $n$.
The KMT comparison costs $O(n^{-18})$ for a sufficiently large
constant times $\log n$ in cumulative error. The cell budget holds
for every such fixed constant. Outside the exceptional cell event
the two deterministic bounds above and local calibration apply.
Build with <code>lake build RegularSecond.AIC.LogTransfer</code>.
No human has read this proof.

**Lean.** Use independent standard normals $w_i$ and cumulative sums
$W(k)=\sqrt n\sum_{i<k}\sqrt{p_{M,i}}w_i$. Write $z=W(M)/n$
and $H$ for the bridge obtained by subtracting $P([0,k/M])W(M)$.
[<code>LogScore.remove_bridge</code>](../lean/RegularSecond/AIC/LogWhite.lean)
proves the identities for every vector $w$,
$$
 L^W_m=L^H_m+z^2/2,\qquad
 S^W_m=S^H_m-zP\log f_m-z^2/2 .
$$
The cell perturbation is $zp_j$, and the bridge increments sum
to zero. Hence the loss rankings are identical. For
$T^H_m=S^H_m-tL^H_m$ and its analogue with $W$,
[<code>LogScore.tilted_gap_white</code>](../lean/RegularSecond/AIC/LogWhite.lean)
gives for every real $t$ and every pair of grids dividing $M$
$$
 (T^W_m-T^W_k)-(T^H_m-T^H_k)=z(B_m-B_k).
$$
The shift in a score comparison depends only on the total increment
and the bias difference. Build with
<code>lake build RegularSecond.AIC.LogWhite</code>.
No human has read this proof.

### 15.6 Covariance of the likelihood quadratic terms in Lean

**Lean.** On an $M$-cell refinement write $b_m(i)$ for the coarse
cell containing fine cell $i$, and set
$r_{mi}=Mp_{M,i}/(mp_{m,b_m(i)})$.
[<code>LogScore.ratio_close</code>](../lean/RegularSecond/AIC/LogRatio.lean)
proves $|r_{mi}-1|\le\varepsilon$ eventually, uniformly in $i$
and in multiples $M$ of $m$. Both heights approach the density
at the same fine right endpoint and the denominator is at least $c$.
Write $H_m(i,j)=1\{b_m(i)=b_m(j)\}$ and
$$
 J_f(M,m,k)=\frac{m}{M^2}\sum_{i,j}H_m(i,j)H_k(i,j)r_{mi}r_{kj}.
$$
[<code>LogScore.overlap_close</code>](../lean/RegularSecond/AIC/LogRatio.lean)
gives $|J_f-J_1|\le3\varepsilon J_1$ once both counts are large
enough, for every common refinement and $0<\varepsilon\le1$.
Here $J_1$ is the uniform-density kernel integral from the
squared-error proof. Build with <code>lake build RegularSecond.AIC.LogRatio</code>.
No human has read this proof.

**Lean.** Write $A_m(i,j)=H_m(i,j)\sqrt{p_{M,i}p_{M,j}}/
(2np_{m,b_m(i)})$ for the symmetric matrix on a common refinement.
[<code>LogScore.matrix_form</code>](../lean/RegularSecond/AIC/LogMatrix.lean)
identifies the centered white quadratic $Z^W_m-m/(2n)$ with
<code>gForm</code> for $A_m$ and zero linear coefficient.
In the Gaussian covariance convention of the maxima theorem,
[<code>LogScore.matrix_cov</code>](../lean/RegularSecond/AIC/LogMatrix.lean)
and [<code>LogScore.matrix_var</code>](../lean/RegularSecond/AIC/LogMatrix.lean)
give exactly
$$
 \operatorname{gCov}(A_m,A_k)=\frac{k}{2n^2}J_f(M,m,k),\qquad
 \operatorname{gVar}(A_m)=\frac{m}{2n^2}.
$$
The second identity uses the sum of the fine masses in each
coarse cell. Build with <code>lake build RegularSecond.AIC.LogMatrix</code>.
No human has read this proof.

**Lean.** For <code>UnitH1</code> densities with $f\ge c>0$ on
$(0,1]$, let $a_n\to\infty$. Take $m/a_n,k/a_n\to1$ with
$|m-k|\to\infty$. The common refinement $M$ may depend on
$n,m,k$. Then
$$
 \frac{\operatorname{gCov}(A_m,A_k)}{a_n/(2n^2)}\to\frac23,\qquad
 \frac{\operatorname{gCov}(A_m,A_k)}
 {\sqrt{\operatorname{gVar}(A_m)\operatorname{gVar}(A_k)}}\to\frac23 .
$$
[<code>LogScore.covariance_far</code>](../lean/RegularSecond/AIC/LogCov.lean)
and [<code>LogScore.correlation_far</code>](../lean/RegularSecond/AIC/LogCov.lean)
use the joint filter <code>farF</code> for these conditions.
The uniform overlap tends to $2/3$ by the phase average in
[<code>Formula.farLimit_loss</code>](../lean/RegularSecond/Formula/Cov.lean)
and [<code>Noise.quadJ_far</code>](../lean/RegularSecond/Noise/QuadLimit.lean).
The relative bound above gives the same limit for $J_f$.
This argument needs no rate of continuity beyond the density
hypotheses. The result concerns the quadratic terms alone.
Build with <code>lake build RegularSecond.AIC.LogCov</code>.
No human has read this proof.

### 15.7 The linear log term in Lean

**Lean.** Assume <code>UnitH1</code> and $f\ge c>0$ on $(0,1]$.
Set $s_m(x)=\{mx\}-1/2$ and $b_m=\log(f/f_m)$ as in section 13.1.
For a measurable version $v$ of the derivative, write
$E_m=m(f-f_m)-v s_m$. The cellwise calculation in
[<code>Noise.fitErr_energy</code>](../lean/RegularSecond/Noise/SlopeFit.lean)
bounds $\int E_m^2$ by $5/2$ times the sum of the within-cell
squared deviations of $v$ from its cell averages. This tends to zero
for every square-integrable slope by
[<code>SlopeL2.wobble_small</code>](../lean/RegularSecond/Select/BiasH1.lean).
No rate of translation continuity is needed.

[<code>LogScore.remainder_small</code>](../lean/RegularSecond/AIC/LogSaw.lean)
proves $\int (f\,m b_m-vs_m)^2\to0$. Indeed for any fixed
$0<\delta\le1$, eventually $|f-f_m|\le\delta f_m$ uniformly.
The two inequalities for $\log u$ obtained from $\log u\le u-1$
and its reciprocal give $|f b_m-(f-f_m)|\le\delta |f-f_m|$.
Thus the squared error is at most $2\delta^2v^2+8E_m^2$.
Build with <code>lake build RegularSecond.AIC.LogSaw</code>.
No human has read this proof.

**Lean.** [<code>LogScore.cross_error</code>](../lean/RegularSecond/AIC/LogProduct.lean)
proves for any two counts tending to infinity
$$
 mk\int_0^1 b_m b_k f -
 \int_0^1 \frac{v^2}{f}s_m s_k\longrightarrow 0 .
$$
For $R_j=f\,j b_j-vs_j$, the absolute difference of the integrands
is bounded for each $\delta>0$ by
$[\delta v^2+(1+1/\delta)(R_m^2+R_k^2)]/c$.
First fix $\delta$ small and then use the preceding error bound.
[<code>LogScore.info_pos</code>](../lean/RegularSecond/AIC/LogProduct.lean)
uses the upper bound on $f$ and nonzero slope energy to show that
the integral of $v^2/f$ is positive.
Build with <code>lake build RegularSecond.AIC.LogProduct</code>.
No human has read this proof.

**Lean.** Let $J=\int_0^1(f')^2/f$. For $m,k$ near any common
scale $a_n\to\infty$ with $m/a_n,k/a_n\to1$ and $|m-k|\to\infty$,
[<code>LogScore.cross_far</code>](../lean/RegularSecond/AIC/LogLinear.lean)
and [<code>LogScore.cross_diag</code>](../lean/RegularSecond/AIC/LogLinear.lean)
give
$$
 mk\,P(b_m b_k)\longrightarrow0,\qquad
 m^2 P(b_m^2)\longrightarrow J/12>0.
$$
The two sawtooths have limiting product average zero by
equidistribution with integrable weight $v^2/f$. The diagonal uses
the mean square $1/12$ of one sawtooth. Thus in the white-noise
covariance convention $P(b_m b_k)$ of section 13.2,
[<code>LogScore.white_corr_far</code>](../lean/RegularSecond/AIC/LogLinear.lean)
proves eventual positivity of both variances and convergence of
the correlation to zero. The common factor $1/n$ cancels.
Build with <code>lake build RegularSecond.AIC.LogLinear</code>.
No human has read this proof.

**Lean.** The same limits hold after centering. In fact,
[<code>LogScore.mean_bias</code>](../lean/RegularSecond/AIC/LogCenter.lean)
proves $P b_m=B_m$ and
$0\le B_m\le c^{-1}\int_0^1(f-f_m)^2$ by integrating
$0\le x\log(x/y)-(x-y)\le (x-y)^2/c$ for $x>0,\ y\ge c$.
The linear term integrates to zero in every bin. Hence $mB_m\to0$.
For $K(m,k)=P(b_m b_k)-B_m B_k$, the limits
$m^2K(m,m)\to J/12$ and $mkK(m,k)\to0$ follow in
[<code>LogScore.centered_diag</code>](../lean/RegularSecond/AIC/LogCenter.lean)
and [<code>LogScore.centered_far</code>](../lean/RegularSecond/AIC/LogCenter.lean).
[<code>LogScore.centered_corr_far</code>](../lean/RegularSecond/AIC/LogCenter.lean)
gives eventual positivity and the zero correlation limit for this
kernel as well. Both correlation theorems require a diverging gap.
Build with <code>lake build RegularSecond.AIC.LogCenter</code>.
No human has read this proof.

**Lean.** For $f(x)=1/2+x$ on $[0,1]$, extended by zero,
[<code>LogScore.line_hypotheses</code>](../lean/RegularSecond/AIC/LogLine.lean)
verifies the density assumptions with $c=1/2$ and computes
$J=\int_0^1(1/2+x)^{-1}\,dx=\log 3$.
[<code>LogScore.line_limits</code>](../lean/RegularSecond/AIC/LogLine.lean)
gives $m^2P(b_m^2)\to(\log 3)/12$ and both correlation limits.
Build with <code>lake build RegularSecond.AIC.LogLine</code>.
No human has read this proof.

### 15.8 Tilted likelihood on a common Gaussian vector in Lean

**Lean.** On the refinement of section 15.6, set
$$
 d_m(i)=\sqrt{p_{M,i}/n}\log\frac{Mp_{M,i}}{mp_{m,b_m(i)}},
 \qquad X_m(t)=\operatorname{gForm}(-(1+t)A_m,d_m;w).
$$
The subscript in $b_m(i)$ here denotes the containing cell.
With $R_m^0=B_m+m/(2n)$ and $z=W(M)/n$ from section 15.5,
[<code>LogScore.gap_eq</code>](../lean/RegularSecond/AIC/LogVector.lean)
gives the exact identity
$$
 T_m^H-T_k^H=(1-t)(R_m^0-R_k^0)+X_m(t)-X_k(t)-z(B_m-B_k).
$$
The fine-grid log term added to both scores cancels in the difference.
[<code>LogScore.tilt_cov</code>](../lean/RegularSecond/AIC/LogVector.lean)
splits the Gaussian covariance into $(1+t)^2$ times the quadratic
covariance and $d_m^\top d_k$.
Build with <code>lake build RegularSecond.AIC.LogVector</code>.
No human has read this proof.

**Lean.** The linear term on the refinement uses a log ratio of
two cell heights. With $b_m(x)=\log(f(x)/f_m(x))$,
[<code>LogScore.fine_integral</code>](../lean/RegularSecond/AIC/LogRefine.lean)
gives
$$
 nmk\,d_m^\top d_k=mk\,P[(b_m-b_M)(b_k-b_M)].
$$
[<code>LogScore.fine_limit</code>](../lean/RegularSecond/AIC/LogRefine.lean)
proves that this has the limit of $mk\,P(b_m b_k)$ whenever the
latter exists, the counts diverge and $m/M,k/M\to0$.
Indeed $|ijP(b_i b_j)|\le i^2P(b_i^2)+j^2P(b_j^2)$ stays bounded.
The three extra terms carry factors $k/M,m/M,mk/M^2$.
Build with <code>lake build RegularSecond.AIC.LogRefine</code>.
No human has read this proof.

**Lean.** Assume <code>UnitH1</code> and $f\ge c>0$ on $(0,1]$.
Take $a=a_n=(nJ/6)^{1/3}$, $V=a/(2n^2)$ and a common refinement
$M_n\ge n$ divisible by the counts near $a$.
For every fixed real $t$, as $m/a,k/a\to1$,
[<code>LogScore.tilt_diag</code>](../lean/RegularSecond/AIC/LogScale.lean)
and [<code>LogScore.tilt_far</code>](../lean/RegularSecond/AIC/LogScale.lean)
give in the Gaussian form convention
$$
 \frac{\operatorname{Var} X_m(t)}{V}\to (1+t)^2+1,\qquad
 \frac{\operatorname{Cov}(X_m(t),X_k(t))}{V}
 \to \frac23(1+t)^2\quad (|m-k|\to\infty).
$$
In these units the linear variance tends to one since $6a^3=nJ$.
[<code>LogScore.gap_limit</code>](../lean/RegularSecond/AIC/LogScale.lean)
subtracts twice the covariance to give, for the separated grids,
$$
 \frac{\operatorname{Var}(X_m(t)-X_k(t))}{a/(3n^2)}
 \longrightarrow 4+2t+t^2.
$$
[<code>LogScore.gap_optimum</code>](../lean/RegularSecond/AIC/LogScale.lean)
specializes this to the explicit scale and refinement $M_n=n!$.
The factorial is only an existence construction.
Build with <code>lake build RegularSecond.AIC.LogScale</code>.
No human has read this proof.

**Lean.** [<code>LogScore.tilt_op</code>](../lean/RegularSecond/AIC/LogNorm.lean)
bounds the operator norm of $-(1+t)A_m$ by $|1+t|/(2n)$
for any common refinement. Within each coarse cell, Cauchy–Schwarz
uses the sum of the fine masses, which cancels the coarse mass in
the denominator. Thus the bound does not grow with the dimension
of the common vector. Build with <code>lake build RegularSecond.AIC.LogNorm</code>.
No human has read this proof.

### 15.9 Centered Gaussian likelihood extremes in Lean

**Lean.** Under the hypotheses of section 15.8, take any deterministic
finite sets $W_n$ with $N_n=|W_n|\to\infty$ and
$\sup_{m\in W_n}|m/a_n-1|\to0$. For example one may take all counts
within $a_n^{3/4}$ of $a_n$ and use $M_n=n!$. Put $D=1+(1+t)^2/3$.
For either fixed sign $s=\pm1$,
[<code>LogScore.win_form</code>](../lean/RegularSecond/AIC/LogWindow.lean)
identifies the normalized forms as
$$
 Y_m=\frac{s}{\sqrt{VD}}\left(X_m(t)-N_n^{-1}
       \sum_{k\in W_n} X_k(t)\right).
$$
[<code>LogScore.win_cov</code>](../lean/RegularSecond/AIC/LogWindow.lean)
gives variance tending uniformly to one and covariance tending
uniformly to zero for diverging count separation. Averaging removes
the common covariance from section 15.8. For fixed separation cutoff
$T$, at most $2T$ entries per row need the crude bound by the
average of the two variances. Their fraction tends to zero.
Build with <code>lake build RegularSecond.AIC.LogWindow</code>.
No human has read this proof.

**Lean.** In the same setting, for each $\epsilon>0$ and
$L_n=\sqrt{2\log N_n}$,
[<code>LogScore.win_upper</code>](../lean/RegularSecond/AIC/LogExtrema.lean)
and [<code>LogScore.win_lower</code>](../lean/RegularSecond/AIC/LogExtrema.lean)
give
$$
 P(\max_{m\in W_n} Y_m>(1+\epsilon)L_n)\to0,\qquad
 P(\max_{m\in W_n} Y_m<(1-\epsilon)L_n)\to0.
$$
The normalized operator norm is eventually at most $N_n^{-1/4}$
since $N_n\le 2a_n$ eventually. For the lower bound, fix the
covariance tolerance first. Choose the corresponding separation $T$
and keep a largest residue class modulo $T+1$. It has at least
$N_n/(2(T+1))$ members eventually, so the leading level is unchanged.
The centering still uses the entire window.
Build with <code>lake build RegularSecond.AIC.LogExtrema</code>.
No human has read this proof.

**Lean.** For $a_n\to\infty$ and fixed $0<p<1$,
[<code>LogScore.band_local</code>](../lean/RegularSecond/AIC/LogBand.lean)
verifies the window hypotheses above for $|m-a_n|\le a_n^p$.
In particular both $p=3/4\pm\eta$ work for $0<\eta<1/4$.
For $g_n=\sqrt{a_n\log a_n}/(2n)$ and each fixed $t$,
[<code>LogScore.band_level</code>](../lean/RegularSecond/AIC/LogBand.lean)
and [<code>LogScore.critical_level</code>](../lean/RegularSecond/AIC/LogBand.lean)
give the deterministic conversion
$$
 \frac{\sqrt{VD}\,L_n}{g_n}\longrightarrow
 \sqrt{4pD},\qquad
 \sqrt{4pD}=\sqrt{4+2t+t^2}\quad(p=3/4).
$$
Indeed $a_n^p\le N_n\le 3a_n^p$ eventually, so
$\log N_n/\log a_n\to p$. This identifies the level for the
centered noise. The deterministic risk differences in the tilted
score still enter the selection problem.
Build with <code>lake build RegularSecond.AIC.LogBand</code>.
No human has read this proof.

### 15.10 From centered likelihood extremes to score differences

**Lean.** Keep the density, scale and refinement of section 15.8.
For fixed $t$, on any eventually nonempty deterministic finite
window with $\sup_{m\in W_n}|m/a_n-1|\to0$,
[<code>LogScore.average_small</code>](../lean/RegularSecond/AIC/LogAverage.lean)
gives $\overline X(t)=o_p(g_n)$ with $g_n$ as in section 15.9.
The variance of the average is bounded by the largest individual
variance and the operator norm is bounded by $|1+t|/(2n)$.
The Gaussian tail estimate therefore applies at a diverging
multiple of the standard deviation bound.
[<code>LogScore.point_small</code>](../lean/RegularSecond/AIC/LogAverage.lean)
applies the same argument to a singleton chosen deterministically
from a growing local window. No independence between grids is used.
Build with <code>lake build RegularSecond.AIC.LogAverage</code>.
No human has read this proof.

**Lean.** Keep these assumptions. For fixed $0<p<1$, take the band
$W_n=\{m:|m-a_n|\le a_n^p\}$, a deterministic $k_n\in W_n$
eventually and either fixed sign $s=\pm1$.
[<code>LogScore.anchored_peak</code>](../lean/RegularSecond/AIC/LogPeak.lean)
gives
$$
 \max_{m\in W_n}s(X_m(t)-X_{k_n}(t))
   =\sqrt{4pD}\,g_n+o_p(g_n).
$$
[<code>LogScore.centered_peak</code>](../lean/RegularSecond/AIC/LogPeak.lean)
first puts both bounds of section 15.9 on the gain scale. Replacing
the window mean by the reference value then costs $o_p(g_n)$.
Build with <code>lake build RegularSecond.AIC.LogPeak</code>.
No human has read this proof.

**Lean.** Under the same assumptions let
$R_m^0=B_m+m/(2n)$ and use the tilted bridge scores $T_m^H$ of
section 15.8. [<code>LogScore.bridge_peak</code>](../lean/RegularSecond/AIC/LogBridgePeak.lean)
proves the same maximum formula with $X_m(t)-X_{k_n}(t)$ replaced by
$$
 T_m^H-T_{k_n}^H-(1-t)(R_m^0-R_{k_n}^0).
$$
Indeed the extra term is the total Gaussian increment divided by
$n$, times the bias difference. The increment is at most
$\sqrt{n\log a_n}$ in absolute value with probability tending to
one. Since $mB_m\to0$ and $a_n^3=nJ/6$, the product is $o_p(g_n)$
uniformly on the band.
Build with <code>lake build RegularSecond.AIC.LogBridgePeak</code>.
No human has read this proof.

**Lean.** [<code>LogScore.sample_peak</code>](../lean/RegularSecond/AIC/LogSamplePeak.lean)
transfers the formula to iid data under <code>UnitH1</code> with
$f\ge c>0$ on $(0,1]$. Take $a_n=(nJ/6)^{1/3}$ and the same band,
reference count and sign as above. Fix any real $t$. Let $S_m$ be
classical AIC or either perfect likelihood score from section 15,
$L_m$ the forward KL loss there and $T_m=S_m-tL_m$. Then
$$
 \max_{m\in W_n}s\left[T_m-T_{k_n}-(1-t)(R_m^0-R_{k_n}^0)\right]
   =\sqrt{4pD}\,g_n+o_p(g_n).
$$
[<code>LogScore.rounded_mem</code>](../lean/RegularSecond/AIC/LogSamplePeak.lean)
allows $k_n=\lceil a_n\rceil$. The entire band eventually lies in
the menu of section 15.5. On the coupling event the absolute error
is at most $(27+4|t|)n^{-7/8}$ per tilted score, hence at most
$2(27+4|t|)n^{-7/8}=o(g_n)$ per difference. Apply the transfer bound to
the event that the maximum misses its target interval.
This controls fluctuations in probability. Selecting a minimizer
also requires the deterministic curve, and expected loss requires
tail bounds.
Build with <code>lake build RegularSecond.AIC.LogSamplePeak</code>.
No human has read this proof.

### 15.11 The likelihood risk curve in Lean

**Lean.** Assume <code>UnitDensity</code> (including (S)) and
$f\ge c>0$ on $(0,1]$. For the KL bias $B_m=P\log(f/f_m)$,
[<code>LogScore.bias_expansion</code>](../lean/RegularSecond/AIC/LogBias.lean)
gives a constant $K>0$ such that for all sufficiently large counts
$$
 \left|B_m-\frac{J}{24m^2}\right|\le\frac{K}{m^2\sqrt m},
 \qquad J=\int_0^1\frac{(f')^2}{f}.
$$
[<code>LogScore.cell_remainder</code>](../lean/RegularSecond/AIC/LogBiasCell.lean)
compares each cell's KL contribution with its share of this
integral. The oscillation on a cell is at most $\|f'\|_2/\sqrt m$.
Use the reciprocal cell height in both the quadratic expansion of
KL and the Fisher integral. The oscillation controls both errors.
The remaining comparison is the squared-error approximation by
the line of mean slope on each cell. Condition (S) bounds the sum
of the within-cell squared deviations of the slope by $C/m$.
Build with <code>lake build RegularSecond.AIC.LogBias</code>.
No human has read this proof.

**Lean.** Under the same hypotheses, let $a=a_n=(nJ/6)^{1/3}$,
$R_m^0=B_m+m/(2n)$ and $g_n=\sqrt{a\log a}/(2n)$.
[<code>LogScore.critical_flat</code>](../lean/RegularSecond/AIC/LogCurve.lean)
proves
$$
 \sup_{|m-a|\le a^{3/4}}|R_m^0-3a/(4n)|=o(g_n).
$$
By [<code>LogScore.curve_eq</code>](../lean/RegularSecond/AIC/LogCurve.lean)
the difference equals the bias remainder plus
$(m-a)^2(2m+a)/(4m^2n)$. Both terms are $O(\sqrt a/n)$ on this band.

**Lean.** For iid data, with the same density assumptions, scores,
tilt, reference count and sign as in the empirical theorem of
section 15.10, now with $p=3/4$,
[<code>LogScore.critical_peak</code>](../lean/RegularSecond/AIC/LogCurve.lean)
gives the extreme of the observed score differences directly,
$$
 \max_{|m-a|\le a^{3/4}} s(T_m-T_{k_n})
    =\sqrt{4+2t+t^2}\,g_n+o_p(g_n).
$$
The preceding bound absorbs the deterministic difference for
each fixed $t$. This statement concerns a restricted search in probability.
Build both results with <code>lake build RegularSecond.AIC.LogCurve</code>.
No human has read these proofs.

### 15.12 A local likelihood share of minus one half in Lean

**Lean.** Take iid data under <code>UnitDensity</code> with $f\ge c>0$
on $(0,1]$. Restrict both searches to $I_n=\{m:|m-a_n|\le a_n^{3/4}\}$
and take any deterministic $k_n\in I_n$ eventually, for instance
$\lceil a_n\rceil$. Let $\hat m$ minimize classical AIC or either
perfect score from section 15, and let $i$ minimize the forward KL
loss $L_m$ of that section. Then
[<code>LogScore.critical_share</code>](../lean/RegularSecond/AIC/LogShare.lean)
gives
$$
 \frac{L_{k_n}-L_{\hat m}}{L_{k_n}-L_i}
   \ \xrightarrow{p}\ -\frac12.
$$
For every tolerance, with probability tending to one the denominator
is positive and the ratio is within tolerance for **all** minimizing
pairs. The reference loss is random even though its count is fixed.
This is a local, realized comparison. Section 15.15 has the
unrestricted comparison of expectations.

[<code>LogScore.critical_cost</code>](../lean/RegularSecond/AIC/LogShare.lean)
and [<code>LogScore.critical_gain</code>](../lean/RegularSecond/AIC/LogShare.lean)
prove the separate estimates
$$
 L_{\hat m}-L_{k_n}=\tfrac12 g_n+o_p(g_n),\qquad
 L_{k_n}-L_i=g_n+o_p(g_n).
$$
To see both, put $U_m=S_{k_n}-S_m$, $V_m=L_m-L_{k_n}$. Section 15.11
gives the maximum of $U_m+tV_m$ in units of $g_n$ as
$\psi(t)+o_p(1)$, where $\psi(t)=\sqrt{4+2t+t^2}$.
At a maximizer of $U_m$, the secants at small positive and negative
tilts bound $V_m/g_n$ on both sides, giving $\psi'(0)=1/2$.
For hindsight, $\max_m|U_m|\le3g_n$ with probability tending to one.
Compare $\max_m(U_m-TV_m)$ with $T\max_m(-V_m)$ for a large fixed
$T>0$. Since $|\psi(-T)-T|\le2$, choosing $T=6/\epsilon$ before
taking $n\to\infty$ gives accuracy $\epsilon$ for the gain.
Build with <code>lake build RegularSecond.AIC.LogShare</code>.
No human has read these proofs.

### 15.13 Localization on the full integer menu in Lean

**Lean.** Assume <code>UnitH1</code> and $f\ge c>0$ on $(0,1]$.
Fix any real tilt $t$. On the menu $\mathcal M_n$ of section 0 use
the common Gaussian refinement $n!$. Write $Z$ for the total
Gaussian increment of variance $n$, and put
$Y_m=X_m(t)-(Z/n)B_m$ in the notation of section 15.8.
[<code>LogScore.menu_tail</code>](../lean/RegularSecond/AIC/LogTail.lean)
gives a constant $D>0$ such that eventually, for every $z\ge0$,
$$
 P\left(\exists m\in\mathcal M_n:\ |Y_m|>
 zD\sqrt{m/n^2+1/(nm^2)}\right)\le 2(n+1)e^{1-z}.
$$
The quadratic variance is $(1+t)^2m/(2n^2)$. The diagonal log
covariance stays bounded in the units of section 15.7, so the
linear variance is $O(1/(nm^2))$ uniformly. The same scale covers
the bridge term since $mB_m\to0$. Apply the Gaussian tail bound
to each form and once to $Z$.
Build with <code>lake build RegularSecond.AIC.LogTail</code>.
No human has read this proof.

**Lean.** Now assume iid data, <code>UnitDensity</code> and
$f\ge c>0$ on $(0,1]$. Let $S$ be classical AIC or either perfect
likelihood correction, $L$ the forward KL loss and
$R_m^\circ=J/(24m^2)+m/(2n)$. For every fixed $\delta>0$ put
$\rho=n^{-5/6+\delta}$. For each fixed real $t$,
[<code>LogScore.sample_rate</code>](../lean/RegularSecond/AIC/LogMenuRate.lean)
gives, outside an event of probability $O(n^{-12})$, simultaneously
for all $m,k\in\mathcal M_n$,
$$
 |S_m-S_k-t(L_m-L_k)-(1-t)(R_m^\circ-R_k^\circ)|\le 6\rho.
$$
[<code>LogScore.joint_rate</code>](../lean/RegularSecond/AIC/LogMenuRate.lean)
takes $t=0,-1$ to control both score and loss differences, with
errors $6\rho$ and $12\rho$ respectively. Use $z=14\log n$ in
the Gaussian bound. The menu endpoints cost only powers of
$\log n$ in that bound and in the bias remainder of section 15.11.
The coupling error per score is $O_t(n^{-7/8})$.
Build with <code>lake build RegularSecond.AIC.LogMenuRate</code>.
No human has read this proof.

**Lean.** Under the same assumptions, for each fixed $\eta>0$,
[<code>LogScore.menu_localization</code>](../lean/RegularSecond/AIC/LogLocalize.lean)
puts every minimizer of $S$ and every minimizer of $L$ over
$\mathcal M_n$ in
$$
 |m-a_n|\le a_n^{3/4+\eta},\qquad a_n=(nJ/6)^{1/3},
$$
simultaneously outside an event of probability $O(n^{-12})$.
[<code>LogScore.tilted_localization</code>](../lean/RegularSecond/AIC/LogLocalize.lean)
gives the same conclusion for every minimizer of $S-tL$ for each
fixed $t<1$. The leading curve then has positive coefficient $1-t$.

For the proof, subtract the error at $\lceil a_n\rceil$ from every
score. With $\delta=\min(\eta/6,1/12)$ the remaining error is
$o(a_n/n)$ and $o(a_n^{1/2+\eta}/n)$. Twice the leading KL curve
is the squared-error leading curve with slope energy $J$.
The deterministic localization lemma for that curve applies directly.
This gives an outer band for each fixed $\eta$, without asserting
localization at $\eta=0$.
Build with <code>lake build RegularSecond.AIC.LogLocalize</code>.
No human has read this proof.

### 15.14 The realized likelihood share on the full menu in Lean

**Lean.** Assume iid data, <code>UnitDensity</code> and $f\ge c>0$
on $(0,1]$. Let $\hat m$ minimize classical AIC or either perfect
likelihood score and let $i$ minimize forward KL loss. Both searches
now use the entire integer menu
$$
 \mathcal M_n=\{m:n^{1/3}/\log n\le m\le n^{1/3}\log n\}.
$$
Take any deterministic reference $k_n$ eventually within $a_n^{3/4}$
of $a_n=(nJ/6)^{1/3}$, for example $\lceil a_n\rceil$.
[<code>LogScore.menu_cost</code>](../lean/RegularSecond/AIC/LogWinner.lean),
[<code>LogScore.menu_gain</code>](../lean/RegularSecond/AIC/LogWinner.lean)
and [<code>LogScore.menu_share</code>](../lean/RegularSecond/AIC/LogWinner.lean)
give
$$
 \frac{L_{\hat m}-L_{k_n}}{g_n}\xrightarrow{p}\frac12,\qquad
 \frac{L_{k_n}-L_i}{g_n}\xrightarrow{p}1,\qquad
 \frac{L_{k_n}-L_{\hat m}}{L_{k_n}-L_i}\xrightarrow{p}-\frac12.
$$
For each tolerance the bounds hold simultaneously for all ties
with probability tending to one, with positive denominator in the
last ratio. [<code>LogScore.menu_winners</code>](../lean/RegularSecond/AIC/LogWinner.lean)
shows that every real score on this menu has a minimizer for all
sufficiently large $n$.

The critical band gives attainable improvements by section 15.12.
For the upper bounds,
[<code>LogScore.winner_bound</code>](../lean/RegularSecond/AIC/LogWinner.lean)
uses section 15.13 to put the actual winners in a band of exponent
$p=3/4+\eta$. For each fixed tilt, choose $\eta>0$ small enough
that $\sqrt{4pD}$ is within tolerance of $\psi(t)$ before sending
$n$ to infinity. On this larger band $R_m^0$ can rise appreciably,
but $R_m^0-R_{k_n}^0$ is bounded below by $-o(g_n)$ by section 15.11.
This direction suffices for the two small tilts at the score winner.
At the hindsight winner, combine a large negative tilt with the
opposite sign at zero to cancel the score fluctuation. The same
lower bound on the risk difference controls the remaining term.

These are probability limits for realized losses on the menu.
Section 15.15 gives the expected losses over all positive counts.
Build with <code>lake build RegularSecond.AIC.LogWinner</code>.
No human has read this proof.

### 15.15 The expected likelihood cost over all counts in Lean

**Lean.** Assume iid data, <code>UnitDensity</code> and $f\ge c>0$
on $(0,1]$. Use $G_m$ of section 13 in the loss, and put
$R^*=\inf_{m\ge1}E L_m$ and $\Gamma=R^*-E\inf_{m\ge1}L_m$.
Take any sequence of almost sure minimizers $\hat m$ over **all positive
integers** with measurable selected loss.
[<code>LogScore.classical_cost</code>](../lean/RegularSecond/AIC/LogCosts.lean) for classical AIC
and [<code>LogScore.perfect_cost</code>](../lean/RegularSecond/AIC/LogCosts.lean) for either
training convention of the perfect correction give, for all large $n$,
integrability and $E L_{\hat m}>R^*$, and
$$
 \frac{E L_{\hat m}-R^*}{\Gamma}\longrightarrow\frac12,\qquad
 \frac{E L_{\hat m}}{E\inf_m L_m}\longrightarrow1 .
$$

**Lean.** With $a_n$ and $g_n$ of section 15.14,
[<code>LogScore.risk_level</code>](../lean/RegularSecond/AIC/LogCosts.lean) gives
$R^*=3a_n/(4n)+o(g_n)$, [<code>LogScore.gain_limit</code>](../lean/RegularSecond/AIC/LogCosts.lean)
gives $\Gamma/g_n\to1$, and
[<code>LogScore.likelihood_separated</code>](../lean/RegularSecond/AIC/LogCosts.lean) gives
$\Gamma>0$ eventually and $\Gamma=o(R^*-\Gamma)$.

**Lean.** [<code>LogScore.likelihood_winner</code>](../lean/RegularSecond/AIC/LogSelector.lean)
constructs a measurable rule that picks the least minimizing count
almost surely for all large $n$, for each of the three scores.
[<code>LogScore.likelihood_share</code>](../lean/RegularSecond/AIC/LogSelector.lean) states the
result as an expected hindsight share of $-1/2$ for any measurable rule.
[<code>LogScore.ramp_cost</code>](../lean/RegularSecond/AIC/LogSelector.lean) checks every
hypothesis for $f(x)=\tfrac12+x$ with $c=\tfrac12$, and
[<code>ramp_aic</code>](../lean/RegularSecond/AIC/Example.lean) writes the
result out for that density. The limit is slow: in a
[simulation](../entries/regular.md#aic-at-real-sample-sizes) for it the
cost is still 1.2 times $\Gamma$ at $n=10^5$.
There the loss of AIC divided by that of hindsight is 2.08, 1.64 and 1.43
at $n=10^3$, $10^4$ and $10^5$. The leading terms $R^*\approx3a_n/(4n)$ and
$\Gamma\approx g_n$ give 1.88, 1.65 and 1.46, and 1.32 at $n=10^6$.

**Lean.** For every $n\ge1$ almost every sample has an AIC minimizer
([<code>aic_exists</code>](../lean/SmallClaims/AicEmpty.lean)). For cross-validation
[<code>first_winner</code>](../lean/RegularSecond/AIC/Selector.lean) gives a measurable
rule that takes the smallest minimizer almost surely for all large $n$.

The proof has four steps. Let $s_n=n^{-2/3}$, the order of $R^*$, and let
$\chi_m=\sum_j(u_j-p_j)^2/p_j$.

1. *One event.* Off an event of probability $O(n^{-12})$, $\chi_m$ is
   within $C(g_n+\alpha_n m/n)$ of $m/n$ for all $m\le n^4$, where
   $\alpha_n\log n\to0$. The centered average of $\log(f/f_m)$ is at
   most $C(g_n+\alpha_n b_m)$, where $b_m=\int(f_m-f)^2$. Each count has
   its Bernstein bound ([<code>chi_control</code>](../lean/RegularSecond/AIC/LogChi.lean),
   [<code>slant_control</code>](../lean/RegularSecond/AIC/LogNoise.lean),
   [<code>calm_strong</code>](../lean/RegularSecond/AIC/LogCalm.lean)).
2. *Other counts.* On this event every loss outside the menu, and every
   score there after adding the common term $P_n\log f$, exceeds
   $As_n$ for any fixed $A$ and large $n$
   ([<code>away</code>](../lean/RegularSecond/AIC/LogDecide.lean)). For small $m$ the bias does
   this. For $m\log n\le c'n$ both divergences are close to $\chi_m/2$. Up to
   $n^2$ the training divergence is at most $\log(1+\chi_m)$ and the
   loss is at least $c''/\log n$. Beyond $n^2$ the penalty $m/n$ exceeds
   $\log m$, and the loss is at least $\log n-O(1)$. For the perfect
   correction, McDiarmid's inequality bounds the training contrast from
   below up to $n^2$ ([<code>swing</code>](../lean/RegularSecond/AIC/LogSwing.lean)). Beyond that
   the score exceeds $-P\log f$ by a positive constant.
3. *Domination.* On the menu all scores and losses follow the risk
   curve up to a constant times $g_n$ plus $\alpha_n$ times the curve. So $|L_{\hat m}-L_{k_n}|$ and
   $L_{k_n}-\inf_mL_m$ are at most $Cg_n$ on the event
   ([<code>near</code>](../lean/RegularSecond/AIC/LogFlat.lean)).
4. *Expectations.* Always $0\le L_m\le C+\log n$. With step 3 and the
   probability limits of section 15.14 this gives convergence of the means
   ([<code>mean_limit</code>](../lean/RegularSecond/AIC/LogCosts.lean)).

Build with <code>lake build RegularSecond.AIC.LogSelector</code>.
No human has read this proof.
