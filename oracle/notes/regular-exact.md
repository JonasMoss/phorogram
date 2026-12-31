# The hindsight number of bins can be found exactly

**Lean status.** Theorems [A](../lean/RegularSecond/Gap/Final.lean), [B and C](../lean/RegularSecond/Other/Recovery.lean) are verified with their rates. [Proposition D](../lean/RegularSecond/Noise/Share.lean) is also proved in Lean, including the fixed-lag rules of `RankingUnit` and biased cross-validation. [Theorem E](../lean/RegularSecond/Counter/Failure.lean) is proved in Lean for every fixed positive spline multiplier. The AI-written paper proofs have had a second AI reading and await human review. P1 to P8 are in [regular-second-order.md](regular-second-order.md), sections and formulas like (6) in [regular-ranking.md](regular-ranking.md). Cited and not proved here: KMT, Bernstein, Giné-Latała-Zinn, the chaos tail bound (Hanson-Wright), and from the notes P1, P4, P6, P7, (F1), (6), (14) and the proof of Lemma 1.

## 0. Setting and results

$\Omega=[0,1]$. $f\in H^1$ is a nonuniform density. (S) is $\omega(\delta)=O(\delta^{1/2})$ for the $L^2$ modulus of $f'$. $\hat f_m$ is the histogram with $m$ equal bins, $f_m$ the bin averages of $f$, $h=1/m$, $\xi=P_n-P$. $L(m)=\|\hat f_m-f\|^2$, $M=\mathbb EL$, $D_m=L(m)-M(m)$. $A=\int f'^2$, $m_0=(An/6)^{1/3}$, $k=m-m_0$, $h_0=1/m_0$,
$$V=\frac{2\|f\|^2m_0}{n^2}\asymp n^{-5/3},\qquad\gamma_n=\frac{\|f\|\sqrt{m_0\log m_0}}n=\sqrt{\tfrac V2\log m_0}.$$
$\tilde m$ minimizes $L$ over all $m\ge1$. The *gap* of $L$ is its second smallest value minus its smallest, with multiplicity. So gap $>0$ means that $\tilde m$ is unique. "Whp" means off an event of probability $O(n^{-C})$ for any $C$ fixed in advance. $\epsilon>0$ is arbitrary, constants depend on $f$.

*The rule.* $g$ is the least squares continuous linear spline with $K=\lceil c_1n^{1/4}\rceil$ equal cells from the same sample, $c_1>0$ fixed. $\hat m$ minimizes $\mathcal C(m)=\|\hat f_m-g\|^2$ over $n^{1/3}/\log n\le m\le n^{1/3}\log n$.

**Theorem A (gap).** Under (S), $P\big(\mathrm{gap}(L)\le\epsilon\sqrt V/\sqrt{\log n}\big)\le C\epsilon+Cn^{-1/7}$ for all $\epsilon>0$.

**Theorem B (exact choice).** Under (S) there is $c>0$ with $P(\hat m\ne\tilde m)\le Cn^{-c}$. 

**Theorem C (the other spline rule).** The same holds for the minimizer of $\|\hat f_m-\Pi\hat f_m\|^2$, $\Pi$ the projection on continuous linear splines with cells of length $\delta\asymp n^{-1/4+\alpha}$, $0<\alpha\le\frac1{200}$ fixed.

**Proposition D (share below one).** If a rule has share $\rho<1$, that is $(\inf M-L(\hat G))/\gamma_n\to\rho$ in probability, then under (S) $P(\hat G=\tilde m)\to0$. This covers every rule with finitely many fixed lags (Theorem 2 of the ranking note), so least squares and biased cross-validation, and the plug-in rule (share $0$).

**Theorem E ((S) is sharp for this rule).** For every $\beta<\frac12$ there are a density $f$ with $\omega(\delta)=O(\delta^\beta)$ and $n_j\to\infty$ along which $P(\hat m=\tilde m)\to0$ and $(L(\hat m)-\min L)/\gamma_n\to\infty$ in probability. The same happens for some $f$ with $\omega(\delta)=O(\delta^{1/2}\log\frac1\delta)$.

The labels (F1), (6) and (14), and "section 3" or "section 9" next to a statement not in this file, refer to the ranking note: section 3 there is its Lemma 1 on maxima, section 9 its Theorem 5. Formulas of this file are (1) to (5) and those with a prime.

## 1. Gaps of maxima of quadratic forms

**Lemma 1.** Let $w$ be standard normal in $\mathbb R^d$ and $X_i=\nu_i+w^\top B_iw-\mathrm{tr}B_i$, $1\le i\le N$, $N\ge2$, with $B_i$ symmetric and $\nu_i$ any real numbers. Let $c_0,c_2>0$ and assume
$$\mathrm{tr}B_i^2\le1,\qquad\|B_i\|_{op}\le q\le N^{-c_2},\qquad2\,\mathrm{tr}B_i^2-2\,\mathrm{tr}B_iB_j\ge c_0\quad(i\ne j).\tag{1}$$
Then the largest value exceeds the second largest by more than $\epsilon/\sqrt{\log N}$ except with probability at most $C\epsilon+CN^{-2}$, where $C$ depends only on $c_0,c_2$.

There is no condition on the means, and none on the correlations except that they stay away from one. The idea is to push $w$ along the flow of $B_i$. This raises $X_i$ faster than every other $X_j$. It costs a bounded factor in probability for a time $1/\sqrt{\log N}$.

*Proof.* We may take $N$ large, by the choice of $C$. Let $\lambda=\sqrt{\log N}$. Let $\mathcal H$ be the event that for all $i,j$
$$|w^\top B_iw-\mathrm{tr}B_i|\le C_1\lambda,\qquad|2w^\top B_jB_iw-2\mathrm{tr}B_jB_i|\le c_0/8 .$$
The first form has Hilbert-Schmidt norm at most $1$ and operator norm at most $q$. The second (symmetrized) has norms at most $2q$ and $2q^2$. The chaos tail $P(|w^\top Bw-\mathrm{tr}B|\ge t)\le2\exp(-c\min(t^2/\|B\|_{HS}^2,t/\|B\|_{op}))$ and a union bound give $P(\mathcal H^c)\le CN^{-2}$ for $C_1$ large. On $\mathcal H$ $|B_iw|^2\le2$, since $c_0\le4$ by (1) and Cauchy-Schwarz.

*The flow.* Put $\phi^i_s(w)=e^{sB_i}w$, $0\le s\le\tau:=1/\lambda$. Then
$$\frac d{ds}X_j(\phi^i_s(w))=2\,\phi^{i}_s(w)^\top B_jB_i\,\phi^i_s(w).$$
Let $w\in\mathcal H$. We have $\phi^i_s(w)-w=E B_iw$, where $E=\int_0^se^{rB_i}dr$ commutes with $B_i$ and $\|E\|\le2$. So $|B_j(\phi^i_s(w)-w)|\le2q|B_iw|\le4q$ for every $j$. Hence the derivative differs from its value at $s=0$ by at most $Cq\le c_0/8$. By the definition of $\mathcal H$ it is within $c_0/4$ of $2\mathrm{tr}B_jB_i$. With (1),
$$\frac d{ds}\big[X_i-X_j\big](\phi^i_s(w))\ge\frac{c_0}2,\qquad\frac d{ds}X_i(\phi^i_s(w))\le C,\qquad w\in\mathcal H,\ s\le\tau,\ j\ne i.\tag{2}$$

*The density.* For a Borel set $E$, the change of variables $w\mapsto e^{sB_i}w$ gives
$$P(\phi^i_s(E))=\mathbb E\Big[1_E\exp\Big(-\tfrac12|\phi^i_s(w)|^2+\tfrac12|w|^2+s\,\mathrm{tr}B_i\Big)\Big]=\mathbb E\Big[1_E\exp\Big(-\int_0^s(X_i-\nu_i)(\phi^i_r(w))dr\Big)\Big],$$
because $\frac d{dr}\frac12|\phi_r|^2=\phi_r^\top B_i\phi_r$. If $E\subset\mathcal H$, then $X_i-\nu_i\le C\lambda$ along the path by (2), and $s\lambda\le1$. So
$$P(\phi^i_s(E))\ge c\,P(E),\qquad E\subset\mathcal H,\ 0\le s\le\tau.\tag{3}$$

*Conclusion.* Let $\theta=\epsilon/\lambda$, $G_i=X_i-\max_{j\ne i}X_j$, and $E_i=\mathcal H\cap\{0\le G_i\le\theta\}$. Let $\mathcal A_i=\{G_i>0\}$. The $\mathcal A_i$ are disjoint. By (2), for $w\in E_i$ and $0<s\le\tau$ we have $G_i(\phi^i_s(w))\ge G_i(w)+\frac{c_0}2s>0$. So $\phi^i_s(E_i)\subset\mathcal A_i$. By (3) and Fubini
$$c\,\tau P(E_i)\le\int_0^\tau P(\phi^i_s(E_i))ds=\mathbb E\Big[1_{\mathcal A_i}\,\mathrm{Leb}\{s\in(0,\tau]:\phi^i_{-s}(w)\in E_i\}\Big].$$
Fix $w$ and let $s_1<s_2$ be in the last set. Then $w'=\phi^i_{-s_2}(w)\in E_i$ and $\phi^i_{-s_1}(w)=\phi^i_{s_2-s_1}(w')\in E_i$. By (2) $\theta\ge G_i(\phi^i_{-s_1}(w))\ge\frac{c_0}2(s_2-s_1)$. So the set has length at most $2\theta/c_0$, and $P(E_i)\le C\frac\theta\tau P(\mathcal A_i)=C\epsilon P(\mathcal A_i)$. If the gap is at most $\theta$, then $\mathcal H^c$ or some $E_i$ occurs. Sum over $i$ and use $\sum P(\mathcal A_i)\le1$. $\square$

*Proved in Lean* ([gap_forms](../lean/RegularSecond/Gap/Main.lean), [gap_unit](../lean/RegularSecond/Gap/Final.lean)), with simplifications:
- **Theorem A holds in $H^1$ alone.** [Gap.second_rate_of_lt](../lean/RegularSecond/Gap/Final.lean) gives $C_p(\epsilon+n^{-p})$ for each fixed $0<p<1/6$, uniformly for $\epsilon\ge0$. The normalization differs by a fixed factor $\sqrt{2}\|f\|_2$. A window $|m-m_0|\le\kappa m_0$ with a small fixed $\kappa$ is enough. So the gap statement holds for every nonuniform $f\in H^1[0,1]$.
- *Discrete times in place of Fubini.* With $\Delta=4\theta/c_0$ the sets $\phi^i_{k\Delta}(E_i)$, $1\le k\le c\,\epsilon^{-1}$, are disjoint, since the lead of $i$ grows by at least $2\theta$ in each step. All lie in $\mathcal A_i$, and each keeps a fixed share of $P(E_i)$.
- *A weaker condition.* $q\log N\le c_0/400$ is enough in place of $q\le N^{-c_2}$.
- *An explicit $c_*$ in 2.3*, from a lower bound for $f$ on one interval, without the Riemann-Lebesgue lemma.

## 2. Proof of Theorem A

Fix $\eta=\frac1{100}$ and $\mathcal W=\{m:|k|\le m_0^{3/4+\eta}\}$.

**2.1. Localization.** *Let $m_1$ be the integer nearest to $m_0$. Whp $L(m)\ge L(m_1)+\gamma_n$ for all $m\notin\mathcal W$.*
- $|k|\le m_0/2$. By P1 and (S) $M(m)-M(m_1)\ge c\frac{k^2}{m_0n}-Cn^{-5/6}$. By P2 and the chaos tail $|D_m|\le C\gamma_n$ for all these $m$ whp. For $|k|>m_0^{3/4+\eta}$ the first term is at least $cm_0^{1/2+2\eta}/n$, which is larger than any multiple of $\gamma_n$.
- Other $m\le n^{1/3}\log n$. By P4 $M(m)\ge(1+c)M(m_1)$ and $|D_m|\le C(\sqrt{m\log n}+\log n)/n=o(M(m))$ whp. And $M(m_1)\asymp n^{-2/3}\gg\gamma_n$.
- $n^{1/3}\log n<m\le C'n$. Group consecutive bins into $J\asymp n^{1/3}\log n$ blocks of at least $\lfloor m/J\rfloor$ and at most $2m/J$ bins. By Cauchy-Schwarz in each block $L(m)\ge m\sum_b\xi(b)^2\ge\frac J2\sum_{\rm blocks}\xi(\text{block})^2$. The mean of the right side is at least $cJ/n$, and its deviation is $O(\sqrt{J\log n}/n)$ whp as in P2 (the blocks have length $O(1/J)$). A union over the $O(n)$ values of $m$ is harmless. So $L(m)\ge cn^{-2/3}\log n$.
- $m>C'n$. $\|\hat f_m\|^2=m\sum\hat p_i^2\ge m/n$, so $L(m)\ge(\sqrt{m/n}-\|f\|)^2\ge1$. $\square$

**2.2. Gaussian version.** By KMT there is a Brownian bridge $\mathcal B$ with $\sup|n(F_n-F)-\sqrt n\mathcal B(F)|\le C\log n$ whp. Let $\beta_b$ be the increment of $\mathcal B(F)$ over bin $b$, and
$$L^G(m)=\|f-f_m\|^2+\frac mn\sum_b\beta_b^2 .$$
Whp $|n\xi(b)|$ and $\sqrt n|\beta_b|$ are at most $C\sqrt{nh\log n}$. So for $m\in\mathcal W$
$$|L(m)-L^G(m)|\le\frac m{n^2}\cdot m\cdot C\log n\cdot\sqrt{nh\log n}\le C\frac{\log^{3/2}n}n.\tag{4}$$
$\mathbb EL^G=M$. Take the common refinement of the grids in $\mathcal W$, with cells of probability $q_c>0$. Then $\beta_c=\sqrt{q_c}\,(Pw)_c$, where $w$ is a standard normal vector, $a=(\sqrt{q_c})_c$ is a unit vector and $P=I-aa^\top$. So $L^G(m)=M(m)+w^\top A_mw-\mathrm{tr}A_m$ with
$$A_m=PS_mP,\qquad S_m=\frac mn\sum_bs_bs_b^\top,\qquad(s_b)_c=\sqrt{q_c}1\{c\subset b\}.$$
The vectors $s_b$ are orthogonal with $|s_b|^2=P(b)$. So $\|A_m\|_{op}\le\frac mn\max_bP(b)\le\|f\|_\infty/n$. Next,
$$\mathrm{tr}A_mA_{m'}=\mathrm{tr}S_mS_{m'}-2a^\top S_mS_{m'}a+(a^\top S_ma)(a^\top S_{m'}a)=\frac{mm'}{n^2}\sum_{b,b'}P(b\cap b')^2+O(n^{-2}).\tag{5}$$

**2.3. Different grids are not too close.** Let $c_*=\inf_{k\ge1}\int_0^1f^2(x)\,\|kx\|\,dx$, with $\|\cdot\|$ the distance to the nearest integer. Each term is positive. By Riemann-Lebesgue the terms tend to $\frac14\|f\|^2$. So $c_*>0$. This needs only $0\ne f\in L^2$.

*Claim.* Uniformly over $m\ne m'$ in $\mathcal W$, $2\mathrm{tr}A_m^2-2\mathrm{tr}A_mA_{m'}\ge\frac{2m_0}{n^2}(c_*-o(1))$.

Let $\kappa=m'-m$, and let $b(x)=[\frac im,\frac{i+1}m)$, $b'(x)=[\frac j{m'},\frac{j+1}{m'})$ be the bins that contain $x$. Since $|f(x)-f(y)|\le\|f'\||x-y|^{1/2}$, $P(b\cap b')=f(x)|b\cap b'|+O(h^{3/2})$ for $x\in b\cap b'$. Hence
$$\sum_{b,b'}P(b\cap b')^2=\int f(x)P(b(x)\cap b'(x))dx=\int f^2|b(x)\cap b'(x)|dx+O(h^{3/2}).$$
The interval $b\setminus b'$ contains a piece of length $(\frac j{m'}-\frac im)^+$ and, if $b$ ends after $b'$, one of length $(\frac{i+1}m-\frac{j+1}{m'})^+$. So $h-|b\cap b'|\ge|\frac j{m'}-\frac im|-|\frac1m-\frac1{m'}|$. Write $mx=i+\varphi$, $m'x=j+\varphi'$. Then $m(\frac j{m'}-\frac im)=\varphi-\varphi'+O(|\kappa|/m)$ and $\varphi'-\varphi\equiv\kappa x$ mod $1$. Therefore
$$1-m|b(x)\cap b'(x)|\ge\|\kappa x\|-C|\kappa|/m .$$
As $mm'=m^2(1+O(|\kappa|/m))$, (5) gives
$$\mathrm{tr}A_m^2-\mathrm{tr}A_mA_{m'}\ge\frac m{n^2}\Big[\int f^2\|\kappa x\|dx-C\frac{|\kappa|}m-Cm^{-1/2}\Big],$$
and $|\kappa|/m\le Cm_0^{-1/4+\eta}$. $\square$

**2.4. End.** Apply Lemma 1 to $X_m=-L^G(m)/\sqrt V$, $m\in\mathcal W$, so $B_m=-A_m/\sqrt V$. By (5) with $m=m'$, $\mathrm{tr}B_m^2\to\frac12$. The operator norms are $O(m_0^{-1/2})$ and $N=|\mathcal W|\asymp m_0^{3/4+\eta}$, so $c_2=\frac12$ will do. By 2.3 the last condition in (1) holds with $c_0=c_*/(2\|f\|^2)$. So the gap of $L^G$ on $\mathcal W$ is at least $\epsilon\sqrt V/\sqrt{\log N}$ except with probability $C\epsilon+CN^{-2}$. By (4) the gap of $L$ on $\mathcal W$ is smaller by at most $Cn^{-1}\log^{3/2}n\le Cn^{-1/6}\log^2n\cdot\sqrt V/\sqrt{\log n}$. By 2.1 grids outside $\mathcal W$ are at least $\gamma_n$ above $\min L$. Replace $\epsilon$ by $\epsilon+Cn^{-1/6}\log^2n$. $\square$

## 3. Error of the criterion

Let $\Pi$ be the $L^2$ projection on the spline space, $\delta=1/K$, $\phi_l$ an orthonormal basis, $\psi_l=\phi_l-(\phi_l)_m$. Then $g=\Pi f+\sum_l\xi(\phi_l)\phi_l$. Let $e_0=\Pi f-f$. As $\langle\hat f_m,F\rangle=\langle\hat f_m,F_m\rangle$, one finds as in P7, with $c_n$ free of $m$,
$$\mathcal C(m)=L(m)+c_n+2a(m)+2\xi\big(\Pi(f-f_m)\big)+2\xi\big(e_0-(e_0)_m\big)+2T_m,\tag{6'}$$
$$a(m)=\langle f-f_m,e_0-(e_0)_m\rangle,\qquad T_m=\sum_l\xi(\phi_l)\xi(\psi_l).$$
Indeed $L-\mathcal C=2\langle\hat f_m,g-f\rangle+$const, and with $e=g-f$, $\langle\hat f_m,e\rangle=\langle f,e\rangle-\langle f-f_m,e-e_m\rangle+\xi(e)-\xi(e-e_m)$. Then insert $e=e_0+\sum\xi(\phi_l)\phi_l$, and use $\langle f-f_m,\phi_l-(\phi_l)_m\rangle=\langle f-f_m,\phi_l\rangle$.

**3.1. Random part.** *For every $f\in H^1$, whp for all $m\asymp m_0$,*
$$|\xi(\Pi(f-f_m))|+|\xi(e_0-(e_0)_m)|+|T_m-\mathbb ET_m|+|\mathbb ET_m|\le C\sqrt{\log n}\,\big(n^{-11/12}+n^{-5/6}\|e_0'\|\big).$$
*On the whole menu the sum is $o(h^2+\frac1{nh})$ whp.*

*First term.* $\langle f-f_m,\phi\rangle=\langle f-f_m,\phi-\phi_m\rangle$, so by Poincaré and (14) $\|\Pi(f-f_m)\|\le Ch\cdot\frac h\delta$. The sup norm is at most $C\delta^{-1/2}$ times that. Bernstein gives $n^{-1/2}\sqrt{\log n}\,h^2/\delta=O(n^{-11/12}\sqrt{\log n})$.

*Second term.* The norm is at most $h\|e_0'\|$ and the sup norm at most $h^{1/2}\|e_0'\|$. Use Bernstein.

*Third and fourth term.* $T_m=n^{-2}\sum_{i,i'}\kappa(X_i,X_{i'})$ with $\kappa(x,y)=\sum_l\phi_l^\circ(x)\psi^\circ_l(y)$ and $F^\circ=F-PF$. By (14) and duality $\sum_l\phi_l(x)^2\le\frac C\delta$ and $\sum_l\psi_l(x)^2\le\frac{Ch^2}{\delta^3}$. The kernel $\sum\phi_l(x)\psi_l(y)$ is $k(x,\cdot)-k(x,\cdot)_m$ for the kernel $k$ of $\Pi$. So $\kappa$ has the following norms, and centering and the weight $f\le\|f\|_\infty$ change constants only:
- sup norm $O(h\delta^{-2})$,
- Hilbert-Schmidt norm and both row norms $O(h\delta^{-3/2})$,
- operator norm $O(h/\delta)$.

The terms $i\ne i'$ form a degenerate U-statistic. By Giné-Latała-Zinn at level $u=C\log n$, whp for all $m$, it is at most
$$C\Big[\frac h{\delta^{3/2}}\frac{\sqrt u}n+\frac h\delta\frac un+\frac h{\delta^{3/2}}\frac{u^{3/2}}{n^{3/2}}+\frac h{\delta^2}\frac{u^2}{n^2}\Big]\le Cn^{-23/24}\sqrt{\log n}\quad(m\asymp m_0).$$
The diagonal is $n^{-2}\sum_i\kappa(X_i,X_i)$ with $|\kappa(x,x)|\le Ch\delta^{-2}$. Its fluctuation is $O(n^{-3/2}h\delta^{-2}\sqrt{\log n})=O(n^{-4/3}\sqrt{\log n})$. Its mean is
$$\mathbb ET_m=\frac1n\Big[\sum_l\langle f\phi_l,\psi_l\rangle-\sum_lP\phi_l\,P\psi_l\Big].$$
Here the crude bound $\frac1n\cdot\frac h{\delta^2}\asymp n^{-5/6}$ is improved by using that $f$ is smooth. As $\psi_l$ has bin means $0$, $\langle f\phi_l,\psi_l\rangle=\langle f\phi_l-(f\phi_l)_m,\psi_l\rangle$. Now $\|(f\phi_l)'\|\le\|f\|_\infty\|\phi_l'\|+\|f'\|\|\phi_l\|_\infty\le C/\delta$. So each of the $K+1$ terms is at most $C(h/\delta)^2$, and the first sum is $O(h^2\delta^{-3})=O(n^{1/12})$. The second sum is $\langle f-f_m,\Pi f-(\Pi f)_m\rangle=O(h^2)$. So $|\mathbb ET_m|\le Cn^{-11/12}$.

*On the menu* compare each bound with $h^2$, $\frac1{nh}$ or $\sqrt{h/n}\le h^2+\frac1{nh}$. The ratios are at most $n^{-1/8}$ up to logarithms, except for the second term, whose ratio is $O(\|e_0'\|\sqrt{h\log n})$. $\square$

**3.2. Deterministic part under (S).** Let $u=f'$, $v=e_0'$. By section 9, $\|v\|\le C\omega(\delta)\le Cn^{-1/8}$. Let $u^\circ=u-u_m$, $v^\circ=v-v_m$, so $\|u^\circ\|\le C\omega(h)\le Ch^{1/2}$.

For functions $U,W$ on a bin with slopes $u,v$, in the local coordinate $s\in[0,h]$,
$$\int(U-\bar U)(W-\bar W)=\iint u(s)v(t)G(s,t)\,ds\,dt,\qquad G(s,t)=\min(s,t)-\frac{st}h .$$
Also $\int_0^hG(s,t)ds=\frac{t(h-t)}2$, $\iint G=\frac{h^3}{12}$ and $\|G\|_{op}\le h^2$. Sum over the bins and call the bilinear form $\mathsf B(u,v)=a(m)$. Let $\mathsf b(s)=\frac12\{s\}(1-\{s\})-\frac1{12}$, a function of period $1$ and mean $0$ with $|\mathsf b|\le1$. Then
$$a(m)=\frac{h^2}{12}\langle u_m,v_m\rangle+\mathsf B(u_m,v^\circ)+\mathsf B(u^\circ,v_m)+\mathsf B(u^\circ,v^\circ),\qquad\mathsf B(u_m,v^\circ)=h^2\int u_mv^\circ\,\mathsf b(mt)dt .$$
- $\langle u_m,v_m\rangle=\langle u,v\rangle-\langle u^\circ,v^\circ\rangle$.
- $\int u_mv_m\mathsf b(mt)dt=0$, since $\mathsf b(mt)$ has mean $0$ on bins. So $\int u_mv^\circ\mathsf b(mt)=\int u_mv\,\mathsf b(mt)=\int uv\,\mathsf b(mt)-\int u^\circ v\,\mathsf b(mt)$.

Every term with $u^\circ$ is at most $Ch^2\|u^\circ\|\|v\|\le Ch^{5/2}n^{-1/8}$. Hence
$$a(m)=\frac{h^2}{12}\langle f',e_0'\rangle+h^2J(m)+O(n^{-23/24}),\qquad J(m)=\int_0^1f'e_0'\,\mathsf b(mt)\,dt .\tag{7'}$$

**3.3. Almost orthogonality.** *There is a deterministic $\mathcal J\subset\mathcal W$ with $|\mathcal J|\le Cn^{1/6}\log^2n$ and $|J(m)|\le Cn^{-5/24}$ for $m\in\mathcal W\setminus\mathcal J$.*

Let $u_*$ be the cell means of $f'$ on the $K$ knot cells. Then $\|u-u_*\|\le C\omega(\delta)$, so $|\int(u-u_*)v\,\mathsf b(mt)|\le C\omega(\delta)^2=O(n^{-1/4})$. By (F1) $\|u_*\|_\infty\le C\log n$. Put $\psi=u_*v$, so $\|\psi\|^2\le Cn^{-1/4}\log^2n$, and $J_*(m)=\int\psi\,\mathsf b(mt)dt$. With $\mathsf b(s)=-\frac1{4\pi^2}\sum_{j\ne0}j^{-2}e^{2\pi ijs}$, Cauchy-Schwarz, and Bessel's inequality for each fixed $j$ (the frequencies $jm$ are distinct integers),
$$\sum_{m\ge1}|J_*(m)|^2\le C\sum_{j\ne0}\frac1{j^2}\sum_{m\ge1}\Big|\int_0^1\psi(t)e^{2\pi ijmt}dt\Big|^2\le C\|\psi\|^2\le Cn^{-1/4}\log^2n.$$
So $|J_*(m)|>n^{-5/24}$ for at most $Cn^{5/12-1/4}\log^2n$ integers $m$. $\square$

**3.4. Summary under (S).** Let $c_n'=c_n+\frac{h_0^2}6\langle f',e_0'\rangle$. This is free of $m$, and $|\langle f',e_0'\rangle|\,|h^2-h_0^2|\le Cn^{-1/8}|k|/n$. On $\mathcal W$ this is $O(n^{-7/8+\eta/3})$. So whp
$$|\mathcal C(m)-L(m)-c_n'|\le Cn^{-7/8+\eta}\quad\text{for all }m\in\mathcal W\setminus\mathcal J,\tag{8'}$$
$$|\mathcal C(m)-L(m)-c_n'|\le Cn^{-9/8}|k|+Cn^{-5/6}\quad\text{for all }|k|\le m_0/2.\tag{9'}$$
For (9') use $|\mathsf B(u_m,v^\circ)|\le Ch^2\|v^\circ\|$ in place of 3.3. Section 9 shows $\|v^\circ\|\le Ch^{1/2}$, because a bin holds at most one knot and the squared jumps of $(\Pi f)'$ have bounded sum.

On the menu $|\mathcal C-L-c_n'|=o(M(m)+M(m_1))$ whp, by 3.1 and $|a(m)|\le Ch^2\|v\|$.

## 4. Proof of Theorem B

**4.1. $\hat m\in\mathcal W$ whp.** For $|k|\le m_0/2$ outside $\mathcal W$, 2.1 and (9') give
$$\mathcal C(m)-\mathcal C(m_1)\ge c\frac{k^2}{m_0n}-Cn^{-9/8}|k|-C\gamma_n>0,$$
since $|k|\ge m_0^{3/4+\eta}\gg m_0n^{-1/8}$. For the rest of the menu $L(m)\ge(1+c)M(m_1)$ and $L(m)\ge cM(m)$ whp by 2.1, while $L(m_1)=(1+o(1))M(m_1)$. The error $o(M(m)+M(m_1))$ does not change the order.

**4.2. Neither minimizer lies in $\mathcal J$.** *$P\big(\min_{\mathcal J}L\le\min_{\mathcal W}L+c\gamma_n\big)\le Cn^{-c}$ for some $c>0$.*

Let $\tilde D_m=D_m-\bar D$ with $\bar D$ the average of $D$ over $\mathcal W$. By (4) we may use the Gaussian versions. By (6), uniformly on $\mathcal W$, $\mathrm{Var}\tilde D_m=\frac V3(1+o(1))$, and there is $T_n=n^{o(1)}$ with $\mathrm{Cov}(\tilde D_m,\tilde D_{m'})=o(V)$ if $|m-m'|\ge T_n$. (Bridge and Brownian motion differ here by $O(n^{-2})$, see (5).) The operator norms are $O(1/n)$. Recall $\gamma_n=\sqrt{V/3}\sqrt{2\cdot\frac34\log m_0}$. Let $\zeta=\frac1{20}$.

- *Upper.* By 3.3 $|\mathcal J|\le m_0^{1/2+\eta}$ for large $n$. By the first step of the proof of Lemma 1 of the ranking note, $P(-\tilde D_m\ge x)\le\exp(-\frac{3x^2}{2V}(1-o(1)))$ for $x\asymp\gamma_n$. For $x=(\sqrt{2/3}+\zeta)\gamma_n$ the exponent is $\frac34(\sqrt{2/3}+\zeta)^2\log m_0>0.56\log m_0$, while $\frac12+\eta=0.51$. So $\max_{\mathcal J}(-\tilde D)\le(\sqrt{2/3}+\zeta)\gamma_n$ off an event of probability $O(n^{-c})$.
- *Lower.* Let $S=\{m_1+T_ni\}$ within $m_0^{3/4-\eta'}$ of $m_0$, and $N=|S|=m_0^{3/4-\eta'-o(1)}$. The proof of Lemma 1 of the ranking note shows more than its statement: it gives a $3$-Lipschitz function $F'$ of $w$ which equals the normalized maximum off an event of probability $O(N^{-C})$, whose median is at least $(1-\epsilon'-o(1))\sqrt{2\log N}$ for each fixed $\epsilon'>0$, and $P(F'\le\mathrm{med}-y)\le e^{-y^2/18}$. With $y=\epsilon'\sqrt{\log N}$ the failure probability is $N^{-\epsilon'^2/18}$. For $\eta',\epsilon'$ small, $\max_S(-\tilde D)\ge(1-\zeta)\gamma_n$ off an event of probability $O(n^{-c})$.

On $S$ $M(m)\le\inf M+o(\gamma_n)$ by P1. As $L=M+\tilde D+\bar D$ and $\bar D$ is common to all grids, off these events
$$\min_{\mathcal J}L-\min_{\mathcal W}L\ge\big[(1-\zeta)-(\sqrt{2/3}+\zeta)-o(1)\big]\gamma_n\ge0.08\,\gamma_n .\qquad\square$$

By 2.1 $\tilde m\in\mathcal W$, so $\tilde m\notin\mathcal J$. By (9') on $\mathcal W$ and $\mathcal C(\hat m)\le\mathcal C(\tilde m)$, $L(\hat m)\le L(\tilde m)+Cn^{-5/6}$, since $n^{-9/8}|k|\le n^{-5/6}$ there. This is $\min_{\mathcal W}L+o(\gamma_n)$. So $\hat m\notin\mathcal J$.

**4.3. End.** Off events of probability $O(n^{-c})$ both $\hat m$ and $\tilde m$ lie in $\mathcal W\setminus\mathcal J$. By (8') $L(\hat m)-L(\tilde m)\le Cn^{-7/8+\eta}$. If $\hat m\ne\tilde m$, the gap of $L$ is at most $Cn^{-7/8+\eta}\le\epsilon_n\sqrt V/\sqrt{\log n}$ with $\epsilon_n=n^{-1/24+2\eta}$ for large $n$. By Theorem A this has probability $O(n^{-1/24+2\eta})$, and $\frac1{24}>\frac2{100}$. $\square$

*Remark.* The bounds do not use that $\mathcal C$ is a distance. Any criterion with an error $O(n^{-5/6})$ on $\mathcal W$, up to a term free of $m$, and $O(n^{-5/6-c})$ off $m_0^{\theta}$ deterministic grids, $\theta<\frac34$, finds $\tilde m$ in the same way.

*The [Lean proof](../lean/RegularSecond/Spline/Main.lean) of Theorem B is simpler in these places.*
- *No Giné-Latała-Zinn.* A fourth moment of the degenerate pair sum, found by adding one observation at a time, and a union bound over the menu give a random error of at most $n^{-5/6-1/100}$.
- *Error of the pilot in one piece.* It works with $g-f$ directly and does not split it into bias and noise.
- *Exceptional grids.* Bessel's inequality is used with cell means on about $n^{31/300}$ auxiliary cells. This gives at most $m_0^{13/20}$ exceptional grids. Any exponent below $\frac34$ would do.
- *Section 4.2 needs no new Gaussian argument.* The upper bound for the noise over a set of grids, from the proof of the [formula](regular-formula.md), applied to the exceptional set gives $\sqrt{\frac43\cdot\frac{13}{20}}<0.95$, while the least loss is $(1-o(1))\gamma_n$ below $\inf M$.

## 5. Proofs of Theorem C and Proposition D

*Theorem C.* By section 9 the criterion minus $L(m)$ is a constant plus
$$2a(m)-\|\Pi(f_m-f)\|^2+2\xi\big((f_m-\Pi f_m)_m\big)-\|\Pi(\hat f_m-f_m)\|^2,$$
with the same $a(m)$. The bounds there hold for this $\delta$. For $m\asymp m_0$ the second term is $O(h^4\delta^{-2})=O(n^{-5/6-2\alpha})$. The third is $O(\sqrt{\log n/n}\,(\delta^{3/2}+h^2/\delta))=O(n^{-7/8+3\alpha/2}\sqrt{\log n})$. The last has fluctuation $O(n^{-1}\delta^{-1/2}\sqrt{\log n})$, and its mean is free of $m$ up to $O(\frac h{n\delta^2}+\frac1n)=O(n^{-5/6-2\alpha})$. On the menu all are $o(M)$. In 3.2 and 3.3 now $\omega(\delta)^2=O(n^{-1/4+\alpha})$. This gives $|\mathcal J|\le Cn^{1/6+\alpha}\log^2n\le m_0^{0.52}$ for large $n$, and $0.52<0.56$ in 4.2. The term with $h^2-h_0^2$ is $O(n^{-7/8+\alpha/2+\eta/3})$. So the errors are $O(n^{-5/6-2\alpha})$ off $\mathcal J$ and $O(n^{-5/6})$ on $\mathcal W$. Section 4 applies with $\epsilon_n=n^{-\alpha}$. $\square$

**Lean proof of Theorem C.** By [orthogonality](../lean/RegularSecond/Other/Bias.lean) the difference between the two scores in absolute value is $\|g-\Pi\hat f_m\|^2$. [The correction bound](../lean/RegularSecond/Other/Main.lean) controls this by $n^{-5/6-\alpha}$ over the entire menu except on an event of polynomially small probability. At this same resolution [the plain score and loss](../lean/RegularSecond/Other/Recovery.lean) separate the winner from every competitor by more than $n^{-5/6-\alpha/2}$ with a polynomial failure bound. Twice the correction fits within this margin. Consequently both minimizers are unique and coincide with the best loss over all positive integers with probability at least $1-n^{-c}$ for some $c>0$ and all large $n$.

At $\delta\asymp n^{-1/4}$ the two terms $O(n^{-5/6-2\alpha})$ are only bounded by $O(n^{-5/6})$. That case is not proved.

*Proposition D.* By Theorem 1.2 of the second-order note $(\inf M-L(\tilde m))/\gamma_n\to1$ in probability. So $(L(\hat G)-L(\tilde m))/\gamma_n\to1-\rho>0$ in probability, and $P(\hat G=\tilde m)\le P(L(\hat G)=L(\tilde m))\to0$. For fixed weights $\rho<1$ by Theorem 3(b) of the ranking note. $\square$

## 6. Proof of Theorem E

**Lean proof.** [Counter.spline_sharp](../lean/RegularSecond/Counter/Failure.lean) uses one density for every $0<\beta<1/2$ once the multiplier is fixed. Its derivative has the logarithmic modulus in Theorem E. At the chosen sample sizes the unique deterministic optimum is also the unique hindsight optimum with probability tending to one. Yet for every fixed $M\ge0$ the probability that even one score minimizer has loss within $M\gamma_n$ of the hindsight minimum tends to zero. The proof combines [risk separation](../lean/RegularSecond/Counter/Sep.lean), [a competitor with lower noise](../lean/RegularSecond/Counter/Random.lean) and [control of the spline error](../lean/RegularSecond/Counter/Noise.lean).

We use the density of P6 with faster growth of the frequencies. Let
$$f(x)=1+(x-\tfrac12)+\sum_jw_j,\quad w_j=\gamma_j\frac{\sin2\pi N_jx}{2\pi N_j},\quad N_{j+1}\ge N_j^{j+2},\quad\gamma_j=N_j^{-\beta}\ (0<\beta<\tfrac12)\ \text{or}\ \gamma_j=N_j^{-1/2}\log N_j,$$
with $N_1$ large, so that $f>0$ and $\sup\gamma_i<1$. (If the claim holds for some $\beta>0$ it holds for all smaller ones.) $\omega(t)\le C\sum_i\gamma_i\min(1,N_it)$, which is $O(t^\beta)$, or $O(t^{1/2}\log\frac1t)$. Fix $j$, write $N=N_j$, $w=w_j$, $F_0=1+(x-\frac12)+\sum_{i<j}w_i$, $\tau=\sum_{i>j}w_i$. As in P6 take $n=n_j$ with $N^3=\frac n6\|F_0'\|^2$ (up to rounding $n$, which moves $m_0$ by $O(N^{-2})$). P6 shows for this $f$, with only $\gamma_jN_j^{1/2}/\sqrt{\log N_j}\to\infty$ needed,
$$M(m)-M(N)\ge c\gamma_jN^{-2}\quad\text{for all }m\ne N,\qquad\gamma_jN^{-2}\gg\gamma_n.\tag{10'}$$

*The criterion does not see the dip at $N$.* Let $E(F,G)=\langle F-F_m,G-G_m\rangle$, so $|E(F,G)|\le h^2\|F'\|\|G'\|$. The deterministic part of $\mathcal C$ is, up to constants and $O(\frac1n)$, $M+2a$, that is
$$Q(m)=\frac mn+E(f,f)+2E(f,\Pi f-f)=\frac mn+E(\Pi f,\Pi f)-E(f-\Pi f,f-\Pi f).$$
Let $m=N+k$, $0\le k\le N^{3/4}$. *Claim:* $Q(m)=\frac mn+\frac{h^2}{12}\|F_0'\|^2+O(N^{-5/2})$. The inputs are:
- $\|F_0''\|\le CN_{j-1}=N^{o(1)}$, so $\|(F_0-\Pi F_0)'\|\le C\delta\|F_0''\|=N^{-3/4+o(1)}$, and $E(F_0,F_0)=\frac{h^2}{12}\|F_0'\|^2+O(h^3\|F_0''\|)$ by P1.
- With $\beta'=\min(\beta,\frac14)$ we have $\gamma_i\le CN_i^{-\beta'}$, so $\|\tau'\|\le CN_{j+1}^{-\beta'}\le CN^{-(j+2)\beta'}\le N^{-1}$ for large $j$, and $\|(\Pi\tau)'\|\le C\|\tau'\|$.
- Integrate by parts with the antiderivative $-\gamma_j\cos(2\pi Nx)/(4\pi^2N^2)$ of $w$. For a spline $\phi$, $|\langle\phi,w\rangle|\le C\gamma_jN^{-2}(\|\phi'\|_1+\|\phi\|_\infty)\le C\gamma_jKN^{-2}\|\phi\|$. So $\|\Pi w\|\le C\gamma_jKN^{-2}$ and $\|(\Pi w)'\|\le C\gamma_jK^2N^{-2}\le C\gamma_jN^{-1/2}$, since $K\asymp N^{3/4}$.
- $E(w,w)=\|w\|^2-\|w_m\|^2$. The bin averages of $w$ are $\frac{\gamma_j}{2\pi N}\frac{\sin(\pi N/m)}{\pi N/m}\sin(2\pi Nc)$ at the bin centers $c$, and $|\sin(\pi N/m)|\le\pi k/m$. So $\|w_m\|^2\le C\gamma_j^2N^{-2}(k/N)^2\le CN^{-5/2}$. The number $\|w\|^2$ is free of $m$ and goes into the constant.

Expand $E(\Pi f,\Pi f)$ with $\Pi f=\Pi F_0+\Pi w+\Pi\tau$: it is $\frac{h^2}{12}\|F_0'\|^2+O(N^{-2}(N^{-3/4+o(1)}+N^{-1/2}+N^{-1}))$. Expand $E(f-\Pi f,f-\Pi f)$ with $f-\Pi f=(F_0-\Pi F_0)+(w-\Pi w)+(\tau-\Pi\tau)$: it is $E(w,w)+O(N^{-5/2})$. This proves the claim. The sum $\frac mn+\frac{h^2}{12}\|F_0'\|^2$ is least at $m=N$ and grows by $O(\frac{k^2}{Nn})$. So
$$Q(N+k)-Q(N)=O(N^{-5/2})=o(\gamma_n),\qquad0\le k\le N^{3/4}.$$

*The rule misses $N$.* By 3.1, which needs only $f\in H^1$, and $\|e_0'\|\le C\omega(\delta)\to0$, the random part of $\mathcal C-L$ is $c_n+o(\gamma_n)$ whp for these $m$. Let $S=\{N+T_ni:1\le i,\ T_ni\le N^{3/4-\eta'}\}$. By the lower half of Lemma 1 of the ranking note and (6), whose proof uses only $f\in H^1$, $\min_S(D_m-\bar D)\le-(1-C\eta'-o_p(1))\gamma_n$, and $D_N-\bar D=O_p(\sqrt V)=o_p(\gamma_n)$. So
$$\min_S\mathcal C\le\mathcal C(N)-\tfrac12\gamma_n$$
with probability tending to $1$, and $P(\hat m=N)\to0$.

*Loss.* By P7 $\hat m=m_0(1+o_p(1))$, and $|D_m|\le C\gamma_n$ whp for $m\asymp m_0$. By (10'), on $\hat m\ne N$,
$$L(\hat m)-\min L\ge L(\hat m)-L(N)\ge c\gamma_jN^{-2}-2C\gamma_n,$$
which is $\gamma_n$ times a factor tending to infinity. So also $P(\hat m=\tilde m)\to0$. $\square$

## 7. What is open

- *Another rule below (S).* Theorem E is about a pilot that cannot see frequencies near $m_0$. The waves in Theorem E have amplitude $\gg n^{-1/2}\sqrt{\log n}$ in $f$, so a pilot that also keeps significant Fourier coefficients near $m_0$ would see them. Waves of critical size $n^{-1/2}\sqrt{\log n}$ stay. Heuristically a modulus $\delta^\beta$ leaves room for $m_0^{1-2\beta}$ of them. Whether some rule attains hindsight up to $o_p(\gamma_n)$ for all $f$ with $\omega=O(\delta^\beta)$, $\beta<\frac12$, is not settled here.
- *The best rate of* $P(\hat m\ne\tilde m)$. The proof gives some small power of $1/n$.
- *$[0,\infty)$ and $\mathbb R$.* Done in [regular-exact-line.md](regular-exact-line.md).

## 8. Checks

- [check_gap.py](../sim/regular/exact/check_gap.py), Beta(2,2), Gaussian counts. $P(\mathrm{gap}\le\epsilon\sqrt V/\sqrt{\log n})/\epsilon$ at $\epsilon=0.05,0.1,0.2,0.5$: $1.17,1.15,1.12,0.96$ for $m_0=100$ (1500 samples) and $0.92,0.96,0.90,0.91$ for $m_0=400$ (500 samples). This is the linear law of Theorem A.
- [check_exact.py](../sim/regular/exact/check_exact.py). $c_*/\|f\|^2$ (over $\kappa<60$) is $0.250$ for Beta(2,2) and $0.239$ for the tent. For the tent with kink at $0.37$, $2|a(m)-\mathrm{median}|$ over $\sqrt V/\sqrt{\log n}$, for 41 grids with $|k|\le60$: median $0.105,0.076,0.020$ and maximum $2.7,0.22,0.08$ at $m_0=100,300,1000$.
- The same script, Theorem E with one wave, $\gamma=N^{-0.3}$: the dip of the risk at $m=N$ is $0.34,0.38,0.44$ times $\gamma_n$ at $N=100,300,1000$, and that of the deterministic part of the criterion is $0.003,0.001,0.000$.

- [exact.py](../sim/regular/exact/exact.py), counts from a Brownian bridge, 100 to 400 samples. Share of samples in which the rule picks exactly the number of bins with least loss, and mean extra loss over $\gamma_n$:

| density | $m_0$ | spline, $\frac12n^{1/4}$ cells | spline, $n^{1/4}$ cells | biased cross-validation |
|---|---|---|---|---|
| Beta(2,2) | 100 | 0.83, 0.007 | 0.79, 0.014 | 0.45, 0.110 |
| Beta(2,2) | 300 | 0.90, 0.003 | 0.81, 0.007 | 0.41, 0.095 |
| Beta(2,2) | 1000 | 0.93, 0.001 | 0.87, 0.003 | 0.50, 0.068 |
| tent, kink at 0.37 | 300 | 0.54, 0.064 | 0.62, 0.034 | 0.44, 0.087 |
