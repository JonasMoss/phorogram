# The bin count for the normal density on the grid of the paper, oracle and pilot

**Status.** Written by an AI agent and refereed by two others ([report](../reviews/normal-grid-count-referee.md)). The repairs are in the text and were not reread. **No human has read it.** Nothing here is in Lean.
*Already known:* the oracle has order $n^{7/20}$. This is Proposition 4 and Corollary 5 of [grid-law.md](grid-law.md), refereed. The open point in issue 5, item 6, is about the **pilot**.
*Proved here on paper, given quoted lemmas:* the same order for kernel pilots (Theorem 2), from a general bound with shells (Theorem 1). The bound also gives a short second proof for the oracle, an upper bound on grids finer than $n^{3/4}$ (Corollary 3) and power tails (Corollary 4).
*Not proved:* that the bandwidth condition in Theorem 2 is sharp, and any constant. The ratio of the pilot's count to the oracle's tends to one: [ratio-one-general.md](ratio-one-general.md), Corollary 5.
*Quoted:* the count of cells with a zero, the lower bound for the oracle, and the lower bound for pilots, which is refereed but on paper only.
GL = grid-law.md, GP = [grid-pilots.md](grid-pilots.md), GG = [grid-general.md](grid-general.md), TO = [tolerance.md](tolerance.md).

## 1. Setting and results

**The grid of the paper** ([histograms.tex](../note/histograms.tex), section "Pilot estimator"). $M=\lceil2n^{1/12}\rceil$. The knots are any subset of the points of $[-M,M]$ with spacing $1/k$, $k=\lceil4n^{5/12}\rceil$, and $\pm M$ are always knots. Outside there are fixed bins of width $n^{-1/3}$. So $G=k$ counts cells **per unit length**, and the core has $2Mk\asymp n^{1/2}$ cells.

$g$ is the function that chooses the cuts, $g=f$ for the oracle. $H$ minimizes $\int(H-g)^2$. $m_g^-\le m_g^+$ are the least and largest numbers of **occupied** bins among minimizers (`occupied` in Lean). This is the right notion: an empty bin has height zero, so cutting it again is free, and the number of all bins is not determined by the loss.

**Shells.** A shell is an interval $U$ of length $r_U$ with $f_U\le f\le2f_U$ on it. $n_U=nP(U)$, $G_U=Gr_U$. Divide $U$ into $p_U$ equal *blocks*, $p_U$ a power of two, and put
$$s_U^2=\frac{f_Up_U^3}{n\,r_U^3}.$$
This is the slope for which a block is one natural unit: bias and noise of a bin of block length are of the same order.

**Condition (B).** $f$ and $g$ are absolutely continuous on $U$, and $\frac1{p_U}\sum_j\mathbb E\sup_{\text{block }j}(f'^2+g'^2)\le A\,s_U^2$. Also $|g'|\le n^As_U$ surely.

**Theorem 1 (upper bound).** Let $W$ be an interval made of consecutive shells with (B), each with $P(U)\le\frac12$, and at most $n^A$ grid points. Then
$$\mathbb E\,m_g^-\le C_A\Bigl\{\sum_{U\subset W}p_U^{4/5}G_U^{1/5}+\log n\sum_{U\subset W}p_U+\#\{U\}\log n+\log^2n\Bigr\}+\mathbb EN(W^c).$$
$\mathbb EN(W^c)$, the expected number of observations outside $W$, may be replaced by the expected number of occupied bins there. There is no condition $G\le n^{3/4}$.

For the oracle $p_U\asymp n_U^{1/3}$ will do if $|f'|\le Cf_U/r_U$. Then the main term is
$$n^{4/15}G^{1/5}\sum_Ur_U\Bigl(\frac{f_U}{r_U^2}\Bigr)^{4/15},\qquad\text{which is of order }n^{4/15}G^{1/5}\int\Bigl(\frac{f'^2}f\Bigr)^{4/15}dx\quad\text{if }r_U\asymp|f/f'| .$$

**Theorem 2 (normal density, grid of the paper).** Let $g_b$ be the Gaussian kernel estimate with bandwidth $b=b_n$.

* *(a)* For $n^{-1/3}\le b\le C/\sqrt{\log n}$
$$\mathbb E\,m_{g_b}^-\le C\,n^{7/20}\Bigl\{1+(nb^3)^{-4/15}\sqrt{\log n}\Bigr\}.$$
* *(b)* So if $b\ge c\,n^{-1/3}(\log n)^{5/8}$ and $b\sqrt{\log n}$ is bounded, then $m_{g_b}^-\asymp n^{7/20}$ in mean. The lower bound holds with probability tending to one, and so does the upper bound if $b\ge n^{-0.3}$. For smaller $b$ the upper bound is $O_P(n^{7/20})$. This includes $b=n^{-1/3}\log(en)$ and $b=cn^{-1/5}$.
* *(c)* If $b\ge n^{-0.28}$ as well, then also $m_{g_b}^+\asymp n^{7/20}$, in mean and with probability tending to one.
* *(d)* With the bandwidth chosen by least squares cross-validation as in the paper, $m^\pm\asymp n^{7/20}$ with probability tending to one.

The same statements hold for the total number of occupied bins, core and outside, and for $g=f$.

The second term in (a) is the count forced by the noise of the pilot. Its slope has size $(f/nb^3)^{1/2}$, against $f'\asymp|x|f$. **Where $f<1/(nb^3)$ the noise is steeper than $f$.** There the count per unit length is $n^{4/15}G^{1/5}(nb^3)^{-4/15}$, whatever $f$ is, and the region has length of order $\sqrt{\log n}$. This is the heuristic of [one-rule.md](one-rule.md), section 7, item 3, now as an upper bound.

**Corollary 3 (finer grids on $[0,1]$).** Let $f$ be Lipschitz with $\inf f>0$, and $n^{1/3}\log^5n\le G\le n^A$. Then $\mathbb Em_f^-\le Cn^{4/15}G^{1/5}$ with $C$ depending on $f$ and $A$. The same holds for the reflected Gaussian kernel pilot with $b\to0$, $nb^3\ge c$, and $C$ depending on $c$ too. For $n^{3/4}\ll G\ll n^2$ this was known for linear $f$ and the oracle only. (For $G\ge n^2$ the bound $Cn^{2/3}$ is better.) It says nothing about $m^+$ there.

**Corollary 4 (power tails).** Let $c(1+|x|)^{-a}\le f\le C(1+|x|)^{-a}$ and $|f'|\le C(1+|x|)^{-a-1}$ on $\mathbb R$, $a>\frac74$, and $n^{1/3}\log^6n\le G\le C_0n^{3/4}$. On $[-M_n,M_n]$ with $M_n\to\infty$, $M_n\le n$, the oracle has $m_f^-\asymp n^{4/15}G^{1/5}$ occupied bins in the core, in probability and in mean. So for the standard Cauchy density on the grid of the paper the core has order $n^{7/20}$. (The fixed bins outside add about $2n^{2/3}$, as the paper says.) For $1<a\le\frac74$ the sum in Theorem 1 diverges with $M_n$.

## 2. Four short steps that replace longer ones

**Step 1. Energy without a comparison of noise.** Let $J$ be an interval whose ends are knots of a minimizer $H$. Bars are means over $J$. Then
$$\|H-\bar H\|_{L^2(J)}\le2\,\|g-\bar g\|_{L^2(J)}\le2|J|\Bigl(\int_Jg'^2\Bigr)^{1/2}.\tag{1}$$
*Proof.* One bin on $J$ is allowed and has height $\bar H$. The parts of the losses that depend on the means agree, because $\int_JH=P_n(J)$ for both. So optimality says $\|(H-\bar H)-(g-\bar g)\|\le\|g-\bar g\|$. $\square$
**This holds for every sample and every $g$, and no noise enters.** It replaces the energy bounds in GL, section 6, and GP, step 1. There the bins across the ends of $U$ and the short runs had to be paid for.

**Step 2. Equal neighbours merge.** Let $d$ be the difference of the heights of two adjacent bins and $\Delta_g$ that of the means of $g$. Merging them changes $\int(H-g)^2$ by a positive factor times $2d\Delta_g-d^2$, so $0\le d\Delta_g$ and $|d|\le2|\Delta_g|$. If $d=0$ merging is free. So a minimizer with the fewest bins has
$$0<|d|\le2|\Delta_g|\tag{2}$$
for all neighbours. It has no two adjacent empty bins.

**Step 3. Lattice points off a ray.** *Let $q\le L$, $L'\le L$, $D>0$. The number of pairs $(q',k')$ with $1\le q'\le L'$, $k'\ge0$ and $0<|\frac{k'}{q'}-\frac kq|\le D$ is at most $CDLL'$.*
*Proof.* The pairs lie in the symmetric convex set $K=\{|y|\le L',\ |z-\frac kqy|\le DL'\}$ of area $4DL'^2$. If $K$ contains two independent lattice points, Pick's formula for the hull of $K\cap\mathbb Z^2$ gives at most $CDL'^2$ points.
Otherwise all pairs are multiples of one primitive $(q_1,k_1)$, and there are at most $L'/q_1$ of them. It is not on the ray of $(q,k)$. So $1\le|k_1q-kq_1|\le Dqq_1$, and $L'/q_1\le DqL'\le DLL'$. $\square$
**So equal heights are the only reason for the second term in GL (7).** For $m^-$ that term, the second condition on the cells and the restriction $G\le Cn^{3/4}$ all go.

**Step 4. The tail costs nothing.** For $m^-$ and the normal density use the number of observations as soon as $n_U<n^{1/3}$. That is $O(n^{1/3})$ in mean. Range 2 of GL, Proposition 4, is not needed.

*The same tail for a fixed sample.* On an interval where $g$ is monotone, (2) makes the heights strictly monotone. So they are distinct fractions $k/q$ up to the factor $G/n$. With $N$ observations and $G_I$ cells there are at most $N/A+G_I/B+AB$ bins with $k\ge1$, for all $A,B>0$. The best choice gives
$$\#\{\text{occupied bins inside}\}\le3(NG_I)^{1/3}\quad\text{for every sample.}\tag{3}$$
For a decreasing tail it also follows that **no bin before the last occupied one is empty.** For a pilot this can fail, at its bumps.

## 3. One block

Poisson model first: counts in disjoint sets are independent. Let $B$ be an interval with $f_U\le f\le2f_U$ on it, $\lambda=nP(B)$, and call $g$ *natural on $B$* if $n|B|^3\sup_B(f'^2+g'^2)\le Cf_U$.

**Lemma 1.** *There is $R_B\ge1$, a function of the counts in $B$ with all moments bounded by absolute constants, such that for all grids, all $g$ natural on $B$ and all minimizers at once:*
* *(a) if $1/\lambda\le\theta\le1$, at most $R_B\theta^{-1/2}$ intervals of a dyadic division of $B$ with lengths $\theta|B|$ contain a knot,*
* *(b) at most $R_B\max(\lambda,1)^{1/2}$ occupied bins have their first observation in $B$. So $B$ contains at most $CR_B\max(\lambda,1)^{1/2}$ knots, if no two adjacent bins are empty.*

*Proof.* Use the time $t=P([l,x))/P(B)\in[0,1]$, $\varepsilon=\lambda^{-1/2}$ and $Z=\varepsilon(N-t/\varepsilon^2)$. Let $\lambda\ge1$. Let $J$ reach from the first to the last knot in $B$, and let $\tau$ be its length in $t$. On $J$ let $u$ be $Z$ at the first knot plus $\varepsilon n\int(H-f)dx$. Then $u=Z$ (left limit) at every knot, and
$$\int_J\dot u^2dt=n\int_J\frac{(H-f)^2}fdx .$$
Write $H-f=(H-\bar H)-(f-\bar f)+(\bar H-\bar f)$. By (1) the first two parts have bounded energy. The third is constant and moves $u$ by $Z(J)$, the increment of $Z$ over $J$. So the energy is at most $C(1+Z(J)^2/\tau)$.

*Size of the last term.* Let $\Lambda_i$ be the supremum of $|Z(I)|/|I|^{1/2}$ over all intervals with $2^{-i-1}\le|I|\le2^{-i}$, for $2^{-i}\ge\varepsilon^2$. By the maximal inequality for Poisson processes and a union over $2^i$ places $\Lambda_i\le(1+i)R$.
*Stretching.* If $\tau<\theta$, at most three cells are met. Otherwise let $2^{-i-1}\le\tau\le2^{-i}$. $J$ lies in one of $C2^i$ fixed intervals $I$ of length $2\cdot2^{-i}$. Extend $u$ by constants to $I$ and stretch $I$ to length one. The energy does not change, cells get length about $\theta2^i$ and jumps get size $\varepsilon2^{i/2}\le C$.
*Counting.* On an interval of length one a curve of energy at most one meets at most $K\theta'^{-1/2}$ cells of length $\theta'\ge\varepsilon'^2$ in zeros of $Z-u$, $K$ with all moments [TO, Lemma 3(a)]. For energy $E\ge1$ bisect while a node has energy above one and is longer than a cell. At depth $d$ at most $2E$ nodes are used, each with at most $K_{\rm node}(2^{-d}/\theta')^{1/2}$ cells. The sum over $d$ is at most $E\theta'^{-1/2}\sum_d2^{1-d/2}\max_{\text{depth }d}K$, and the maximum of $2^d$ such variables costs only $C_\epsilon2^{\epsilon d}$.
So the count is at most $C2^{-i/2}\theta^{-1/2}(1+\Lambda_i^2)\max_IR_I$. The supremum over $i$ has all moments. This is (a).
If the mean count of $J$ is below one, use the number of observations: its supremum over all windows of mean count one is at most $R(1+\log\lambda)\le CR\lambda^{1/2}$. Otherwise (b) is the same with "at most $1+(Q+2)/\varepsilon'$ occupied bins on a leaf of energy at most one", from [count-growth.tex](../note/count-growth.tex), "Counting on a leaf". On nodes with mean count of order one use the number of observations. For $\lambda<1$ take $R_B\ge1+N(B)$. $\square$

All bins between two knots of $B$ lie in $B$, so $g$ outside $B$ and the bins across its ends do not matter.
On the sample the moments grow by a constant factor, since $P(B)\le\frac12$.

## 4. Proof of Theorem 1

Take a minimizer with the fewest bins.

**Profile.** For block $j$ of $U$ let $i_j\ge0$ be the least integer with $\sup_j(f'^2+g'^2)\le8^{i_j}s_U^2$, and $\sigma^2=8^{i_j}s_U^2$ on it. Cut it into $2^{i_j}$ equal *sub-blocks*. Let $\ell=r_U/p_U$. A sub-block has length $\ell_B=2^{-i_j}\ell$ and $n\ell_B^3\sigma^2=f_U$. **So $g$ is natural on every sub-block.**

**Cells.** For $Y=2^k$, $k\ge0$, let $\mathcal Q_Y$ be the maximal dyadic $Q\subset U$ with
$$|Q|^4\int_Q\sigma^2\le\frac{c_0Y^5f_U}{G^2n}.\tag{4}$$
They divide $U$. Inside a sub-block, by $n\ell_B^3\sigma^2=f_U$, their length is $\theta_k\ell_B$ with $\theta_k\asymp2^k(G\ell_B)^{-2/5}$, as long as this is below one. **Given the profile the cells are deterministic.** The *level* of three consecutive knots in one $U$ is the least $k$ for which one cell of $\mathcal Q_{2^k}$ contains them. If $v_k$ cells of $\mathcal Q_{2^k}$ in $U$ contain a knot, at most $2(v_k-1)_+$ triples have level above $k$. So the levels in $U$ add up to at most $2\sum_k(v_k-1)_+$.

**The sum of the levels.** Cells of $\mathcal Q_{2^k}$ not shorter than the sub-blocks they meet number at most $\sum_j2^{i_j}$. This happens on at most $C\log n$ levels, because $|g'|\le n^As_U$ and one cell covers $U$ after that. For shorter cells in a sub-block $B$ with $\lambda_B=nP(B)\ge1$ use Lemma 1(a) while $\theta_k\lambda_B\ge1$, and (b) otherwise. If $\theta_0\lambda_B\ge1$ the sum over $k$ is at most $CR_B\theta_0^{-1/2}$. If not, it is at most
$$CR_B\Bigl\{\lambda_B^{1/2}\bigl(1+\log\tfrac1{\theta_0\lambda_B}\bigr)\Bigr\}\le CR_B\,\theta_0^{-1/2},$$
since $x(1+2\log\frac1x)\le C$ on $(0,1]$. If $\lambda_B<1$ the sum is at most $CR_B(1+\log_+G\ell_B)$. **So in all cases it is at most $CR_B(G\ell_B)^{1/5}$** (sub-blocks with $G\ell_B<1$ have at most two knots and go to the first kind). The sum of all levels is at most
$$S=C\sum_U\sum_{B\subset U}R_B(G\ell_B)^{1/5}+C\log n\sum_U\sum_j2^{i_j}.\tag{5}$$

*Its mean.* Let $a_j=\mathbb E\sup_j(f'^2+g'^2)/s_U^2$. Then $\mathbb E2^{i_j}\le C(1+a_j)$ and $\Pr(i_j\ge i)\le Ca_j8^{-i}$ for $i\ge1$. **The profile depends on the sample.** So sum over all candidates of depth $i$ and use Cauchy-Schwarz:
$$\mathbb E\sum_{B\subset j}R_B(G\ell_B)^{1/5}\le C(G\ell)^{1/5}\Bigl\{1+a_j^{1/2}\sum_{i\ge1}2^{i}\,2^{-i/5}\,8^{-i/2}\Bigr\}\le C(G\ell)^{1/5}(1+a_j).$$
The exponent is $1-\frac15-\frac32<0$. By (B) $\sum_ja_j\le Ap_U$, and $p_U(G\ell)^{1/5}=p_U^{4/5}G_U^{1/5}$. So
$$\mathbb ES\le C_A\sum_U\{p_U^{4/5}G_U^{1/5}+p_U\log n\}.$$

**The weight of a transition.** Fix a profile. Let a bin with $q$ cells and $k$ observations and the next one, with $q'$ and $k'$, lie in $Q\in\mathcal Q_Y$. Let $L=G|Q|$ and $\nu=nf_U/G$. By (2) and Cauchy-Schwarz
$$0<\Bigl|\frac{k'}{q'}-\frac kq\Bigr|\le D,\qquad D=\frac{2n}G\Bigl(|Q|\int_Q\sigma^2\Bigr)^{1/2}.$$
A given $k'$ has probability at most $\min\{1,C(\nu q')^{-1/2}\}$, whatever came before. By step 3 with $L'=2^iL$, $i\le0$, the sum over $(q',k')$ is at most
$$\sum_{L'\le L}CDLL'\min\{1,(\nu L')^{-1/2}\}\le CDL^{3/2}\nu^{-1/2}=C\Bigl(\frac{nG^2|Q|^4\int_Q\sigma^2}{f_U}\Bigr)^{1/2}\le Cc_0^{1/2}Y^{5/2}.\tag{6}$$
**This is the scale in (4), with no second term.** Choose $c_0$ absolute so that level $0$ has weight at most $\frac1{16}$.

**Union bound.** Consider chains of knots in $W$ and counts that satisfy (2) for a given profile, with $m$ bins and levels adding up to at most $s$. Triples not in one shell number at most $2\#\{U\}$. Each of them, and the first bin, has weight at most $n^C$. So in the Poisson model the expected number of chains is at most $n^{C\#\{U\}+C}\,2^{s+m}16^{-(m-s)}C^s2^{5s/2}$, as in GL (8), with factors $2^m$ for the marks of these triples and $n^{C\#\{U\}}$ for their weight.
There are at most $2^{P+t}$ profiles with $\sum i_j\le t$, $P=\sum_Up_U$. The sample costs a factor $C\sqrt n$. The union is over events about the sample alone, so it does not matter how $g$ was made. Let $s\ge t$ and $s\ge P+\#\{U\}\log n+\log^2n$. Then with probability at least $1-e^{-cs}$ no chain with more than $\Lambda s$ bins exists, for all such profiles.
Let $S'=S+\sum i_j+P+\#\{U\}\log n+\log^2n$, and apply this on $\{2^a\le S'<2^{a+1}\}$ for each $a$. So $W$ contains at most $2\Lambda S'$ knots, up to events that add $O(1)$ to the mean. Occupied bins without an end in $W$ contain $W$ or have their observations outside. $\square$

**Ties: the largest count.** For $m^+$ merge adjacent empty bins only. Now $k'/q'=k/q$ is allowed, which adds weight $C(L/\nu)^{1/2}$ to (6). Add the condition $|Q|\le c_1Ynf_U/G^2$ to (4), as in GL. In a block with mean count $\lambda$ the visited cells of this kind, over all levels, number at most $CR\log n\min(\lambda^{1/2},G\ell\lambda^{-1/2})$ by Lemma 1. So

**Proposition 5.** *Let $n_U\ge n^{-A}$ on all shells of $W$. The bound of Theorem 1 holds for $\mathbb Em_g^+$ with the extra term $C_A\log n\sum_Up_U^{1/2}\min\{n_U^{1/2},\,G_Un_U^{-1/2}\}$, which is at most $C_A\log n\sum_U(p_UG_U)^{1/2}$.*

(For sub-blocks of depth $i$ the sum over candidates is $2^{i/2}8^{-i/2}$, again finite. Blocks with $\lambda_B<1$ add $O(p_U\log n)$.)

## 5. Proof of Theorem 2

**Upper bound.** Use shells with $r_U\asymp1/(1+|x|)$ as in GL, Proposition 4, and fixed ones near zero. $W$ consists of the shells out to the first with $n_U<n^{1/3}$. So $|x|\le C\sqrt{\log n}$ on $W$, which lies in the core, and there are $O(\log n)$ shells. $n_U$ falls geometrically, so $\mathbb EN(W^c)\le Cn^{1/3}$.
Take $p_U$ between $\max(n_U^{1/3},r_U/b)$ and twice that.

*Condition (B).* On $U$ $|f'|\le Cf_U/r_U$, and $s_U^2\ge f_Un_U/(nr_U^3)\asymp f_U^2/r_U^2$. The mean of $g_b$ is the $N(0,1+b^2)$ density. As $b^2x^2\le C$ on $W$, $|\mathbb Eg_b'|\le Cf_U/r_U$ as well. Let $\xi=g_b'-\mathbb Eg_b'$. In the same way
$$\mathbb E\xi^2\le\frac{Cf_U}{nb^3},\qquad\mathbb E\xi'^2\le\frac{Cf_U}{nb^5}\quad\text{on }U.$$
On a block, of length $\ell\le b$, $\sup\xi^2\le\frac2\ell\int\xi^2+2\ell\int\xi'^2$, with mean at most $Cf_U/(nb^3)$. This is at most $Cs_U^2$, because $p_U\ge r_U/b$. The sure bound holds since $|g_b'|\le b^{-2}$.

*Sums.* $p_U^{4/5}G_U^{1/5}\le C\{n_U^{4/15}G_U^{1/5}+G^{1/5}b^{-4/5}r_U\}$. The first part adds up to $Cn^{4/15}G^{1/5}\int(x^2+1)^{4/15}\varphi_0^{4/15}dx$. For the second $\sum r_U\le C\sqrt{\log n}$ and $b^{-4/5}=n^{4/15}(nb^3)^{-4/15}$. Further $\log n\sum p_U\le C(n^{1/3}+b^{-1}\sqrt{\log n})\log n=O(n^{1/3}(\log n)^{3/2})$. With $G\asymp n^{5/12}$ this is (a), for large $n$. The bound in (b) follows, as $(\log n)^{\frac{15}8\cdot\frac4{15}}=(\log n)^{1/2}$.

*Largest count.* $p_U\le C\max(n_U^{1/3},n^{0.28})$. If $p_U\asymp r_U/b$, the extra term of Proposition 5 is at most $C\log n\,(n^{0.28+5/12})^{1/2}=O(n^{0.3484}\log n)$. If $p_U\asymp n_U^{1/3}$, it is at most $C\log n\,n_U^{1/6}\min(n_U^{1/2},G_Un_U^{-1/2})\le Cn^{5/18}\log n$. There are $O(\log n)$ shells. So all of it is $o(n^{7/20})$.

*With probability tending to one.* Theorem 1 bounds means, which gives $O_P$ only. Its proof gives $m^-\le2\Lambda S'$ with probability tending to one. The terms of $S'$ with a factor $\log n$ and the term for ties are $o(n^{7/20})$ in mean. The rest is $\sum_U\sum_{B\subset U}R_B(G\ell_B)^{1/5}$. $f'$ and $\mathbb Eg_b'$ are deterministic and at most $Cs_U$. So there is a fixed $i_0$ such that depth $i>i_0$ in a block needs $\sup\xi^2\ge c8^is_U^2$ there.
*Depth at most $i_0$.* Sum over all candidates. The $R_B$ of different blocks are independent in the Poisson model. The variance divided by $n^{7/10}$ is at most $Cn^{-7/20}\max_U(G_U/p_U)^{1/5}\le n^{-0.28}$, as $p_U\ge n^{1/9}$. Chebyshev's inequality applies. (For the sample treat the two half lines separately. Each has mass $\frac12$.)
*Larger depth.* $\mathbb E\sup\xi^2/s_U^2\le C(r_U/(bp_U))^3$. As for (5) the mean of this part is at most $C\sum_Up_U^{4/5}G_U^{1/5}(r_U/(bp_U))^{3/2}\le CG^{1/5}b^{-4/5}\sum_Ur_U$. For $b\ge n^{-0.3}$ this is at most $n^{0.324}$ up to logarithms, so $o(n^{7/20})$, and Markov's inequality is enough. (For smaller $b$ this part can have the full order. A referee sketched a bound for its variance with fourth moments. It is not written out.)

*Outside the core* there is no observation with probability tending to one, and $o(1)$ in mean. The loss is a sum over bins and $\pm M$ are knots. So the core minimizes separately.

**Lower bound.** On a fixed interval, say $[\frac12,2]$, $f$ and $|f'|$ are bounded below. The bandwidth conditions give $nb^3\to\infty$, so condition (S) of GP holds there, by the proof of GP, Corollary 3 (no reflection is needed). GP, section 4.2, works on fixed intervals $U$. Apply it with (S) on $[\frac14,3]$, as a bin that meets $U$ may leave it. It needs that no bin contains a fixed length of $[\frac12,2]$. This holds since $\|H-f\|\le\|H_{\rm cells}-f\|+2\|g_b-f\|\to0$ in probability, where $H_{\rm cells}$ has all grid points as knots. Everything else uses the fit near $U$ only. It gives at least $cn^{4/15}G^{1/5}$ bins there with probability tending to one. For $g=f$ this is GL, Theorem 2(a). The bound in mean follows.

**Cross-validation.** It suffices that the chosen $\hat b$ lies in $[b_1,b_2]=[n^{-0.28},n^{-0.1}]$ with probability tending to one, and that the proof is uniform over this range.
*Range.* By the appendix "The cross-validated pilot" of [histograms.tex](../note/histograms.tex), for the menu there ([one-rule.md](one-rule.md), Proposition 5(a), has another menu with $O(\log n)$ elements), $\mathbb E\|g_{\hat b}-f\|^2\le Cn^{-4/5}$, so this error is at most $n^{-0.79}$ with probability tending to one. Let $\zeta_b=g_b-\mathbb Eg_b$. For $b\le n^{-0.28}$, $\mathbb E\|\zeta_b\|^2\ge\frac c{nb}$ and its variance is at most $C/(n^2b)$, up to smaller terms from the diagonal. So $\|\zeta_b\|^2<\frac c{2nb}$ has probability at most $Cb$, and the sum over the geometric menu tends to zero. The bias is at most $Cb^2$, and $b^4\ll\frac1{nb}$. So the error is at least $\frac{c'}{nb}\ge c'n^{-0.72}$ for all these $b$ at once, and $\hat b$ is not among them. For $b\ge n^{-0.1}$ the bias is at least $cn^{-0.2}$ in norm, and $\mathbb E\|\zeta_b\|^2\le n^{-0.9}$. So these are excluded too.
*Uniformity.* In (B) take the supremum over $b\in[b_1,b_2]$ as well. The derivatives of $\xi$ and $\xi'$ in $\log b$ obey the same bounds, and the sum over dyadic $b$ gives $Cf_U/(nb_1^3)$, as in GP, Corollary 3. Lemma 1 and the union bound hold for all $g$ at once. The lower bound is uniform in the same way. $\square$

**Corollary 3.** Finitely many shells, $p_U$ between $K\max(n^{1/3},1/b)$ and $2K\max(n^{1/3},1/b)$, $K$ depending on $f$, so $p_U\asymp n^{1/3}$ up to $nb^3\ge c$. $\log n\sum p_U\le Cn^{1/3}\log n\le Cn^{4/15}G^{1/5}$ for $G\ge n^{1/3}\log^5n$. For the reflected pilot see GP, Corollary 3. $\square$

**Corollary 4.** Shells with $r_U\asymp1+|x|$, $p_U\asymp n_U^{1/3}$. $W$ goes out to the first shell with $n_U<n^{1/2}$, or to $M_n$. As $n_U\asymp nr_U^{1-a}$, $n_U^{4/15}G_U^{1/5}\asymp n^{4/15}G^{1/5}r_U^{(7-4a)/15}$, which is summable for $a>\frac74$. Beyond $W$ Lemma 1(b) gives at most $C(p_Un_U)^{1/2}\asymp n_U^{2/3}$ occupied bins for $n_U\ge1$ in mean, and then the observations. These sum to $O(n^{1/3})$. In probability: for the oracle all depths are bounded, so the variance is at most $CJ\max_U(G_U/p_U)^{1/5}\le CJn^{1/4}$, $J=n^{4/15}G^{1/5}\ge n^{1/3}$, and Chebyshev's inequality applies. The lower bound is GL, Theorem 2(a), on a fixed interval where $f$ is not constant. $\square$

## 6. Simulation

[normal.py](../sim/normal_grid/normal.py) with [fit.cpp](../sim/normal_grid/fit.cpp): exact dynamic program on the grid of the paper, except that $0$ is forced to be a knot. This moves the count by $O(1)$ bins. The pruning gave the same counts as the full program in 660 comparisons at $n=10^4$ and $10^6$. At $n=10^6$ the oracle's $m^-$ is $644.5$, and the referee of GL found $644$ with separate code. All pilots see the same samples.

**The least count divided by $n^{7/20}$** (standard errors at most $0.6\%$):

| $n$ (samples) | oracle | $b=1.06n^{-1/5}$ | $n^{-1/3}\log n$ | $n^{-1/3}(\log n)^{5/8}$ | $n^{-1/3}$ |
|---|--:|--:|--:|--:|--:|
| $10^3$ (400) | 4.06 | 4.34 | 3.00 | 4.13 | 5.02 |
| $10^4$ (300) | 4.56 | 4.89 | 4.07 | 4.81 | 6.00 |
| $10^5$ (150) | 4.89 | 5.24 | 4.81 | 5.29 | 6.85 |
| $10^6$ (60) | 5.12 | 5.43 | 5.18 | 5.59 | 7.68 |
| $10^7$ (30) | 5.27 | 5.54 | 5.38 | 5.81 | 8.40 |
| $10^8$ (20) | 5.35 | 5.57 | 5.47 | 5.91 | 9.08 |
| $10^9$ (6) | 5.44 | 5.61 | 5.57 | 6.04 | 9.81 |
| $10^{10}$ (4) | 5.42 | 5.57 | 5.57 | 6.12 | 10.44 |

**Exponents.** The local exponent is the slope of $\log\mathbb Em^-$ between two sizes. The standard errors are sampling errors only.

| between | oracle | $1.06n^{-1/5}$ | $n^{-1/3}\log n$ | $n^{-1/3}(\log n)^{5/8}$ | $n^{-1/3}$ |
|---|--:|--:|--:|--:|--:|
| $10^4$, $10^6$ | 0.3752 (11) | 0.3727 (10) | 0.4023 (11) | 0.3826 (10) | 0.4038 (8) |
| $10^6$, $10^8$ | 0.3594 (10) | 0.3556 (9) | 0.3621 (10) | 0.3621 (9) | 0.3864 (6) |
| $10^8$, $10^{10}$ | 0.3529 (7) | 0.3501 (7) | 0.3538 (7) | 0.3575 (7) | 0.3803 (8) |

**The local exponents are not constant, so one fitted exponent would be misleading.** Below $n=10^8$ they are far above $0.35$ compared with their errors. For the oracle and the two larger bandwidths they fall towards $0.35$, and at the last step they are within $0.004$ of it. That agrees with the theorem. It does not separate $0.35$ from, say, $0.345$, and the last row has four samples at $10^{10}$.

**Bulk and tail**, shares of the oracle's occupied bins. $nf/k$ is the expected number of observations per cell.

| $n$ | $nf/k\ge10$ | $1$ to $10$ | below $1$ | $\lvert x\rvert\le2$ |
|---|--:|--:|--:|--:|
| $10^4$ | 0.35 | 0.42 | 0.23 | 0.62 |
| $10^6$ | 0.75 | 0.15 | 0.11 | 0.57 |
| $10^8$ | 0.89 | 0.07 | 0.05 | 0.55 |
| $10^{10}$ | 0.95 | 0.03 | 0.02 | 0.54 |

* The bins sit far out. The density of bins is about $(x^2\varphi_0)^{4/15}$, so even in the limit only about half of them have $|x|\le2$.
* Cells with less than one expected observation hold a falling share of the bins. Theorem 1 says that this share is $o(1)$ for the oracle.
* $m^+/m^-$ for the oracle falls from $1.11$ at $n=10^3$ to $1.014$ at $n=10^9$. Ties vanish, slowly.

**The threshold for $b$.** At $b=n^{-1/3}(\log n)^{5/8}$ the ratio to the oracle rises slowly, from $1.02$ at $n=10^3$ to $1.11$ at $10^9$ and $1.13$ at $10^{10}$. The theorem says that it stays bounded. The numbers do not show where it stops. At $b=n^{-1/3}$ it rises from $1.24$ to $1.93$ with no sign of a limit. The bound allows a factor $\sqrt{\log n}$ there. **The simulation cannot tell $\sqrt{\log n}$ from a small power of $n$.**

**Attacks on the proof** (scratch code, nothing failed).
* (1): the largest ratio $\|H-\bar H\|/\|g-\bar g\|$ over some 27000 random draws of two knots, oracle and two pilots, one sample for each $n=10^5,10^6,10^7$, was $1.62$. (Pairs on both sides of $0$ were left out, as $0$ is a forced knot there.) The bound is $2$.
* Step 3: over 60000 random cases the largest count divided by $DLL'$ was $1.98$.
* The oracle's heights were monotone on the half line checked, and it had no empty bin between occupied ones. Pilots had both, as expected.
* Corollary 3, $f=1+\frac12\cos\pi x$, $nb^3=10$ ([fine.py](../sim/normal_grid/fine.py), 8 samples): $m_f^-/(n^{4/15}G^{1/5})$ lies between $0.88$ and $0.96$ for $n=10^4$, $G$ from $n^{3/4}$ to $n^{5/4}$, and for $n=10^5$, $G$ from $n^{3/4}$ to $n$, with standard errors up to $0.08$. For the pilot it lies between $0.93$ and $1.04$.

## 7. What to check first, and what is open

**Weakest steps.**
1. *Lemma 1.* It carries all the probability. The point is that one variable $R_B$ serves all $g$, all grids and all minimizers, although the end knots of $J$ are chosen by the data. The short intervals $J$, where $Z(J)^2/\tau$ is large, are the place to look.
2. *The mean of (5).* The sub-blocks are chosen by the sample that also gives $R_B$. The margin in the exponent is $\frac7{10}$.
3. *The quoted lower bound for pilots*, GP, Theorem 2(a). It is written on $[0,1]$. I use that its proof is local.
4. *The union over profiles.* It needs $P\ll n^{7/20}$. For $b\ge n^{-1/3}$ this holds with room $n^{1/60}$ only, up to logarithms. So the statements are about very large $n$. The same is true of the ties in (c): $n^{0.3484}\log^2n$ is below $n^{7/20}$ only for astronomically large $n$.

**Open.**
* *Is $(\log n)^{5/8}$ needed?* A lower bound with the factor $(nb^3)^{-4/15}\sqrt{\log n}$ for $n^{-1/3}\ll b\ll n^{-1/3}(\log n)^{5/8}$ would need the lower bound of GP in the region where the noise of the pilot has the larger slope. The slope is then a random function on the scale $b$, and condition (S) fails.
* *$m^+$ for $n^{-1/3}\lesssim b<n^{-0.28}$.* There the bound for ties, $(p_UG_U)^{1/2}$ in the shells with about one observation per cell, exceeds $n^{7/20}$ slightly. It counts all ties as if heights had small denominators, so it is probably not sharp.
* *The constant.* (Ratio one is now [ratio-one-general.md](ratio-one-general.md), Corollary 5.) The first table is compatible with $c_*4^{1/5}\int(x^2\varphi_0)^{4/15}dx\approx5.5$, with $c_*\approx0.95$ from [fine-grid-counts.md](fine-grid-counts.md), as limit for the oracle.
* *Other bandwidth rules.* Only $\hat b\in[n^{-0.28},n^{-0.1}]$ with probability tending to one is used. So the order holds for every rule with this property.
* *Densities in $H^1$ only.* (B) asks for a bound on the slope in each block. GL, Theorem 2(b), needs less.
