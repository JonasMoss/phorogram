# The bin count of a pilot on every grid

**Status.** New, not refereed, not in Lean. Theorem 1 is short and self-contained given Theorem B of [grid-general.md](grid-general.md). Theorem 2 modifies the proof of Theorem 2 in [grid-law.md](grid-law.md), and only what changes is written. Section 5 is open.
GL = grid-law.md, GG = grid-general.md, A = [attainment.md](attainment.md).

**Question.** On a grid of $G$ cells the oracle uses about $n^{4/15}G^{1/5}$ bins. Does the fit to a pilot, made from the same sample, use as many? Is the ratio of the two counts close to one on every grid?

**Answer.** Let $T=n^{1/3}$, $f$ a density on $[0,1]$, $f'$ the slope to be estimated.

| Grid | Pilot against oracle | Status |
|---|---|---|
| $G\ll T$ and $G\asymp T$ | the same cuts, up to $o(G)$ | Theorem 1 |
| $T\ll G\le C_0n^{3/4}$ | the same order $n^{4/15}G^{1/5}$ | Theorem 2 |
| the same | ratio $\to1$ | open, section 5 |
| $n^{3/4}\ll G\le Cn^2$ | order and ratio | open |
| $G\gg n^2$ | ratio $\to1$, both $\sim\kappa I(f)n^{2/3}$ | A, section 8 (a sketch) |

Theorem 1 needs only that the slope of the pilot is consistent. How the pilot uses the sample does not matter.

## 1. Setting

$f\in H^1[0,1]$ is not uniform. $h=1/G$. $g$ is a pilot, $e=g-f$. $K_g$ is the set of knots of a histogram minimizing $\int(H-g)^2$ among those on the grid with empirical bin masses, and $K_f$ the same for the oracle. $m_g,m_f$ are the numbers of occupied bins. Statements hold for all choices of minimizers at once.
**Only the cell averages of $g$ matter**, because $H$ is constant on cells.

For adjacent intervals $I_1,I_2$ inside one bin or forming two bins let $D_i=(P_n-P)(I_i)/|I_i|$, $\delta=D_2-D_1$, and let $\Delta_f,\Delta_e$ be the differences of the means of $f,e$ (second minus first). Splitting lowers $\int(H-g)^2$ by
$$\frac{|I_1||I_2|}{|I_1|+|I_2|}\,\bigl\{(\Delta_f+\Delta_e)^2-(\delta-\Delta_e)^2\bigr\}.\tag{1}$$
*Proof.* The heights differ by $d=\Delta_f+\delta$, the means of $g$ by $\Delta_g=\Delta_f+\Delta_e$, and the gain is the prefactor times $2d\Delta_g-d^2=\Delta_g^2-(d-\Delta_g)^2$. $\square$

So adjacent bins of a minimizer satisfy
$$|\delta|\le|\Delta_f|+2|\Delta_e|,\qquad|\Delta_e|\le\int_{I_1\cup I_2}|e'| .\tag{2}$$
For any partition into intervals with the same end knots and any constant $c$ (A, section 2)
$$L_g(H)-L_g(H')=L_f(H)-L_f(H')-2\int(H-H')(e-c).\tag{3}$$

## 2. Coarse grids: the pilot finds the same cuts

**Theorem 1.** Let $e$ have total variation $V_n\to0$ in probability. This holds if $\int|g'-f'|\to0$ in probability. Let $f>0$ almost everywhere. $\psi$ is the function of GG, Theorem B, and $\theta_x=f'(x)^2/(\lambda^3f(x))$.

* (a) If $G/T\to\lambda\in(0,\infty)$ then
$$\frac{\#(K_g\,\triangle\,K_f)}G\to0,\qquad\frac{m_g}{m_f}\to1,\qquad\frac{m_g}G\to\int_0^1\psi(\theta_x)\,dx\quad\text{in probability}.$$
* (b) If $G\to\infty$, $G/T\to0$ and $f'\ne0$ almost everywhere, then all but $o(G)$ grid points are in $K_g$ and in $K_f$, and $m_g/m_f\to1$.
* (c) There are $\Lambda_n\to\infty$, depending on $f$ and the law of the pilots, such that the first two limits in (a) hold uniformly over $T/\Lambda_n\le G\le\Lambda_nT$.

*Proof.* Let $x$ be uniform on $[0,1]$ and independent of the sample. The share of grid points with a property is the conditional probability that the grid point $i$ next to $x$ has it. So for (a) it suffices that for almost every $x$, $i\in K_g$ and $i\in K_f$ are the same event up to probability $o(1)$, after averaging over $x$.

*The error of the pilot at $x$.* Let $M_n(x)$ be the supremum of $|I|^{-1}\operatorname{Var}_I(e)$ over intervals $I\ni x$ with $|I|\ge h$. By the maximal inequality $|\{M_n>\gamma\}|\le CV_n/\gamma$. So $M_n(x)\to0$ in probability. **No independence is used.** For adjacent $I_1,I_2$ whose union $I$ has length at least $2h$ and is within $h$ of $x$, $|\Delta_e|\le C|I|M_n(x)$.

*The window, $f'(x)=a\ne0$.* Take $R$, $M=R^2$ and the events $B_R^{n,\pm}$ of GG, Proposition B4. They are finitely many strict inequalities between costs $nL_f$ of chains on a window $W$ of at most $2(R+M)$ cells. On $W$, with $c$ the mean of $e$, $|e-c|\le C|W|M_n(x)$ and $|H-H'|\le O_R(h)+O_{P,R}(\sqrt{G/n})=O_{P,R}(h)$. By (3) replacing $f$ by $g$ changes each difference of costs by at most
$$n\,|W|\cdot O_{P,R}(h)\cdot C|W|M_n(x)=O_{P,R}(nh^3)\,M_n(x)=o_P(1).$$
The limits of the costs satisfy exactly one of the two systems of strict inequalities up to probability $\epsilon_R\to0$. So up to probability $\epsilon_R+o(1)$ the costs for $f$ and for $g$ both satisfy the system $B_R^+$, or both satisfy $B_R^-$.

*Long bins.* Let a bin have the grid point $e_0$, $|e_0-i|\le R$, in its interior, more than $M$ cells, and at most $rG$ on either side of $e_0$. On the event $\mathcal F$ of GG, step 2, $|\delta|\le|a|l/8$ and $|\Delta_f|\ge\frac38|a|l$, where $l$ is its length. If also $|\Delta_e|\le|a|l/16$, which holds with probability tending to one, the brace in (1) is at least $l^2a^2\{(\frac5{16})^2-(\frac3{16})^2\}>0$, so the split at $e_0$ is a gain. So there is no such bin.
A bin with more than $rG$ cells on one side covers an interval of fixed length on which $f$ is nearly linear with slope $a$. But $\int H=\int f$, so $H_g$ also minimizes $\|H-(g-\bar e)\|$ with $\bar e$ the mean of $e$, and
$$\|H_g-f\|\le\|H_{\rm cells}-f\|+2\|e-\bar e\|\le\|H_{\rm cells}-f\|+2V_n\to0 ,$$
where $H_{\rm cells}$ has all grid points as knots. So this has probability $o(1)$.

*Conclusion.* As in GG, step 3: on $B_R^{n,+}$ for $f$ and $g$, $i$ belongs to $K_f$ and to $K_g$. On $B_R^{n,-}$ it belongs to neither. Let $R\to\infty$.

*Flat points, $f(x)>0$, $f'(x)=0$.* The share of $i$ that are knots next to a bin of more than $M$ cells is at most $2/M$. If both bins at $i$ have at most $M$ cells, (2) gives $|\delta|\le o(Mh)+CMhM_n(x)=o_P(h)$ for fixed $M$. For each of the $M^2$ pairs of sizes $\delta/h$ has a nondegenerate Gaussian limit, so this has probability $o(1)$. Hence $i$ is in neither set, up to $2/M+o(1)$ on average. (GG, Lemma B6, is the case $e=0$.)

This proves the first claim of (a). The number of bins is one plus the number of interior knots. At almost every $x$ the cell of $x$ is occupied with probability tending to one, so all but $o(G)$ bins are occupied. The last claim is GG, Theorem B, and the second follows since $\int\psi(\theta_x)>0$.

*(b)* Let $f'(x)=a\ne0$. Ask that the $j$ cells to the right of $i$, and the $j$ to the left, have $|(N-nP)|\le\frac{|a|n}{16G^2}j^2$ for all $1\le j\le rG$. By Chebyshev's inequality this fails with probability at most $\sum_jC_xG^3/(nj^3)\to0$. Then every bin of at most $rG$ cells on either side with $i$ in its interior has $|\delta|\le|a|l/16$, and as above the split at $i$ is a gain, for $f$ and for $g$. Longer bins are excluded as before. So $i\in K_f\cap K_g$.

*(c)* By compactness (a) is uniform over $T/K\le G\le KT$ for each $K$: otherwise pass to a subsequence along which $G/T$ converges. Then let $K$ grow slowly with $n$. $\square$

**Remark (why the size of the grid drops out).** For a bin of length $l$ the slope of $f$ contributes $|f'|l$ to (1), and the pilot adds $|e'|l$. **The relative error is $|e'|/|f'|$ at every length.** So a consistent slope should be enough on every grid. On finer grids what can go wrong is not the size of the perturbation but how many near ties there are, see section 5.

## 3. Fine grids: the same order

**Condition (S).** $e$ is absolutely continuous and $|e'|\le r_n+\nu_n$ with $r_n\ge0$ deterministic. Divide $[0,1]$ into intervals $j$ of length $\ell\asymp1/T$, dyadic in the fixed partition used below, and put $\bar\nu_j=\sup_j\nu_n$. Then $\|r_n\|_2\to0$ and $\ell\sum_j\bar\nu_j^2\to0$ in probability.

**Theorem 2.** Let $T\ll G\le C_0n^{3/4}$, and let the pilot satisfy (S).

* (a) There is $c>0$, depending on $f,C_0$, with $m_g\ge c\,n^{4/15}G^{1/5}$ with probability tending to one.
* (b) If $\inf f>0$, then $m_g=O_P(n^{4/15}G^{1/5})$. Here it is enough that $\|r_n\|_2=O(1)$ and $\ell\sum_j\bar\nu_j^2=O_P(1)$.

So $m_g\asymp m_f$ when $\inf f>0$. With $G\asymp n^{5/12}$ both have order $n^{7/20}$.

**Corollary 3 (kernel pilots).** Let $g_b$ be the Gaussian kernel estimate reflected at $0$ and $1$.
* If $b\to0$ and $nb^3\to\infty$, deterministic, then (S) holds, so both theorems apply. For Theorem 2(b) $b\to0$ and $nb^3\ge c$ is enough.
* The same holds for a bandwidth chosen from the data in $[b_1,b_2]$, with $b_2\to0$ and $nb_1^3\to\infty$ deterministic. By [one-rule.md](one-rule.md), Proposition 5(b), least squares cross-validation over the menu there does this for every nonuniform $f\in H^1[0,1]$.

*Proof.* The mean of $g_b'$ is $\varphi_b*\tilde f'$ with $\tilde f$ the even periodic extension, which is locally in $H^1$. Take $r_n=\sup_{b\le b_2}|\varphi_b*\tilde f'-f'|$. It is at most $2\mathcal Mf'\in L^2$ and tends to zero almost everywhere, so $\|r_n\|_2\to0$.
Let $\xi=g_b'-\mathbb Eg_b'$. On an interval of length $\ell$, $\sup\xi^2\le\frac2\ell\int\xi^2+2\ell\int\xi'^2$. With $\mathbb E\int\xi^2\le C_f/(nb^3)$ and $\mathbb E\int\xi'^2\le C_f/(nb^5)$,
$$\mathbb E\,\ell\sum_j\sup_j\xi^2\le\frac{C_f}{nb^3}\bigl(1+(nb^3)^{-2/3}\bigr).$$
The derivatives in $\log b$ obey the same bounds. So the supremum over $b\in[b',2b']$ does too, and the sum over dyadic $b'\ge b_1$ is at most $C_f/(nb_1^3)$. $\square$

## 4. Proof of Theorem 2

**The idea.** In GL the cells used to classify bins are deterministic, because the slope is. For a pilot they depend on the sample. But **the random part of its slope is described, up to a factor two, by one number for each block of length $\ell$, and there are only $e^{O(T)}$ such descriptions.** The bounds in GL for a given description fail with probability $e^{-cJ}$, $J=n^{4/15}G^{1/5}=T(G/T)^{1/5}\gg T$. So a union bound over descriptions is free. At $G\asymp T$ it would not be, but Theorem 1 covers that.

**Profiles.** $\kappa_j\ge0$ is the least integer with $\bar\nu_j\le2^{\kappa_j}$. Under the hypothesis in (b) $\ell\sum_j4^{\kappa_j}=O_P(1)$. So up to a small probability $\sum_j\kappa_j\le CT$, and there are at most $e^{CT}$ profiles $\kappa=(\kappa_j)$. Put $\phi=|f'|+r_n$ and $\Phi_\kappa(Q)=\int_Q(\phi^2+4^{\kappa(x)})dx$, $\kappa(x)=\kappa_j$ on interval $j$. By (2) adjacent bins inside $Q$ satisfy
$$|\delta|\le C\,(|Q|\,\Phi_\kappa(Q))^{1/2}.\tag{4}$$

### 4.1 Upper bound

As in GL, section 6, work on one $U$ of the fixed partition, $f_U\le f\le2f_U$. Constants may depend on $f$ and $U$. $\epsilon_0>0$ is given, and "typically" means outside an event of probability $\epsilon_0$, with constants depending on it.

**Step 1 (a curve with small energy).** *For every minimizer there is a curve $u^*$ that equals $Z$ at all its knots, such that the energies $E_j$ of $u^*$ on the blocks, apart from the short runs below, typically satisfy $\sum_jE_j\le CT$.*

Call a bin long if its length is at least $\ell$. It has no knot inside, so there $u^*$ may be anything with the right end values. Let $u^*$ come from the heights obtained by cutting the bin into pieces of lengths in $[\ell,2\ell]$. The energy per piece is at most $C(n\ell^2\int f'^2+O^2)$ with $O$ the oscillation of $Z$ on the neighbouring blocks, in natural units. The pilot does not enter.
Elsewhere $u^*=u$. A maximal run of bins that are not long, if its total length is at least $\ell$, is divided at knots into pieces $J$ of length in $[\ell,3\ell]$. On $J$ compare $H$ with one bin. By (3) with $c$ the mean of $e$ and A (2.1)
$$n\|H-f\|_{L^2(J)}^2\le C\Bigl\{n\ell^2\int_J(f'^2+e'^2)+O^2\Bigr\}.$$
As $n\ell^3\asymp1$, the sum over $J$ is at most $C\{T\int(f'^2+e'^2)+\sum O^2\}=O_P(T)$.
*Short runs*, of total length $|J|<\ell$, lie between two long bins or at an end of $U$. The same comparison leaves the noise $n(P_n-P)(J)^2/|J|$, and $J$ may be tiny. For $|J|\approx2^{-i}\ell$ it is at most $C(i+\Lambda_B)$, with $\Lambda_B$ a variable of the block having all moments bounded, by Bernstein's inequality and chaining over the $2^i$ positions. (This needs $n/G\ge n^c$.) Each block meets at most two short runs. **So a short run has energy at most $C(i+\Lambda_B)$, which may be large, but it is contained in at most two dyadic intervals of each length above $|J|$.**

**Step 2 (visited cells).** For a profile $\kappa$ and $Y=2^k$, $k\ge0$, let $\mathcal Q_Y$ be the maximal dyadic $Q\subset U$ with
$$|Q|^4\,\Phi_\kappa(Q)\le\frac{c_0Y^5f_U}{G^2n},\qquad|Q|\le\frac{c_1Ynf_U}{G^2},$$
and $v_Y$ the number of them that contain a knot. *Typically, for all minimizers and with $\kappa$ the true profile,*
$$\sum_{k\ge0}(v_{2^k}-1)_+\le CJ.\tag{5}$$

*Cells of length at least $\ell$.* There are at most $\min(CT,|\mathcal Q_Y|)$, and by the maximal inequality for $\phi^2+4^\kappa\in L^1$, $|\mathcal Q_Y|\le1+CY^{-1}\{(G^2n)^{1/5}+G^2/n\}$, with $|\mathcal Q_Y|=1$ for large $Y$. So they add at most $CT\log(2+G/T)=o(J)$.

*Cells shorter than $\ell$.* Such a cell lies in one block $j$, and **given $k=\kappa_j$ it is deterministic**. Bisect the block while the node $B'$ has energy above one and lies in no single cell. At depth $i$ at most $C\{\sum E_j+T\}+CT=O_P(T)$ nodes are used, the last $CT$ for the short runs. (Below the length of a short run its energy counts as usual. It adds at most $C(i'+\Lambda_B)$ nodes at each depth $i\ge i'$, where $2^{-i'}\ell$ is its length. So $O_P((i+1)T)$ is a bound in all cases.)
On a final node GL, Lemma 2, applies to the cells of level $k$. As in GL, Lemma 3(i), (ii), the visited cells number at most
$$R_{B',k}\,Y^{-1/2}\,C\Bigl\{|B'|^{2/5}(G^2n)^{1/10}\Bigl(\int_{B'}\phi^2+4^k|B'|\Bigr)^{1/10}+|B'|^{1/2}Gn^{-1/2}\Bigr\}=:R_{B',k}Y^{-1/2}\Psi_k(B').$$
The moments of $R_{B',k}$ are bounded uniformly in $k$. So $R^*_{B'}=\sup_k2^{-k/10}R_{B',k}$ has bounded moments. It does not depend on the profile. By Hölder's inequality the total is at most
$$CY^{-1/2}\sum_i\bigl(O_P((i+1)T)\bigr)^{3/4}\Sigma_i^{1/4},\qquad\Sigma_i=\sum_{B'\text{ at depth }i}R^{*4}_{B'}4^{\kappa/5}\Psi_\kappa(B')^4 .$$
$\Psi_\kappa^4$ is at most a constant times the sum of three terms. We have $4^{\kappa/5}\le4^{3\kappa/5}$ throughout.

* Third term, $|B'|^2G^4n^{-2}$: with the weight $4^{\kappa/5}$ the sum is $O_P(2^{-i}\,G^4/(Tn^2))$.
* Second term, $(G^2n)^{2/5}|B'|^24^{2\kappa/5}$. By Hölder with exponents $\frac52,\frac53$
$$\sum_{B'}R^{*4}4^{3\kappa/5}\le\Bigl(\sum_{B'}R^{*10}\Bigr)^{2/5}\Bigl(\sum_{B'}4^\kappa\Bigr)^{3/5}=O_P(2^iT),$$
  so it adds $O_P(2^{-i}(G^2n)^{2/5}/T)=O_P(2^{-i}T^{1/5}G^{4/5})$.
* First term, $(G^2n)^{2/5}|B'|^{8/5}(\int_{B'}\phi^2)^{2/5}$. Hölder with exponents $5,\frac{5}{2},\frac52$ for $4^{\kappa/5}$, $(\int_{B'}\phi^2)^{2/5}$, $R^{*4}$ gives $O_P\{(G^2n)^{2/5}(2^{-i}\ell)^{8/5}(2^iT)^{3/5}\}=O_P(2^{-i}T^{1/5}G^{4/5})$.

(The means are uniform in $i$ up to $(i+1)^2$, which $2^{-i/4}$ absorbs.) So the sum over $i$ is $O_P\{T^{3/4}(T^{1/5}G^{4/5})^{1/4}+T^{3/4}GT^{-1/4}n^{-1/2}\}=O_P(J+Gn^{-1/3})=O_P(J)$, using $T^{4/5}G^{1/5}=J$ and $G\le C_0n^{3/4}$. Sum over $Y$. $\square$

**Step 3 (union bound).** Fix a profile. The cells are then deterministic. By (4) and the local limit theorem the computation GL (7) holds with $\Phi_\kappa$ in place of $F_Q$ and other absolute constants $c_0,c_1$: a triple of consecutive knots of level $k$ has weight at most $\frac1{16}$ if $k=0$ and $C2^{5k/2}$ otherwise. So the mean number of chains with $m$ bins, sum of levels at most $s$ and satisfying (4) is at most $G^{C_f}e^{Cs-2m}$, as in GL (8).
**Sum over the $e^{CT}$ profiles and pass from the Poisson model to the sample at the cost $C\sqrt n$.** With $s=CJ$ from (5) and $m\ge\Lambda s$ the result is at most $\sqrt n\,G^{C_f}e^{CT-m}\to0$, because $J/T\to\infty$ and $J/\log n\to\infty$. So typically $m_g\le C\Lambda J$. $\square$

### 4.2 Lower bound

This is GL, section 7, on finitely many intervals $U$ on which $f\asymp f_U$ and $f'$ is close to $s_U\ne0$ outside a small share $\varpi$. Now (S) holds with limits zero. $w=Mw_U$, $w_U\asymp(G^2n)^{-1/5}$ and $\ell$ are as there. In step 1 of 4.1 let long mean longer than $R\ell$, and compare with partitions into bins of length about $\ell$. The error in (3) is then at most $CR^2T\int e'^2=o_P(T)$. **So the energy bound has a constant that does not depend on $R$ or the pilot.**

* *Long bins.* By A, Lemma 2 (which uses $\|e'\|_1\to0$ only, with the midpoint rounded to the grid), bins longer than $R\ell$ that meet the good set, away from a set of points of measure $o(1)$, fill at most a share $CR^{-2}$.
* *Tube mass, step 1.* The fit to the pilot has the same Brownian local limit as the oracle. Between knots $p<q$ at distance at most $R\ell$, (3) changes the comparison of costs by at most $C_R\{T\int_p^qe'^2\}^{1/2}$ times the root of the energy. This tends to zero at a random place, as $\int e'^2\to0$. So the optimality step in Proposition 5 of [limit-theorem.md](limit-theorem.md) has the same limit, and the ground state is unique. The passage to small widths, Corollary 4 of [mean-constant.md](mean-constant.md), is uniform over all curves of given energy and does not see the pilot.
* *Bad points.* Remove the points $x$ where the maximal function of $r_n$ exceeds $\varpi|s_U|$. This set is deterministic with measure $o(1)$, so by GL, Lemma 1, it holds a negligible part of the tube mass. Remove also all blocks within $R\ell$ of an interval $j$ with $\bar\nu_j>\varpi|s_U|$. By (S) these are $o_P(T)$ blocks. They are chosen by the data, and the Hölder sum over blocks in GL, step 2, second item, shows that they hold a negligible part too.
* *Profitable points, step 3.* Let $x$ be a remaining active point and $y\in[x+\frac w2,x+w]$. For the split of its bin at $y$, $|\Delta_e|\le C\varpi|s_U|\cdot|{\rm bin}|\le\frac14|\Delta_f|$. So by (1) it is a gain whenever $0<\sigma z<\frac12|s_U|w^2$. **This condition does not involve the pilot.** Its conditional probability given the past is at least $p_0>0$ for $M$ large, as before.
* *Union bound, step 4.* Whether $x$ is active and remains depends on the past, on the deterministic set, on which blocks are bad, and on the profile. Fix the last two. This costs a factor $e^{CT}=e^{o(J)}$. The rest is GL, step 4, with (4) in place of GL (2) and (5) in place of Lemma 3. $\square$

**Where independence would have helped.** Only the profile is random. For a pilot from another sample Theorem 2 holds by conditioning, with $\|e'\|_2\to0$ alone.

**What (S) excludes.** A pilot with $\|g'-f'\|_2\to0$ whose errors sit at scale $w\ll\ell$ exactly where $Z$ is close to $u$. The tube has measure of order $(G/T)^{-1/5}\to0$, so this is possible. I do not know whether the order can fail then.

## 5. Open: ratio one on fine grids

**Conjecture.** Under (S) $m_g/m_f\to1$ uniformly over $G\ge T$.

*What supports it.* Theorem 1, the limit at $G\gg n^2$, and the remark in section 2: the perturbation relative to the cost of a local decision is $|e'|/|f'|$ on every grid.

*What is missing.* On fine grids a local decision involves few candidates within $w^2$ of a zero of the limit curve (GG, 5.5). A small change of all costs moves the optimal chain only near ties. **How often ties occur, and how far a changed decision propagates, is the open lemma of GG, 5.5: the least cost $e(\beta)$ of the limit problem must be differentiable at $\beta=0$.** If minimal costs converge, with a small charge $\beta$ per knot, then for both fits
$$e'(0+)\le\liminf\frac{m}{J}\le\limsup\frac mJ\le e'(0-),$$
up to normalization, because the pilot changes the minimal costs by a factor $1+o(1)$. So that one lemma would give the constant for the oracle, the same constant for the pilot, and the ratio.

**The numbers** ([script and output](../sim/grid_pilot/)). $f=1+\frac12\cos\pi x$, exact minimizers for the same sample, reflected Gaussian pilot, few replications for large $G$. "Moved" is the size of $K_g\triangle K_f$ over the sum of the two sizes.

| $n$ | $G/T$ | ratio, $nb^3=5$ | ratio, $nb^3=50$ | moved, $nb^3=50$ |
|---|---|---|---|---|
| $10^6$ | 2 | 1.063 | 1.016 | 0.08 |
| $10^6$ | 8 | 1.092 | 1.022 | 0.21 |
| $10^6$ | 32 | 1.129 | 1.032 | 0.38 |
| $10^6$ | 128 | 1.159 | 1.033 | 0.48 |
| $10^6$ | 256 | 1.179 | 1.052 | 0.56 |
| $10^8$ | 4 | 1.084 | 1.027 | 0.15 |
| $10^8$ | 16 | 1.123 | 1.040 | 0.30 |
| $10^8$ | 64 | 1.154 | 1.034 | 0.46 |
| $10^8$ | 128 | 1.155 | 1.047 | 0.56 |

* The ratio falls towards one as $nb^3$ grows, on every grid tried.
* **At fixed $nb^3$ the excess grows with $G$, by a factor of about three over the range.** The heuristic excess $(nb^3)^{-4/15}$ of one-rule.md, section 7, does not contain $G$. It gives a factor $1.85$ between the two columns, the table about 3 to 5.
* **The cuts are a different matter.** At $G=256T$ more than half of them have moved while the count is off by 5%. So the first claim of Theorem 1(a) may well fail to be uniform in $G$. If the ratio does tend to one uniformly, it is not because the cuts agree. The table does not decide whether the moved share levels off below one.

**Next.**
1. The lemma on the limit problem. It is about one explicit optimization over a Poisson process and involves no density or pilot.
2. The normal density on the grid of the paper. Section 4 should work on the shells of GL, Proposition 4, as long as $nfb$ is large. Beyond that the pilot noise needs its own estimate. Not written.
3. A referee for section 4, above all step 1 (short runs) and step 2 (the supremum over $k$).
