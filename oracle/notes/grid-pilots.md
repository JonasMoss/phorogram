# The bin count of a pilot on every grid

**Status.** Refereed by two independent agents ([report](../reviews/grid-pilots-referee.md)), not read by a human. The repairs are in the text and were not reread. **Theorem 1 is proved in Lean**, in [GridPilot](../lean/GridPilot.lean), except for the remark on cell averages. **Corollary 3 is proved in Lean**, in [KernelSlope](../lean/KernelSlope.lean), and for cross-validation in [PilotCv](../lean/PilotCv.lean). **Theorem 2(b) is proved in Lean**, in [PilotFine](../lean/PilotFine.lean). **Theorem 2(a) is proved in Lean** for $f>0$ on $[0,1]$, in [PilotLower](../lean/PilotLower.lean), in a weaker form: for each $\delta$ there is a $c$ such that the bound fails with probability at most $\delta$ for large $n$. One $c$ with probability tending to one, and densities with zeros, are on paper only. Theorem 1 is short and self-contained given Theorem B of [grid-general.md](grid-general.md). Theorem 2 modifies the proof of Theorem 2 in [grid-law.md](grid-law.md), and only what changes is written. Section 5 is open.
GL = grid-law.md, GG = grid-general.md, A = [attainment.md](attainment.md).

**Question.** On a grid of $G$ cells, $n^{1/3}\lesssim G\le C_0n^{3/4}$, the oracle uses about $n^{4/15}G^{1/5}$ bins if $\inf f>0$. Does the fit to a pilot, made from the same sample, use as many? Is the ratio of the two counts close to one on every grid?

**Answer.** Let $T=n^{1/3}$, $f$ a density on $[0,1]$, $f'$ the slope to be estimated.

| Grid | Pilot against oracle | Needs | Status |
|---|---|---|---|
| $G\asymp T$ | the same cuts up to $o(m_f)$, ratio $\to1$ | $f>0$ a.e. | Theorem 1(a), Lean |
| $1\ll G\ll T$ | the same | $f'\ne0$ a.e., false otherwise | Theorem 1(b), Lean |
| $T\ll G\le C_0n^{3/4}$ | the same order $n^{4/15}G^{1/5}$ | $\inf f>0$, condition (S) | Theorem 2, Lean |
| the same | ratio $\to1$ | $G\le n^{1/3+c_0}$, $f\in C^1$, $\inf f,\inf\lvert f'\rvert>0$, slope error below a power of $T/G$ | [ratio-one.md](ratio-one.md), Theorem 1 |
| the same | ratio $\to1$ | reflected Gaussian pilot under [the first row of the grid comparison](ratio-one-general.md) | [Theorem 1, Lean](../lean/GridCounts/RatioOne.lean) |
| $n^{3/4}\ll G\le Cn^2$ | least count at most $Cn^{4/15}G^{1/5}$ in mean | $f$ Lipschitz, $\inf f>0$ | [normal-grid-count.md](normal-grid-count.md), Corollary 3. Lower bound and ratio open |
| $G\gg n^2$ | ratio $\to1$, both $\sim\kappa I(f)n^{2/3}$ | see A | A, section 8 (a sketch) |

Of the pilot Theorem 1 needs only a consistent slope. How it uses the sample does not matter.

## 1. Setting

$f\in H^1[0,1]$ is not uniform. $h=1/G$. $g$ is a pilot, $e=g-f$. $K_g$ is the set of knots of a histogram minimizing $\int(H-g)^2$ among those on the grid with empirical bin masses, and $K_f$ the same for the oracle. $m_g,m_f$ are the numbers of occupied bins. Statements hold for all choices of minimizers at once.
**Only the cell averages of $g$ matter**, because $H$ is constant on cells.

For adjacent intervals $I_1,I_2$ inside one bin or forming two bins let $D_i=(P_n-P)(I_i)/|I_i|$, $\delta=D_2-D_1$, and let $\Delta_f,\Delta_e$ be the differences of the means of $f,e$ (second minus first). Splitting lowers $\int(H-g)^2$ by
$$\frac{|I_1||I_2|}{|I_1|+|I_2|}\,\bigl\{(\Delta_f+\Delta_e)^2-(\delta-\Delta_e)^2\bigr\}.\tag{1}$$
*Proof.* The heights differ by $d=\Delta_f+\delta$, the means of $g$ by $\Delta_g=\Delta_f+\Delta_e$, and the gain is the prefactor times $2d\Delta_g-d^2=\Delta_g^2-(d-\Delta_g)^2$. $\square$

So adjacent bins of a minimizer satisfy
$$|\delta|\le|\Delta_f|+2|\Delta_e|,\qquad|\Delta_e|\le\operatorname{Var}_{I_1\cup I_2}(e) .\tag{2}$$
For any partition into intervals with the same end knots and any constant $c$ (A, section 2)
$$L_g(H)-L_g(H')=L_f(H)-L_f(H')-2\int(H-H')(e-c).\tag{3}$$

## 2. Coarse grids: the pilot finds the same cuts

**Theorem 1.** Let $e$ have total variation $V_n\to0$ in probability. This holds if $g$ is absolutely continuous and $\int|g'-f'|\to0$ in probability. Let $f>0$ almost everywhere. $\psi$ is the function of GG, Theorem B, with $\psi(0)=0$, and $\theta_x=f'(x)^2/(\lambda^3f(x))$.

* (a) If $G/T\to\lambda\in(0,\infty)$ then
$$\frac{\#(K_g\,\triangle\,K_f)}{m_f}\to0,\qquad\frac{m_g}{m_f}\to1,\qquad\frac{m_g}G\to\int_0^1\psi(\theta_x)\,dx\quad\text{in probability}.$$
* (b) If $G\to\infty$, $G/T\to0$ and $f'\ne0$ almost everywhere, then all but $o(G)$ grid points are in $K_g$ and in $K_f$, and $m_g/m_f\to1$.
* (c) There are $\Lambda_n\to\infty$, depending on $f$ and on the rate at which $V_n\to0$ in probability, such that for the first two limits in (a) and every $\epsilon>0$ the largest probability of a deviation above $\epsilon$, over single grids with $T/\Lambda_n\le G\le\Lambda_nT$, tends to zero. (This does not cover a $G$ chosen from the sample.)

*Only cell averages enter, so $V_n$ may be replaced by the variation $\sum_i|\bar e_{i+1}-\bar e_i|$ of the cell averages of $e$.* This covers step pilots on a mesh much finer than the grid.

*Proof.* Let $x$ be uniform on $[0,1]$ and independent of the sample. The share of grid points with a property is the conditional probability that the grid point $i$ next to $x$ has it. So for (a) it suffices that the joint probability, over $x$ and the sample, that exactly one of $i\in K_g$, $i\in K_f$ holds tends to zero. Below, $o_P$ and $O_P$ refer to this joint law. (Division by $G$ or by $m_f$ is the same here, as $m_f/G$ has a positive limit.)

*The error of the pilot at $x$.* Let $M_n(x)$ be the supremum of $|I|^{-1}\operatorname{Var}_I(e)$ over intervals $I\ni x$ with $|I|\ge h$. By the maximal inequality $|\{M_n>\gamma\}|\le CV_n/\gamma$. So $M_n(x)\to0$ in probability. **No independence is used.** For adjacent $I_1,I_2$ whose union $I$ has length at least $2h$ and lies within $C|I|$ of $x$, $|\Delta_e|\le C|I|M_n(x)$.

*The window, $f'(x)=a\ne0$.* Take $R$, $M=R^2$ and the events $B_R^{n,\pm}$ of GG, Proposition B4. They are finitely many strict inequalities between costs $nL_f$ of chains on a window $W$ of at most $2(R+M)$ cells. On $W$, with $c$ the mean of $e$, $|e-c|\le C|W|M_n(x)$ and $|H-H'|\le O_R(h)+O_{P,R}(\sqrt{G/n})=O_{P,R}(h)$. By (3) replacing $f$ by $g$ changes each difference of costs by at most
$$n\,|W|\cdot O_{P,R}(h)\cdot C|W|M_n(x)=O_{P,R}(nh^3)\,M_n(x)=o_P(1).$$
The limits of the costs satisfy exactly one of the two systems of strict inequalities up to probability $\epsilon_R\to0$. So up to probability $\epsilon_R+o(1)$ the costs for $f$ and for $g$ both satisfy the system $B_R^+$, or both satisfy $B_R^-$.

*Long bins.* Let a bin have the grid point $e_0$, $|e_0-i|\le R$, in its interior, more than $M$ cells, and at most $rG$ on either side of $e_0$. On the event $\mathcal F$ of GG, step 2, which fails with probability at most $C/R+o(1)$, $|\delta|\le|a|l/8$ and $|\Delta_f|\ge\frac38|a|l$, where $l$ is its length. If also $|\Delta_e|\le|a|l/16$, which holds with probability tending to one, the brace in (1) is at least $l^2a^2\{(\frac5{16})^2-(\frac3{16})^2\}>0$, so the split at $e_0$ is a gain. So there is no such bin.
A bin with more than $rG$ cells on one side covers an interval of fixed length on which $f$ is nearly linear with slope $a$. But $\int H=\int f$, so $H_g$ also minimizes $\|H-(g-\bar e)\|$ with $\bar e$ the mean of $e$, and
$$\|H_g-f\|\le\|H_{\rm cells}-f\|+2\|e-\bar e\|\le\|H_{\rm cells}-f\|+2V_n\to0 ,$$
where $H_{\rm cells}$ has all grid points as knots. So this has probability $o(1)$.

*Conclusion.* As in GG, step 3: on $B_R^{n,+}$ for $f$ and $g$, $i$ belongs to $K_f$ and to $K_g$. On $B_R^{n,-}$ it belongs to neither. Let $R\to\infty$.

*Flat points, $f(x)>0$, $f'(x)=0$.* For each minimizer the share of $i$ that are knots next to a bin of more than $M$ cells is at most $2/M$. If both bins at $i$ have at most $M$ cells, (2) gives $|\delta|\le o(Mh)+CMhM_n(x)=o_P(h)$ for fixed $M$. For each of the $M^2$ pairs of sizes $\delta/h$ has a nondegenerate Gaussian limit, so the event that this holds for some pair, which does not depend on the minimizer, has probability $o(1)$. Hence $i$ is in neither set, up to $2/M+o(1)$ on average. (GG, Lemma B6, is the case $e=0$.)

This proves the first claim of (a). The number of bins is one plus the number of interior knots. At almost every $x$ the cell of $x$ is occupied with probability tending to one, so all but $o(G)$ bins are occupied. The last claim is GG, Theorem B, and the second follows since $\int\psi(\theta_x)>0$.

*(b)* Let $f'(x)=a\ne0$. Ask that the $j$ cells to the right of $i$, and the $j$ to the left, have $|(N-nP)|\le\frac{|a|n}{16G^2}j^2$ for all $1\le j\le rG$. By Chebyshev's inequality this fails with probability at most $\sum_jC_xG^3/(nj^3)\to0$. Then every bin of at most $rG$ cells on either side with $i$ in its interior has $|\delta|\le|a|l/16$, and as above the split at $i$ is a gain, for $f$ and for $g$. Longer bins are excluded as before. So $i\in K_f\cap K_g$.

*(c)* By compactness (a) is uniform over $T/K\le G\le KT$ for each $K$: otherwise pass to a subsequence along which $G/T$ converges. Then let $K$ grow slowly with $n$. $\square$

**The Lean proof.** Check with `lake build GridPilot` and `lake env lean oracle/lean/GridPilotCheck.lean`. Only the three standard axioms are used. `pilot_critical` and `pilot_critical_limit` are (a), `pilot_coarse` is (b), `pilot_uniform` is (c), and `slopeConsistent_of_integral` says that $\int|g'-f'|\to0$ in probability is enough. The pilot is continuous on $[0,1]$. It need not be measurable in the sample.
The proof is simpler than the one above in one place. *No maximal inequality is needed.* The bins of one fit are disjoint, so the bins with $\operatorname{Var}_I(e)>|I|/k$ have total length at most $kV_n$. Likewise at most $2k^2V_nG$ grid points have a window of $k$ cells on each side on which $e$ varies by more than $h/k$. This count holds for every sample and every fit. It gives more than the theorem says: for each $\epsilon$ there is $\eta>0$ such that, with probability at least $1-\epsilon$ for large $n$, *all* continuous $g$ with $\operatorname{Var}(g-f)\le\eta$ have the same cuts up to $\epsilon G$ of them (`cuts_same`).
Part (b) does not need $f>0$ as a condition: at a zero inside the interval $f'=0$ if it exists, so $f'\ne0$ almost everywhere implies it.

**Flat pieces when $G\ll T$.** In (b) $f'\ne0$ cannot be dropped. Let $f$ be constant on $[0,\frac12]$ with positive slope after, and take the reflected kernel pilot with $nb^3\to\infty$ and $b\ll1/G$. On the flat part $\Delta_f=0$. The cell means of the pilot follow those of the sample, so $\Delta_e\approx\delta$ and the brace in (1) is about $+\delta^2$. For the oracle it is $-\delta^2$.
**The pilot takes the noise of the cells for structure and cuts, the oracle does not.** At $G=n^{1/5}$, $nb^3=\log n$ the ratio of the counts rises from about 1.5 at $n=10^6$ to 1.9 at $n=10^{14}$ ([script](../sim/grid_pilot/flat.py), [output](../sim/grid_pilot/flat.txt)). At $G\asymp T$ this does not happen, because there $\delta$ is of order $h$ and $\Delta_e=o(h)$.

**Remark (why the size of the grid drops out).** For a bin of length $l$ the slope of $f$ contributes $|f'|l$ to (1), and the pilot adds $|e'|l$. **Where $f'\ne0$ the relative error is $|e'|/|f'|$ at every length.** On finer grids what can go wrong is not the size of the perturbation but how many near ties there are, see section 5.

## 3. Fine grids: the same order

**Condition (S).** $e$ is absolutely continuous and $|e'|\le r_n+\nu_n$ with $r_n\ge0$ deterministic. Divide $[0,1]$ into intervals $j$ of length $\ell\asymp1/T$, dyadic in the fixed partition used below, and put $\bar\nu_j=\sup_j\nu_n$. (The choice of the intervals does not matter: a supremum over one is at most the largest over boundedly many of another family.) Then $\|r_n\|_2\to0$ and $\ell\sum_j\bar\nu_j^2\to0$ in probability.

**Theorem 2.** Let $T\ll G\le C_0n^{3/4}$, and let the pilot satisfy (S).

* (a) There is $c>0$, depending on $f,C_0$, with $m_g\ge c\,n^{4/15}G^{1/5}$ with probability tending to one.
* (b) If $\inf f>0$, then $m_g=O_P(n^{4/15}G^{1/5})$. Here it is enough that $\|r_n\|_2=O(1)$ and $\ell\sum_j\bar\nu_j^2=O_P(1)$.

So $m_g\asymp m_f$ when $\inf f>0$. With $G\asymp n^{5/12}$ both have order $n^{7/20}$.

**Corollary 3 (kernel pilots).** Let $g_b$ be the Gaussian kernel estimate reflected at $0$ and $1$.
* If $b\to0$ and $nb^3\to\infty$, deterministic, then (S) holds, so both theorems apply to the densities they allow. For Theorem 2(b) $b\to0$ and $nb^3\ge c$ is enough.
* The same holds for a bandwidth chosen from the data in $[b_1,b_2]$, with $b_2\to0$ and $nb_1^3\to\infty$ deterministic. By [one-rule.md](one-rule.md), Proposition 5(b), least squares cross-validation over the menu there does this for every nonuniform $f\in H^1[0,1]$.

*Proof.* The mean of $g_b'$ is $\varphi_b*\tilde f'$ with $\tilde f$ the even periodic extension, which is locally in $H^1$. Take $r_n=\sup_{b\le b_2}|\varphi_b*\tilde f'-f'|$. It is at most $2\mathcal Mf'\in L^2$ and tends to zero almost everywhere, so $\|r_n\|_2\to0$.
Let $\xi=g_b'-\mathbb Eg_b'$ and let $\nu_n$ be the supremum of $|\xi|$ over $b\in[b_1,b_2]$. (Cross-validation leaves the range with probability tending to zero. There put $\nu_n=|e'|$.) On an interval of length $\ell$, $\sup\xi^2\le\frac2\ell\int\xi^2+2\ell\int\xi'^2$. With $\mathbb E\int\xi^2\le C_f/(nb^3)$ and $\mathbb E\int\xi'^2\le C_f/(nb^5)$,
$$\mathbb E\,\ell\sum_j\sup_j\xi^2\le\frac{C_f}{nb^3}\bigl(1+(nb^3)^{-2/3}\bigr).$$
The derivatives in $\log b$ obey the same bounds. So the supremum over $b\in[b',2b']$ does too, and the sum over dyadic $b'\ge b_1$ is at most $C_f/(nb_1^3)$. $\square$

**In Lean.** Check with `lake build KernelSlope` and `lake env lean oracle/lean/KernelSlopeCheck.lean`. `kernel_condS_data` is (S) for a bandwidth chosen from the sample in $[b_1,b_2]$, `kernel_tight` the case $nb^3\ge c$. With Theorem 1 it gives `kernel_cuts`: on a grid $G/T\to\lambda$, with probability tending to one, the kernel pilots with *all* $b\in[b_1,b_2]$ at once have the oracle's cuts up to $\epsilon m_f$, and its count up to a factor $1\pm\epsilon$.

**Cross-validation in Lean.** Check with `lake build PilotCv` and `lake env lean oracle/lean/PilotCvCheck.lean`. The bandwidth minimizes the least squares criterion over $2^{-j}$, $0\le j\le\log_2n$, and the results hold for all minimizers at once. `cv_range`: for $f$ not uniform they stay in a range $[b_1,b_2]$ as above with probability tending to one. `cv_cuts`: so the pilot, with nothing left to choose, has the cuts and the count of the oracle on grids $G/T\to\lambda$, for $f>0$ almost everywhere and not uniform. `cv_upper`: the upper bound of Theorem 2(b), for $f>0$ on $[0,1]$.
* Second moments and Markov's inequality are enough for this. The higher moment inequalities in the proof of Proposition 5(b) are needed only for its rate $O(n^{-D})$, which is not in Lean.
* The uniform density has no such $b_2$, but its slope has no bias at any $b$. So (S) holds for it too (`cv_condS`).

**Theorem 2(b) in Lean.** Check with `lake build PilotFine` and `lake env lean oracle/lean/PilotFineCheck.lean`. `pilot_upper_probability` is (b), `kernel_upper` is the case of kernel pilots with $b\to0$, $nb^3\ge c>0$, and `pilot_vs_oracle` says $m_g\le Cm_f$ for all minimizers of both.
* *The pilot need not be close to $f$.* It is enough that $\|r_n\|_2=O(1)$ and that the $\bar\nu_j$ have bounded mean square. So on these grids a pilot can only have too many bins, by more than a constant factor, if its slope is too large.
* $G\ge T$ is enough for the upper bound, $G\gg T$ is not needed.
* The bound holds in mean, with one random variable for all pilots with given $r$ and bound on the mean square of the $\bar\nu_j$ (`pilot_upper_all`).
* The union over profiles is needed only for the number of chains. In step 2 one Hölder bound covers all sets of blocks of a given share, so there is no sum over $\kappa$.

**Theorem 2(a) in Lean.** Check with `lake build PilotLower` and `lake env lean oracle/lean/PilotLowerCheck.lean`. Let $f\in H^1[0,1]$ be positive on $[0,1]$ and not uniform. `condS_order`: for each $\delta>0$ there are $c,C>0$ such that for large $n$ and every $G$ with $T\le G\le En^{3/4}$ the counts of all best fits to the pilot lie between $c\,n^{4/15}G^{1/5}$ and $C\,n^{4/15}G^{1/5}$, up to probability $\delta$. `condS_vs_oracle`: so $m_g$ and $m_f$ are within a constant factor. `cv_both`: this holds for the kernel pilot with a cross-validated bandwidth.
* $G\ge T$ is enough. For $G\le DT$ the bound follows from Theorem 1(c).
* The proof is not the one in 4.2. It adapts the Lean proof for the oracle and does not use the Brownian limit or the ground state argument. So those steps of 4.2 are not verified.
* The loss of the pilot's fit against $f$ need not be $O(T)$ in total. Let $e'=-f'$ on an interval of length $w_n\to0$ on which $f'\approx a\ne0$. There the pilot is constant and the loss is about $na^2w_n^3/12$. This agrees with (S) and can be much larger than $n^{4/15}G^{1/5}$. So the loss is counted only near the blocks that are used.

## 4. Proof of Theorem 2

**The idea.** In GL the cells used to classify bins are deterministic, because the slope is. For a pilot they depend on the sample. But **the random part of its slope is described, up to a factor two, by one number for each block of length $\ell$, and there are only $e^{O(T)}$ such descriptions.** The bounds in GL for a given description fail with probability $e^{-cJ}$, $J=n^{4/15}G^{1/5}=T(G/T)^{1/5}\gg T$. So a union bound over descriptions is free. At $G\asymp T$ it would not be, but Theorem 1 covers that.

**Profiles.** $\kappa_j\ge0$ is the least integer with $\bar\nu_j\le2^{\kappa_j}$. Under the hypothesis in (b) $\ell\sum_j4^{\kappa_j}=O_P(1)$. So up to a small probability $\sum_j\kappa_j\le CT$, and $\kappa$ lies in the deterministic set $\mathcal K$ of profiles with $\sum_j\kappa_j\le CT$, $\ell\sum_j4^{\kappa_j}\le C$, which has at most $e^{CT}$ elements. Put $\phi=|f'|+r_n$ and $\Phi_\kappa(Q)=\int_Q(\phi^2+4^{\kappa(x)})dx$, $\kappa(x)=\kappa_j$ on interval $j$. By (2) adjacent bins inside $Q$ satisfy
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
$v_Y$ the number of them that contain a knot, and $N_Y\le\min(CT,|\mathcal Q_Y|)$ the number of cells of length at least $\ell$. *Typically, for all minimizers, all $Y$ and with $\kappa$ the true profile,*
$$v_Y\le N_Y+K\,Y^{-3/8}J,\qquad\sum_{k\ge0}(N_{2^k}-1)_+\le CT\log(2+G/T)=o(J).\tag{5}$$
In particular $\sum_k(v_{2^k}-1)_+\le CJ$.

*Cells of length at least $\ell$.* There are at most $\min(CT,|\mathcal Q_Y|)$, and by the maximal inequality for $\phi^2+4^\kappa\in L^1$, $|\mathcal Q_Y|\le1+CY^{-1}\{(G^2n)^{1/5}+G^2/n\}$, with $|\mathcal Q_Y|=1$ for large $Y$. This gives the second part of (5).

*Cells shorter than $\ell$.* Such a cell lies in one block $j$, and **given $k=\kappa_j$ it is deterministic**. Bisect the block while the node $B'$ has energy above one and lies in no single cell. At depth $i$ at most $C\{\sum E_j+T\}+CT=O_P(T)$ nodes are used, the last $CT$ for the short runs. (Below the length of a short run its energy counts as usual. It adds at most $C(i'+\Lambda_B)$ nodes at each depth $i\ge i'$, where $2^{-i'}\ell$ is its length. So $O_P((i+1)T)$ is a bound in all cases.)
On a final node GL, Lemma 2, applies to the cells of level $k$. As in GL, Lemma 3(i), (ii), the visited cells number at most
$$R_{B',k}\,Y^{-1/2}\,C\Bigl\{|B'|^{2/5}(G^2n)^{1/10}\Bigl(\int_{B'}\phi^2+4^k|B'|\Bigr)^{1/10}+|B'|^{1/2}Gn^{-1/2}\Bigr\}=:R_{B',k}Y^{-1/2}\Psi_k(B').$$
Replace $Y^{-1/2}$ by $Y^{-3/8}$, so that one variable $R_{B',k}$ serves all $Y$. A final node inside one cell adds at most one and is charged to its parent $B''$, where $\Psi_k(B'')Y^{-1/2}\ge c$. The moments of $R_{B',k}$ are bounded uniformly in $k$. So $R^*_{B'}=\sup_k2^{-k/10}R_{B',k}$ has bounded moments. It does not depend on the profile. By Hölder's inequality the total is at most
$$CY^{-3/8}\sum_i\bigl(O_P((i+1)T)\bigr)^{3/4}\Sigma_i^{1/4},\qquad\Sigma_i=\sum_{B'\text{ at depth }i}R^{*4}_{B'}4^{\kappa/5}\Psi_\kappa(B')^4 .$$
$\Psi_\kappa^4$ is at most a constant times the sum of three terms. We have $4^{\kappa/5}\le4^{3\kappa/5}$ throughout.

* Third term, $|B'|^2G^4n^{-2}$: with the weight $4^{\kappa/5}$ the sum is $O_P(2^{-i}\,G^4/(Tn^2))$.
* Second term, $(G^2n)^{2/5}|B'|^24^{2\kappa/5}$. By Hölder with exponents $\frac52,\frac53$
$$\sum_{B'}R^{*4}4^{3\kappa/5}\le\Bigl(\sum_{B'}R^{*10}\Bigr)^{2/5}\Bigl(\sum_{B'}4^\kappa\Bigr)^{3/5}=O_P(2^iT),$$
  so it adds $O_P(2^{-i}(G^2n)^{2/5}/T)=O_P(2^{-i}T^{1/5}G^{4/5})$.
* First term, $(G^2n)^{2/5}|B'|^{8/5}(\int_{B'}\phi^2)^{2/5}$. Hölder with exponents $5,\frac{5}{2},\frac52$ for $4^{\kappa/5}$, $(\int_{B'}\phi^2)^{2/5}$, $R^{*4}$ gives $O_P\{(G^2n)^{2/5}(2^{-i}\ell)^{8/5}(2^iT)^{3/5}\}=O_P(2^{-i}T^{1/5}G^{4/5})$.

(The means are uniform in $i$ up to $(i+1)^2$, which $2^{-i/4}$ absorbs.) So the sum over $i$ is $O_P\{T^{3/4}(T^{1/5}G^{4/5})^{1/4}+T^{3/4}GT^{-1/4}n^{-1/2}\}=O_P(J+Gn^{-1/3})=O_P(J)$, using $T^{4/5}G^{1/5}=J$ and $G\le C_0n^{3/4}$. $\square$

*Under (S) $K$ is bounded by a constant $K_0$ with probability tending to one*, and so are the constants in step 1. Indeed $\ell\sum_j4^{\kappa_j}\le|U|+4\ell\sum_j\bar\nu_j^2\le2|U|$ with probability tending to one. $R^*_{B'}$ depends on the counts in $B'$ only, so at each depth these variables are independent, and by Chebyshev's inequality $\sum R^{*10}$ is at most twice its mean bound except with probability $C/(2^iT)$. $\sum O^2$ and $\sum\Lambda_B$ are sums over blocks with finite range. The transfer to the sample costs a constant factor. This is needed in 4.2, where one constant $c$ must work with probability tending to one.

**Step 3 (union bound).** Fix a profile. The cells are then deterministic. By (4) and the local limit theorem the computation GL (7) holds with $\Phi_\kappa$ in place of $F_Q$ and other absolute constants $c_0,c_1$: a triple of consecutive knots of level $k$ has weight at most $\frac1{16}$ if $k=0$ and $C2^{5k/2}$ otherwise. So the mean number of chains with $m$ bins, sum of levels at most $s$ and satisfying (4) is at most $G^{C_f}e^{Cs-2m}$, as in GL (8).
**Sum over the $e^{CT}$ profiles and pass from the Poisson model to the sample at the cost $C\sqrt n$.** The union is over events about the sample alone, one for each $\kappa\in\mathcal K$, so the dependence of $\kappa$ on the sample is harmless. With $s=CJ$ from (5) and $m\ge\Lambda s$ the result is at most $\sqrt n\,G^{C_f}e^{CT-m}\to0$, because $J/T\to\infty$ and $J/\log n\to\infty$. So typically $m_g\le C\Lambda J$. $\square$

### 4.2 Lower bound

This is GL, section 7, on finitely many intervals $U$ on which $f\asymp f_U$ and $f'$ is close to $s_U\ne0$ outside a small share $\varpi$. Now (S) holds with limits zero, so all constants from 4.1 hold with probability tending to one. $w=Mw_U$, $w_U\asymp(G^2n)^{-1/5}$ and $\ell$ are as there. In step 1 of 4.1 let long mean longer than $R\ell$, and compare with partitions into bins of length about $\ell$. The error in (3) is then at most $CR^2T\int e'^2=o_P(T)$. **So outside the short runs the energy bound has a constant that does not depend on $R$ or the pilot.** All tube estimates are for $u^*$. It equals $u$ except on bins longer than $R\ell$, so on every window used below. Short runs cost $O((i+1)T)$ leaves at depth $i$, a factor that $2^{-i/4}$ absorbs, and leave windows of energy above one with measure at most $C|U|\frac w\ell\log\frac GT$, still of smaller order than the tube.

* *Bad points.* **A set of measure $o(1)$ chosen by the data is not negligible, because the tube itself has measure of order $(w/\ell)^{1/2}\to0$.** Remove the points where the maximal function of $r_n$ exceeds $\varpi|s_U|$. This set is deterministic with measure $o(1)$, so by GL, Lemma 1, it holds a negligible part of the tube mass.
  Let $\bar\nu$ be the step function with values $\bar\nu_j$. Remove every block that meets an interval $I$, $|I|\ge\ell$, on which the mean of $\bar\nu$ exceeds $c\varpi|s_U|$. Enlarging $I$ to whole blocks costs a factor three in the mean, so by the weak type inequality there are at most $CT\|\bar\nu\|_1/(\varpi|s_U|)=o_P(T)$ such blocks. The Hölder sum over blocks chosen by the data in GL, step 2, second item, shows that they hold a negligible part too.
  At a remaining point $x$ every bin $B\ni x$, long or short, has $\int_B|e'|\le C\varpi|s_U||B|$.
* *Long bins.* Let a bin $B$ longer than $R\ell$ contain a remaining point of the good set. The proof of A, Lemma 2, applies to it (midpoint rounded to the grid). So every block that $B$ meets sees an oscillation of $Z$ of at least $c|B|^2$, in natural units, at distance at most $|B|$. Hence at most $CR^{-2}T$ blocks meet such bins, and the same Hölder sum makes their tube mass small for large $R$. It is the number of blocks that this sum needs.
* *Tube mass, step 1.* The fit to the pilot has the same Brownian local limit as the oracle. Between knots $p<q$ at distance at most $R\ell$, (3) changes the comparison of costs by at most $C_R\{T\int_p^qe'^2\}^{1/2}$ times the root of the energy. This tends to zero at a random place, as $\int e'^2\to0$. So the optimality step in Proposition 5 of [limit-theorem.md](limit-theorem.md) has the same limit, and the ground state is unique. The passage to small widths, Corollary 4 of [mean-constant.md](mean-constant.md), is uniform over all curves of given energy and does not see the pilot. The fixed width $a_0$ of that step is chosen before $R$.
* *Profitable points, step 3.* Let $x$ be a remaining active point and $y\in[x+\frac w2,x+w]$. For the split of its bin at $y$, $|\Delta_e|\le C\varpi|s_U|\cdot|{\rm bin}|\le\frac14|\Delta_f|$. So by (1) it is a gain whenever $0<\sigma z<\frac12|s_U|w^2$. **This condition does not involve the pilot.** Its conditional probability given the past is at least $p_0>0$ for $M$ large, as before ($M$ depends on $C_0,f$ when only $G\le C_0n^{3/4}$).
* *Union bound, step 4.* Whether $x$ is active and remains depends on the past, on the deterministic set, on which blocks are bad, and on the profile. Fix the last two. This costs a factor $e^{CT}=e^{o(J)}$. The rest is GL, step 4, with (4) in place of GL (2). If there are at most $\eta J$ knots, the levels obey by (5)
$$\sum_ik_i\le\sum_{k\ge1}\min\{\eta J,2(v_{2^{k-1}}-1)_+\}\le o(J)+C\eta\log(K_0/\eta)J,$$
  which is small against the gain $cM^{-1/2}J$ for small $\eta$. (The bound $CJ$ alone would not do.) Order of constants: $a_0,\varpi,R,M,\eta$. $\square$

**Where independence would have helped.** Only the profile is random. For a pilot from another sample Theorem 2 holds by conditioning, with $\|e'\|_2\to0$ alone.

**What (S) excludes.** A pilot with $\|g'-f'\|_2\to0$ whose errors sit at scale $w\ll\ell$ exactly where $Z$ is close to $u$. The tube has measure of order $(G/T)^{-1/5}\to0$, so this is possible. I do not know whether the order can fail then.

## 5. Open: ratio one on fine grids

**Conjecture.** Let $\inf f>0$. Under (S) $m_g/m_f\to1$ for every sequence $G\gg T$, perhaps uniformly.

*What supports it.* Theorem 1, the limit at $G\gg n^2$, the remark in section 2, and the numbers below.

*Correction.* $e$ below is infinite, only differences have a meaning, and item 2 can be replaced by a condition on the oracle alone. See [ratio-one.md](ratio-one.md), section 2 and Theorem 3.

*What is missing.* In units where a block has length one, the window is $w=(G/T)^{-2/5}$, $J=Tw^{-1/2}$, and one decision about a knot is worth about $w^3$. Let $E^q(\beta)$ be the least value of $nL_q+\beta w^3m$, for $q=f,g$. Suppose
1. for $q=f$ and for $q=g$, $\{E^q(\beta)-E^q(0)\}/(Jw^3)\to e(\beta)-e(0)$ for small $\beta$ of both signs, with the same $e$,
2. the concave function $e$ is differentiable at $0$. This is the open lemma of GG, 5.5, about one explicit optimization over a Poisson process, with no density or pilot in it.

Comparing with the fit without charge gives $e'(0+)\le\liminf m/J\le\limsup m/J\le e'(0-)$ for both fits. So 1 and 2 give the constant for the oracle, the same constant for the pilot, and the ratio.
**Item 1 for the pilot is a separate problem.** $Jw^3=T^2/G$, while the whole cost is of order $T$. The pilot changes the whole cost by $o(T)$ only, which says nothing at the scale $T^2/G$. The coarse part of the change should cancel in $E^g(\beta)-E^g(0)$, but this has to be proved.

**The numbers** ([script and output](../sim/grid_pilot/)). $f=1+\frac12\cos\pi x$, exact minimizers for the same sample, reflected Gaussian pilot. Standard errors of the ratio are at most $0.011$, $0.006$ and $0.007$ in the three columns. "Moved" is $\#(K_g\triangle K_f)$ over the sum of the two sizes.

| $n$ | $G/T$ | ratio, $nb^3=5$ | $nb^3=50$ | $nb^3=500$ | moved, $nb^3=50$ | $nb^3=500$ |
|---|---|---|---|---|---|---|
| $10^6$ | 2 | 1.063 | 1.016 | 0.988 | 0.08 | 0.06 |
| $10^6$ | 8 | 1.092 | 1.022 | 0.987 | 0.21 | 0.18 |
| $10^6$ | 32 | 1.122 | 1.029 | 0.983 | 0.38 | 0.35 |
| $10^6$ | 128 | 1.156 | 1.034 | 0.990 | 0.49 | 0.50 |
| $10^6$ | 256 | 1.151 | 1.033 | 0.977 | 0.59 | 0.60 |
| $10^8$ | 4 | 1.084 | 1.026 | 1.006 | 0.16 | 0.06 |
| $10^8$ | 16 | 1.121 | 1.038 | 1.008 | 0.30 | 0.13 |
| $10^8$ | 64 | 1.148 | 1.045 | 1.010 | 0.47 | 0.21 |
| $10^8$ | 128 | 1.166 | 1.052 | 1.008 | 0.54 | 0.27 |

* The ratio approaches one as $nb^3$ grows, on every grid tried. At $n=10^6$, $nb^3=500$ it falls below one. There $b\approx0.08$, and the smoothing bias near the ends is visible.
* At fixed $nb^3$ the excess grows with $G$. At $n=10^6$ it looks level from $G=128T$. At $n=10^8$ there is no clear sign of this yet. **The table does not decide whether it stays bounded in $G$.** The heuristic excess $(nb^3)^{-4/15}$ of one-rule.md, section 7, does not contain $G$, and it falls too slowly in $nb^3$.
* **The cuts are a different matter.** At $G=256T$ more than half of them have moved while the count is off by 3%. So the first claim of Theorem 1(a) may fail on finer grids. If the ratio tends to one there, it need not be because the cuts agree.

**Next.**
1. Items 1 and 2 above.
2. The normal density on the grid of the paper. Section 4 should work on the shells of GL, Proposition 4, as long as $nfb$ is large. Beyond that the pilot noise needs its own estimate. Not written.
