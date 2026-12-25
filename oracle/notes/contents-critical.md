# The contents law at index 3/2

*By an AI agent. Not refereed.*

This note treats densities with index exactly $3/2$ for which $I(f)=\int(f|f'|)^{1/3}$ is infinite. It proves that the contents follow the Borel law, from one assumed statement (U) about windows with many observations. It also gives the continuity of the limit laws at $3/2$ and the full `ContentsLaw`, given `LowContentsLaw` in the form of section 8. The last sections have numerics and a plan for Lean.

**Status.** Everything below is proved on paper, given (U) and theorems that are already in Lean. (U) is not proved here.

## 1. The theorem

**Theorem F2.** Let $f$ satisfy `Shape` and `LogShape`, with index $3/2$ and $I(f)=\infty$. Then for all best histograms
$$\sum_{k\ge1}\Big|\frac{m_k}{m}-p_k\Big|\to0\quad\text{in probability},\qquad p_k=\frac{e^{-k}k^{k-1}}{k!}.$$
Here $m$ is the number of occupied bins and $m_k$ the number of bins with $k$ observations. Also $m/A_n\to\kappa$ in probability, where $\kappa$ is `countC` and $A_n$ is the sum in section 5. In particular $m/n^{2/3}\to\infty$.

*Near fits* are the fits with a loss within $\tau$ of the least loss (`NearD`). A statement holds *for near fits with probability at least $1-\delta$* if, outside an event of outer probability at most $\delta$, there is a $\tau>0$, which may depend on the sample, such that it holds for all fits within $\tau$. Best histograms are near fits for every $\tau$ (`Finite.ae_links`).

## 2. What is assumed

**(U).** Let $f$ be the density of the sample, and let $n_i\to\infty$. Let $J_i=[a_i,a_i+w_i]$ be windows in the domain with
$$\frac{f(a_i+w_is)}{f(a_i)}\to\varphi(s)\quad\text{in }C^1\text{ on a neighbourhood of }[0,1],\qquad \varphi>0,\ \varphi'\ne0 ,$$
and let $N_i=n_i\int_{J_i}f\to\infty$. Put $w_i^*=n_i^{2/3}\int_{J_i}(f|f'|)^{1/3}$. Then for all $\varepsilon,\delta>0$ and $K$, for all large $i$, with probability at least $1-\delta$ all near fits have
$$\big||\text{bins inside }J_i|-\kappa w_i^*\big|\le\varepsilon w_i^*,\qquad \big||\text{bins inside }J_i\text{ with }k\text{ observations}|-\kappa p_kw_i^*\big|\le\varepsilon w_i^*\quad(1\le k\le K).$$

Only this form is used: one fixed density, moving windows, and convergence along sequences. No rate, no moments and no uniformity in $\varphi$ are assumed. In the application $\varphi(s)$ is always proportional to $1/y$, with $y$ an affine function of $s$. So it is enough to have (U) for this one limit and its mirror image. The conclusion is `InsideLaw` for a moving window.

## 3. Ends and cells

**Ends.** By `Tails.exists_cover` the line is a union of finitely many disjoint live arms and a `Mild` set. The Mild set is met by $O(n^{2/3})$ bins in mean. On an arm let $u=|\log t|$, where $t$ is $|x|$ or the distance to the pole. Let $\psi(u)=tf$. By `exists_drop_lim`, $-u\psi'/\psi\to p_*\in[1,\infty]$.

- By `index_le`, index $3/2$ gives $p_*\ge3/2$ at every arm.
- Call an arm *critical* if $p_*=3/2$.
- Let $\theta=t|f'|/f$. Then $\psi'/\psi=\pm(1-\theta)$, with sign $+$ at infinity and $-$ at a pole. So $u(\theta-1)$ has a finite limit when $p_*<\infty$, and $\theta\to1$.
- The rate is $(f|f'|)^{1/3}dt=\psi^{2/3}\theta^{1/3}du$.

**Lemma 1.** At least one critical arm is *heavy*, that is, $\int^\infty\psi^{2/3}du=\infty$ there.

*Proof.* Suppose not. At a critical arm $\theta\to1$, so the rate is integrable there. At an arm with $p_*>3/2$ choose $r\in(3/2,p_*)$. Then $\psi\le Cu^{-r}$ (`exists_bound`), and $\int u^q\psi\,du<\infty$ for some $q>1/2$ (`arm_moment`). By `IsEnd.rate_of_falls` the rate is integrable at this end. At the other ends and poles it is integrable as in `rate_integrable_of_ends`, because $f$ is bounded or constant there. So $I(f)<\infty$, a contradiction. $\square$

`rate_at_end` as it stands does not give this. It asks for the moment of the whole density, and at index $3/2$ no moment of order $q>1/2$ is finite. Its proof only uses the moment near the end, so a local version is needed.

**Cells.** Let $h=\frac12\log2$. Divide each critical arm, from a point $u_1$ on, into cells $[u_j,u_j+h]$. Two cells make one shell of `shells_few`. Let
$$\nu_j=n\int_{\text{cell}}\psi\,du,\qquad w_j=n^{2/3}\int_{\text{cell}}(f|f'|)^{1/3}dt .$$

**Lemma 2.** Let $t_j$ be the place $u=u_j$, and $y=t/t_j$. As $u_j\to\infty$, the function $y\mapsto f(t_jy)/f(t_j)$ tends to $1/y$ in $C^1$ on compact subsets of $(0,\infty)$, uniformly in $n$. For large $u_j$, $f$ is monotone on the cell and its values are within a factor 2 (`FlatOn`). Moreover
$$\nu_j=(1+o(1))\,h\,n\psi(u_j),\qquad w_j=(1+o(1))\,h\,(n\psi(u_j))^{2/3}.$$

*Proof.* $f(t_jy)/f(t_j)=\exp(-\int_1^y\theta(t_js)\,ds/s)\to1/y$, since $\theta\to1$. The derivative is $-\theta(t_jy)/y$ times this function, and tends to $-1/y^2$. A cell has $y\in[1,\sqrt2]$ or $y\in[1/\sqrt2,1]$, so the ratio of two values tends to at most $\sqrt2<2$. The function $\psi$ changes by a factor $1+o(1)$ on a cell, since $\psi'/\psi\to0$. $\square$

This holds for every finite $p_*$. Only $\theta\to1$ is used.

**Lemma 3.** For all $\varepsilon,\delta,K$ there are $\Lambda,u_0$ such that for all $n$ and all cells with $u_j\ge u_0$ and $n\psi(u_j)\ge\Lambda$, the two bounds of (U) hold for near fits with probability at least $1-\delta$.

*Proof.* Otherwise there are $n_i$ and cells $u_{j_i}$ with $u_{j_i}\to\infty$ and $n_i\psi(u_{j_i})\to\infty$ where the probability of failure exceeds $\delta$. Since $\psi$ is bounded, $n_i\to\infty$. By Lemma 2 this contradicts (U). $\square$

## 4. The tail of the count in a cell

(U) allows a cell to be bad with a small probability. The number of cells grows with $n$, so some bound for the mean count on the bad events is needed. The next lemma gives it.

**Lemma 4 (tail).** For every $\varrho>0$ there are $K_\varrho$ and $\nu_0$, which depend on $\varrho$ only, such that the following holds. Let $f$ be a density, $J$ a window with `Win` and `FlatOn`, $\nu=n\int_Jf\ge\nu_0$. Then there is a random variable $U\ge0$ with $EU\le\varrho\nu^{2/3}$ such that almost surely all near fits have at most $K_\varrho\nu^{2/3}+U$ bins that meet $J$.

*Proof.* Let $k$ be the number of observations in $J$ and $T=k^{1/3}$.

*Few or many observations.* A fit has at most $k$ occupied bins that meet $J$. If $k<\nu/2$, then $k\le\nu\le4(k-\nu)^2/\nu$. If $k>2\nu$, then $k\le2(k-\nu)\le2(k-\nu)^2/\nu$. Since $E(k-\nu)^2\le2\nu$ (`tally_moments`), these cases contribute at most $8$ to $EU$. Let now $\nu/2\le k\le2\nu$. Given which observations lie in $J$, they are $k$ independent observations from the conditional density. Scale $J$ to $[0,1]$. The scaled density $\varphi$ is monotone with $\frac12\le\varphi\le2$.

*Parameters.* Let $\beta\ge1$ and $\varrho_1\in(0,1]$ be fixed numbers, chosen at the end. Take $\nu_0$ so large that $T\ge2\beta$, $T\ge 2$ and $\varrho_1T\ge2$ whenever $T^3\ge\nu_0/2$. Constants $C$ below are universal.

*Step 1. The count from the loss.* Apply `flat_window` to $\varphi$ on all of $[0,1]$. `loss_energy` with the lower bound $\frac12$ gives an energy of at most $2k\,\mathrm{loss}(P)$. With `occupied_le_ups`, for all partitions $P$ of $[0,1]$,
$$\mathrm{occupied}(P)\le V+A\,k\,\mathrm{loss}(P),\qquad A=2CT\sqrt\beta,\qquad EV\le CT^2/\sqrt\beta .$$

*Step 2. A comparison with few places.* Let $m=\lceil\varrho_1T\rceil\le2\varrho_1T$ and $R=(\varrho_1T)^2$. Take the mesh of `exists_mesh` with at most $5m$ points, on which $\varphi$ varies by at most $1/m$ between neighbours. Use `modulus_long` with $2R$ in place of $R$. This is allowed since $1\le2R\le2T^2$. It gives $Z$ with $EZ\le C\varrho_1T$ and
$$k\,\mathrm{err}(l,r)^2\le Z(r-l)\quad\text{for }r-l\ge1/(2R).$$
Then `mesh_patch` with $s=1/(2R)$ gives, between any two places at distance at least $\delta_0=1/R$, a comparison partition with
$$k\cdot\mathrm{loss}\le \mathcal N+2Z+k\Big(\frac{4}{R}+\frac1{m^2}\Big)\le\mathcal N+2Z+\frac{5T}{\varrho_1^2}=:W .$$
Here $\mathcal N$ is the sum of $k\,\mathrm{err}^2/\mathrm{length}$ over the mesh intervals. Each term has mean at most $2$ (`mass_var`), so $E\mathcal N\le10m\le20\varrho_1T$.

An interval of length at most $1/R$ lies in one of length exactly $1/R$. That one has expected count at most $2k/R=2T/\varrho_1^2$, and a count error $x$ with $x^2\le kZ/R=(T/\varrho_1^2)Z$, so $x\le T/\varrho_1^2+Z$. So every such interval has at most $3T/\varrho_1^2+Z\le W$ observations.

*Step 3.* The hypotheses of `count_le` hold with this $W$, $V$, $A$ and $\delta_0\le\frac12$. For all fits within $\tau$ of the least loss,
$$\text{meets}\le V+3W+3+6AW+A\,k\Big(24\frac{(k-\nu)^2}{k^2}+2\frac{n^2}{k^2}|J|\tau\Big).$$
We used $\int\varphi^2\le4$. For $\tau$ small, depending on the sample, the term with $\tau$ is at most $1$.

*Step 4. Means.* The deterministic part is
$$4+(3+6A)\,\frac{5T}{\varrho_1^2}\le K'T^2,\qquad K'=K'(\beta,\varrho_1),$$
and $T^2\le(2\nu)^{2/3}\le2\nu^{2/3}$. Set $K_\varrho=2K'$. The random part is $V+(3+6A)(\mathcal N+2Z)+24A(k-\nu)^2/k$. Given $k$, the first two terms have mean at most
$$\frac{C}{\sqrt\beta}T^2+C'\sqrt\beta\,\varrho_1T^2 ,\qquad T^2=k^{2/3}.$$
Since $Ek^{2/3}\le\nu^{2/3}$, the same bound holds with $\nu^{2/3}$ after averaging over $k$. This is the step `sub_integral`. For the last term, $24A/k\le C\sqrt\beta/T^2\le C\sqrt\beta\,\nu^{-2/3}$, so its mean is at most $C\sqrt\beta\,\nu^{1/3}$.

*Choice.* First take $\beta$ with $C/\sqrt\beta\le\varrho/4$. Then take $\varrho_1$ with $C'\sqrt\beta\varrho_1\le\varrho/4$. Then take $\nu_0$ so large that $C\sqrt\beta\nu^{1/3}+8\le\varrho\nu^{2/3}/2$. $\square$

**Why it works.** A long window makes the noise in Step 1 small, and a coarse comparison makes the noise in Step 2 small. Both choices cost only a larger deterministic part. So first moments are enough. The same idea is in `SharpCount/UpsLimitTail.lean`, for one fixed density.

**What few_goal gives.** `few_goal` and `flat_piece` give a mean of at most $C\nu^{2/3}$, and no tail bound. Their majorant contains $24T\cdot6W$, and only the first moment of $W$ is known. A second moment would need fourth moments of the count errors, uniformly over intervals. Lemma 4 needs only a change of the parameters in the same proof: $\varrho_1T$ in place of $T$ in the comparison, and `flat_window` in place of `uniform_majorant`.

## 5. Which range matters

Let $\Lambda\ge1$. For a critical arm $e$ let $b=b_n(\Lambda)$ solve $n\psi(b)=\Lambda$. For large $n$ it exists and is unique beyond $u_1$, since $\psi$ falls to 0, and $b_n\to\infty$. Take all cells between $u_1$ and $b$ with $n\psi\ge\Lambda$ on the cell. Let $A_e=\sum w_j$ over these cells, and $A=A_n(\Lambda,u_1)=\sum_eA_e$ over all critical arms.

**Lemma 5.** For fixed $\Lambda$ and $u_1$:

1. $A/n^{2/3}\to\infty$.
2. $\Lambda^{2/3}b_n/A_e\to0$ at every critical arm.
3. All near fits have at most $R_n$ bins that meet the complement of the cells, with $ER_n=o(A)$.

*Proof.*

(1) At a heavy arm $A_e\ge c\,n^{2/3}\int_{u_1}^{b-h}\psi^{2/3}du$, and $b_n\to\infty$.

(2) Let $\eta\in(0,\frac12)$ and $r=\frac32(1-\eta)<p_*$. By `rpow_antitone`, $u^r\psi$ falls beyond some $u_\eta\ge u_1$. So $n\psi(u)\ge\Lambda(b/u)^r$ for $u_\eta\le u\le b$, and
$$A_e\ge c\Lambda^{2/3}\int_{u_\eta}^{b-h}\Big(\frac bu\Big)^{1-\eta}du=c\Lambda^{2/3}b\int_{u_\eta/b}^{1-h/b}v^{\eta-1}dv .$$
The last integral tends to $1/\eta$. So $\liminf A_e/(\Lambda^{2/3}b)\ge c/\eta$ for every small $\eta$.

(3) There are five parts.

- *The Mild set.* $O(n^{2/3})$ in mean, by definition.
- *The start of the critical arms, up to $u_1$.* A fixed number of shells, with $n\psi\le Cn$. By `shells_few` the mean is $O(n^{2/3})$, with a constant that depends on $u_1$.
- *Arms with $p_*>3/2$.* Take $r\in(3/2,p_*)$ with $r\le2$, so $\psi\le Cu^{-r}$. The first $n$ shells give $Cn^{2/3}\sum_j j^{-2r/3}=O(n^{2/3})$ by `shells_few`. Beyond them there are at most $n\int_{cn}^\infty\psi\,du=O(n^{2-r})=O(n^{1/2})$ observations in mean.
- *Critical arms beyond $b$.* By `rpow_antitone`, $u^{5/4}\psi$ falls. So there are at most $n\int_b^\infty\psi\,du\le\Lambda b^{5/4}\int_b^\infty u^{-5/4}du=4\Lambda b$ observations in mean. By (2) this is $o(A)$ for fixed $\Lambda$.
- *The rest of the last cell before $b$.* At most $O(\Lambda)$ observations in mean.

By (1), $O(n^{2/3})=o(A)$. $\square$

**In words.** Places where $\lambda=n\psi$ is bounded have about $\Lambda b$ observations, and the places with $\lambda\ge\Lambda$ have about $\Lambda^{2/3}b$ times a factor that tends to infinity. The factor is about $\log b$ for $\psi=u^{-3/2}$. The centre has $n^{2/3}$ bins, and the ends have $n^{2/3}\int^b\psi^{2/3}du$, which diverges. All scales of $\lambda$ between $\Lambda$ and $n$ contribute.

## 6. Proof of F2

Fix $K$ and $\eta>0$. Let $D_0$ be the number of occupied bins of a near fit and $D_k$ the number with $k$ observations. Put $p_0=1$. Fix $\varrho$, then $K_\varrho$ and $\nu_0$ from Lemma 4, then $\varepsilon$ and $\delta$. Then take $\Lambda$ and $u_1$ from Lemma 3, so large that $\nu_j\ge\nu_0$ and Lemma 2 holds on all cells with $\nu_j^{2/3}\le2w_j$.

Every occupied bin is inside a cell, or meets the complement of the cells, or contains a boundary point of a cell. On one arm there are at most $J_e+1$ boundary points, where $J_e$ is the number of cells. Since $w_j\ge c\Lambda^{2/3}$, there are at most $C\Lambda^{-2/3}A+C$ of them in all. Call a cell bad if the event of Lemma 3 fails. For near fits and $0\le k\le K$:

- in a good cell, the count inside differs from $\kappa p_kw_j$ by at most $\varepsilon w_j$;
- in a bad cell, it differs by at most $\kappa w_j+K_\varrho\nu_j^{2/3}+U_j\le(\kappa+2K_\varrho)w_j+U_j$.

Finitely many $\tau$ have a positive minimum. So for near fits
$$|D_k-\kappa p_kA|\le\varepsilon A+\sum_j\mathbf 1\{j\text{ bad}\}(\kappa+2K_\varrho)w_j+\sum_jU_j+C\Lambda^{-2/3}A+C+R_n .$$
Replace the bad events by measurable events that contain them and have the same outer probability. The mean of the right side is at most
$$\big(\varepsilon+(\kappa+2K_\varrho)\delta+2\varrho+C\Lambda^{-2/3}\big)A+o(A).$$
Choose $\varrho$ small, then $\varepsilon$ and $\delta$ small given $K_\varrho$, then $\Lambda$ and $u_1$ large. For large $n$ the mean is at most $\eta^2A$. By Markov's inequality, with probability at least $1-\eta$ all near fits have
$$|D_k-\kappa p_kA|\le\eta A\qquad(0\le k\le K).$$
So $D_0/A$ is close to $\kappa$ and $D_k/D_0$ is close to $p_k$ for $k\le K$. Both $(D_k/D_0)_k$ and $(p_k)_k$ are probability vectors. So the sum of all differences is small if $K$ is large (`shares_law` with $W_k=\kappa p_k$). Best histograms are near fits. $\square$

The set of cells depends on $\Lambda$ and $u_1$, and so on $\eta$. This does no harm, since the conclusion about the shares does not contain $A$. By Lemma 5, $A=(1+o(1))\,n^{2/3}\sum_e\int_{u_1}^{b_n(1)}\psi^{2/3}du$ for all choices, so
$$m=(\kappa+o(1))\,n^{2/3}\sum_{e}\int_{u_1}^{b_n(1)}\psi^{2/3}\,du ,$$
with the sum over the critical arms. For one end with $\psi\sim cu^{-3/2}$ this is $\frac23\kappa(cn)^{2/3}\log n$.

## 7. Continuity at 3/2

Let $\rho$ be the functions of `IsProfile`, with $\rho_0$ for all bins, and $\pi^{(p)}_k=\mathrm{weight}(\rho,p,k)/\mathrm{weight}(\rho,p,0)$ (`lawOf`).

**Lemma 6.** $\lambda^{1/3}\rho_k(\lambda)\to\kappa p_k$ as $\lambda\to\infty$, for every $k\ge0$.

*Proof.* Take the example `ex s` with $s=5/4$. Here $\psi$ is a multiple of $u^{-5/4}$ and $\theta\to1$, so Lemmas 2, 3 and 4 hold. Let $\Lambda\le\lambda_0<\lambda_1\le2\lambda_0$ and consider the places with $\lambda_0<n\psi<\lambda_1$. In $u$ this is an interval, and its length tends to infinity with $n$. The computation of section 6, on this interval only, needs no Lemma 5, except that the two ends of the interval cost at most two cells. For near fits, with probability at least $\frac34$, the number of bins with $k$ observations there is
$$\kappa p_kA+O(\eta A),\qquad A=(1+o(1))\int(n\psi)^{2/3}du ,$$
with $\eta$ small if $\Lambda$ is large. By `IsProfile.law` (with `window_ex`) this number is also $\int\rho_k(n\psi)\,n\psi\,du$ up to $o(1)\int n\psi\,du$. Divide by $\int n\psi\,du$. Since $\lambda_1^{-1/3}\le A/\int n\psi\,du\le\lambda_0^{-1/3}$ up to $1+o(1)$, an average of $\rho_k$ over $(\lambda_0,\lambda_1)$ lies between $\kappa p_k\lambda_1^{-1/3}-C\eta\lambda_0^{-1/3}$ and $\kappa p_k\lambda_0^{-1/3}+C\eta\lambda_0^{-1/3}$. Let $\lambda_1\downarrow\lambda_0$ and use that $\rho_k$ is continuous. $\square$

**Lemma 7.** $\pi^{(p)}_k\to p_k$ as $p\uparrow3/2$, for every $k\ge1$.

*Proof.* For $5/4\le p<3/2$ the part $\int_0^1\rho_ks^{-1/p}ds$ is at most $5$. Let $a=1/p-2/3$, so $a\downarrow0$. By Lemma 6, for every $\eta>0$ there is $M$ with $|\rho_k-\kappa p_ks^{-1/3}|\le\eta s^{-1/3}$ on $[M,\infty)$. Moreover $\int_M^\infty s^{-1/3-1/p}ds=M^{-a}/a$, and the part on $[1,M]$ is bounded. So $a\cdot\mathrm{weight}(\rho,p,k)\to\kappa p_k$, also for $k=0$ with $p_0=1$. Divide. $\square$

Another agent may prove Lemma 6 in the note on high density. If so, only Lemma 7 is needed here.

## 8. The full contents law

`LowContentsLaw` says that laws exist for $p<3/2$. It does not say which ones, so continuity at $3/2$ does not follow from its statement alone. It is simplest to state it for `lawOf ρ`. The proof of `low_of` gives this already.

Let $\pi^{(p)}_k=\mathtt{lawOf}\ \rho\ p\ k$ for $1\le p<3/2$ and $k\ge1$, $\pi^{(p)}_k=p_k$ for $p\ge3/2$, and $\pi^{(p)}_0=0$. The parts of `ContentsLaw` are:

- *Probability vectors.* From `LawsGoal` for $p<3/2$, and from the Borel law for $p\ge3/2$.
- *Index 1.* `lawOf` is `sparse` there. *Index at least $3/2$.* By definition.
- *Continuity on $[1,\infty]$.* From `LawsGoal` on $[1,3/2)$, from Lemma 7 at $3/2$ from the left. The function is constant on $[3/2,\infty]$.
- *Convergence.* If the index is below $3/2$, use `low_of`. If it is above $3/2$, use `count_law_of_index`. If it is $3/2$ and $I(f)<\infty$, use `count_law`. If it is $3/2$ and $I(f)=\infty$, use F2.

## 9. Alternatives that were tested

**First moments and (U) only.** This is not enough. Let each cell have $w_jM$ extra bins with probability $1/M$, with one $M=M_n\to\infty$ slowly. Every cell satisfies the limit law in probability, and the means are at most $Cw_j$. But the sum of the extra bins has mean $\sum w_j$. So the mean of the total, and in general the total, is wrong. Some control of the tail is necessary.

**A second moment by subadditivity.** Suppose the majorant $G$ of a cell were a function of the observations in the cell, and subadditive over a division into $r$ parts. Given the counts, the parts are independent. If $a=\sup EG^2/\nu^{4/3}$ and the means are at most $C\nu^{2/3}$, then division gives $a\le C^2r^{2/3}+r^{-1/3}a$, if $a$ is finite. So a second moment would follow from the first. But `MeetD` does not say that the majorant is local, so few_goal would have to be restated. This is longer than Lemma 4.

**Upper bound for the mean by comparison with truncated densities.** The mean convergence `oracle_sharp_count_mean` is for one fixed density on $[0,1]$. It does not give a bound that is uniform over the cells. A monotone coupling does not help either, because the number of bins is not monotone in the sample.

**Truncation.** Lemma 4 is the truncation argument. The truncation is at $K_\varrho\nu^{2/3}$, and Lemma 4 bounds what is above it.

## 10. Numerics

These are small checks with a heuristic optimizer: a shortest path over the places next to observations and some free knots, with the free knots refined in ten or twelve rounds. They test plausibility only.

**One cell.** Poisson observations with intensity $\lambda/x$ on $[1,e^3]$, and bins that end in $1<u\le2$. Let $m$ be their number.

| $\lambda$ | Samples | $Em/\lambda^{2/3}$ | $Em^2/(Em)^2$ | $\max m/Em$ | $E(m-1.5Em)_+/Em$ | $k=1$ | $k=2$ | $k=3$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 6000 | 0.77 | 1.35 | 3.1 | 0.074 | 0.592 | 0.221 | 0.103 |
| 10 | 3000 | 0.78 | 1.25 | 3.3 | 0.047 | 0.447 | 0.197 | 0.117 |
| 30 | 2000 | 0.79 | 1.18 | 2.6 | 0.034 | 0.398 | 0.159 | 0.099 |
| 100 | 600 | 0.75 | 1.13 | 2.1 | 0.018 | 0.353 | 0.145 | 0.084 |
| 300 | 150 | 0.70 | 1.09 | 1.7 | 0.007 | 0.332 | 0.129 | 0.085 |
| Borel | | | | | | 0.368 | 0.135 | 0.075 |

The part of the mean above $1.5Em$ gets smaller as $\lambda$ grows, as Lemma 4 predicts. The values for $\lambda=3$ agree with [contents-tame.md](contents-tame.md), section 8. A run with $\lambda=1000$ gave $0.224$ for $k=1$. The optimizer misses many singletons there, so I do not use it. Without the refinement the shares are wrong already at $\lambda=30$.

**The range.** For $\psi=u^{-3/2}$ on $u\ge1$, $b_n(1)=n^{2/3}$ and $\int_1^b\psi^{2/3}du=\log b$. The next table integrates the count per cell and the share of singletons from the table in contents-tame.md, interpolated in $\log\lambda$, with $\kappa=0.52$.

| $n$ | $m/n^{2/3}$ | $m/(\kappa n^{2/3}\log b)$ | Share of singletons |
|---:|---:|---:|---:|
| $10^4$ | 5.8 | 1.82 | 0.54 |
| $10^6$ | 7.5 | 1.57 | 0.50 |
| $10^{12}$ | 12.3 | 1.29 | 0.45 |
| $10^{24}$ | 21.9 | 1.14 | 0.41 |
| $10^{48}$ | 41.1 | 1.07 | 0.39 |
| limit | $\infty$ | 1 | 0.368 |

The error is of order $1/\log n$. So F2 is an asymptotic statement that no real sample shows. For $n=10^6$ one third of the weight $\int\psi^{2/3}du$ is at $\lambda<100$.

## 11. Plan for Lean

The line counts are guesses. Names without a file are in `lean/TameBins`.

| | Lemma | Reuse | Lines |
|---|---|---|---:|
| 1 | Comparison with few places: `flat_unit` with $\varrho_1$ | `exists_mesh`, `mesh_patch`, `consec_card`, `prim_two` (`LineCount/Mesh`), `mass_var`, `modulus_long` (`FewModulus`) | 90 |
| 2 | occupied $\le V+A\cdot$ loss on $[0,1]$ with small $EV$ | `flat_window` (`SharpCount/WindowFlat`), `loss_energy`, `time_ne`, `ups_le_of_imp` (`SharpCount/WindowLoss`), `occupied_le_ups`; copy of `ups_long` | 45 |
| 3 | Lemma 4 | `count_le`, `unit` (`FewCount`), `sub_integral`, `sub_ae` (`NearLaw`), `tally_moments` (`LineUpper/Mean`); variant of `Few.flat_piece` | 150 |
| 4 | Lemma 2 | `drop`, `hasDerivAt_psi`, `exists_drop_lim` (`SparseEndsLimit`), `End.f_pt` | 130 |
| 5 | Lemma 3 | (U) as `InsideLaw` | 60 |
| 6 | Lemma 1, with a local form of `rate_at_end` | `index_le`, `exists_bound`, `arm_moment` (`ProfileTailsIndex`), `IsEnd.rate_of_falls` (`MomentEnds`), `rate_at_bounded`, `rate_integrable_of_ends` (`MomentMain`) | 120 |
| 7 | Arms with $p_*>3/2$ | `shells_few` (`SparseEndsThin`), `exists_bound`, `MeetD.tally` | 70 |
| 8 | Lemma 5 (1), (2) and the part beyond $b$ | `rpow_antitone`, `rpow_monotone` | 110 |
| 9 | Sum over cells for one sample | pattern of `Finite.split_count` and `Finite.straddle`, `common_tol` | 160 |
| 10 | Means, hulls and Markov | `Few.biUnion`, `Few.union` (`ProfileTailsMain`), `meet_markov` | 180 |
| 11 | Passage to best histograms and `Likely` | `shares_law`, `Finite.ae_links`; end of `Assembly.law_of_window` | 90 |
| | **F2, given (U)** | | **1,205** |
| 12 | Lemma 6 | `ex`, `window_ex`, `total_avg`, `exists_fit`, `fail_and`, `le_of_avg`, `ge_of_avg` (`ProfileRho*`), parts 9 and 10 | 200 |
| 13 | Lemma 7 | `weight`, `lawOf` | 130 |
| 14 | `ContentsLaw` | `low_of` stated for `lawOf ρ`, `count_law`, `count_law_of_index` | 75 |
| | **All, given (U)** | | **1,610** |

**Points to watch.**

- `Power` and `other_end` ask for $p<3/2$, so they do not apply here. `Slow` asks for a growth condition for every $\beta>1$, which fails at $p_*=3/2$. The lemmas `rpow_antitone`, `rpow_monotone`, `shells_few`, `exists_cover` and `index_le` do apply.
- In parts 9 and 10 the number of cells grows with $n$. `Finite.sum_laws` has a fixed number of windows and does not apply as it stands.
- Part 1 with $\varrho_1=1$ is `flat_unit`, up to constants. Part 3 with one fixed $\varrho$ implies the bound of `flat_piece` for $\nu\ge\nu_0$. So these parts can replace the old ones, if someone wants fewer lines.
- Parts 1 to 4 and 6 to 8 do not use (U) and can start now.

## 12. What is open

- (U) itself. F2 and Lemma 6 depend on it, and so does the continuity at $3/2$.
- Nothing in this note is in Lean. The theorems of the project that it uses are cited by their statements.
