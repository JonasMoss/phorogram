# The contents law at index 3/2

*By an AI agent. [Refereed](../reviews/contents-critical-referee.md) by a second agent: correct given (U), with a gap in the count of bins and a wrong scale in the Lean form of (U). Both are repaired here, and the proof is shorter. [Reread](../reviews/contents-critical-reading.md) by a third agent after the repairs, with small corrections. **The theorem and the full contents law are proved in Lean**: `critical_law` and `contents_law` in [CriticalMain.lean](../lean/TameBins/CriticalMain.lean). The Lean proof is simpler in places, so it does not check each line of this note.*

This note treats densities with index exactly $3/2$ for which $I(f)=\int(f|f'|)^{1/3}$ is infinite. It proves that the contents follow the Borel law, from one statement (U) about cells with many observations. It also gives the continuity of the limit laws at $3/2$ and the full `ContentsLaw`. The last sections have numerics and a plan for Lean.

**Status.** Everything below is proved on paper, given (U) and theorems that are already in Lean. (U) is Lemma U of [contents-high.md](contents-high.md), section 6.1, for arms at infinity and at poles. So the two notes together prove F2 for all critical arms, and the full `ContentsLaw`. contents-high.md is [refereed](../reviews/contents-high-referee.md) too, and repaired. Both are in Lean now. Only section 7 (the first order of $m$) is not.

## 1. The theorem

**Theorem F2.** Let $f$ satisfy `Shape` and `LogShape`, with index $3/2$ and $I(f)=\infty$, and let $D$ be a domain (`IsDomain f D`). Then for all best histograms with knots in $D$
$$\sum_{k\ge1}\Big|\frac{m_k}{m}-p_k\Big|\to0\quad\text{in probability},\qquad p_k=\frac{e^{-k}k^{k-1}}{k!}.$$
Here $m$ is the number of occupied bins and $m_k$ the number of bins with $k$ observations. Also $m/n^{2/3}\to\infty$ in probability. Section 7 gives the first order of $m$.

**Words.**

- *Near fits* are the fits with a loss within $\tau$ of the least loss (`NearD`).
- A statement holds *for near fits* of a sample if there is a $\tau>0$, which may depend on the sample, such that it holds for all fits within $\tau$. Finitely many such statements hold for one $\tau$ (`Finite.common_tol`).
- A bin *meets* a set $S$ if it has an observation in $S$ (`meets`).
- For a set $S$ and a fit, $D_k(S)$ is the number of bins with $k$ observations whose last (rightmost) observation is in $S$. For $k=0$ it is the number of all occupied bins with this property. So $D_k$ is additive over disjoint sets, and $D_k(\mathbb R)$ is $m_k$, or $m$ for $k=0$. Put $p_0=1$.

For every $\tau>0$ the list of contents of a best histogram is the list of a fit within $\tau$ (`Finite.ae_links`). So bounds for near fits hold for best histograms.

## 2. What is used

**(U).** Let $f$ satisfy `Shape` and `LogShape`, and let $D$ be a domain. Consider a live end, at infinity or at a pole, with finite limit exponent $p_*$, and the cells of its arm (section 3). In the distance $t$ a cell is a set $\{t_0\le t\le\sqrt2t_0\}$ far out on the arm. For all $\varepsilon,\delta>0$ and $K$ there are $\Lambda$ and $v_0$ such that for all $n$ and all $v\ge v_0$ with $n\psi(v)\ge\Lambda$ the following holds for the cell $J$ at $v$. Put $w=n^{2/3}\int_J(f|f'|)^{1/3}$. Outside a set of samples of outer probability at most $\delta$, near fits have
$$\big||\text{bins inside }J|-\kappa w\big|\le\varepsilon w,\qquad \big||\text{bins inside }J\text{ with }k\text{ observations}|-\kappa p_kw\big|\le\varepsilon w\quad(1\le k\le K).$$
Here $\kappa$ is `countC`, and only occupied bins are counted. In Lean, in the namespace `TameBins.Profile.Tails`, with `open TameBins.Sparse.Ends`:

```lean
/-- The left end of the cell `v ≤ u ≤ v + (log 2) / 2` of an arm. -/
def cellLeft (e : End) (v : ℝ) : ℝ := min (e.pt v) (e.pt (v + Real.log 2 / 2))

/-- The length of this cell. -/
def cellLen (e : End) (v : ℝ) : ℝ := |e.pt (v + Real.log 2 / 2) - e.pt v|

/-- **(U).** The law of the bins inside a cell with many observations. The error is relative to
the number of bins in the cell. -/
def CellGoal : Prop := ∀ f D, Shape f → LogShape f → IsDomain f D → ∀ (e : End) (p : ℝ),
  Live f e → HasLim f e (p : EReal) → ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ K : ℕ,
    ∃ Λ v₀ : ℝ, ∀ (n : ℕ) (v : ℝ), v₀ ≤ v → Λ ≤ n * e.psi f v →
      samples f n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
        InsideLaw f (cellLeft e v) (cellLen e v)
          (ε * ∫ x in cellLeft e v..cellLeft e v + cellLen e v, rate f x) K X B} ≤
        ENNReal.ofReal δ
```

The compiled statements are in `lean/TameBins/CriticalUnit.lean` and `lean/TameBins/CriticalInterface.lean`.

- *The scale.* `InsideLaw f u w ε K` allows the error $\varepsilon n^{2/3}$. With $\varepsilon\int_J(f|f'|)^{1/3}$ in place of $\varepsilon$ the error is $\varepsilon w$. This is necessary. In a cell with $n\psi\approx\Lambda$ the number of bins is bounded, and an error $\varepsilon n^{2/3}$ says nothing.
- *The sizes.* `InsideLaw` has $k<K$ for the size $k+1$, so this is $1\le k\le K$.
- *The limit shapes.* On a cell $J=[a,a+\ell]$ with large $v$, $f(a+\ell s)/f(a)$ is close in $C^1$ to $1/(1+cs)$, with $c=\sqrt2-1$ for arms to the right and $c=\frac1{\sqrt2}-1$ for arms to the left (Lemma 2).
- *Not for every density and every window with such a shape.* This general form is not proved, and it is not needed. A long bin can reach into the window from far away, and its cost depends on $f$ outside of the window. For arbitrary $f$ one needs one more hypothesis, (C) in Theorem A of [contents-high.md](contents-high.md): cuts at the ends of the window are cheap. I do not know a proof without it. On an arm it can be proved.

**Where (U) comes from.** (U) is *Lemma U for all arms* in contents-high.md, section 6.1. It follows by contradiction from Theorem A there, with (C) from Lemma C at $\pm\infty$ and from Lemmas D and E at poles. Its windows are $\{v\le t\le\sqrt2v\}$ for the distance $t$. These are the cells here. At a pole the condition $n\psi\ge\Lambda$ is stated there at the other end point of the cell. This makes no difference, since $\psi'/\psi\to0$.

## 3. Ends and cells

**Ends.** By `Tails.exists_cover` there are finitely many live ends. For all large $a$, their arms $\{u>a\}$ are disjoint, and the complement of the arms is a `Mild` set. This set is met by at most $C_an^{2/3}$ bins of near fits, in mean. On an arm $u=|\log t|$, where $t$ is $|x|$ or the distance to the pole. Let $\psi(u)=tf$. By `exists_drop_lim`, $-u\psi'/\psi$ has a limit $p_*$, and $p_*\ge1$ by `one_le_lim`. The value $\infty$ is possible.

- By `index_le`, index $3/2$ gives $p_*\ge3/2$ at every live end.
- Call an end *critical* if $p_*=3/2$.
- Let $\theta=t|f'|/f$. Then $\psi'/\psi=\pm(1-\theta)$, with sign $+$ at infinity and $-$ at a pole. So $u(\theta-1)$ has a finite limit when $p_*<\infty$, and $\theta\to1$ and $\psi'/\psi\to0$.
- The rate is $(f|f'|)^{1/3}dt=\psi^{2/3}\theta^{1/3}du$.

**Lemma 1.** At least one critical end is *heavy*, that is, $\int^\infty\psi^{2/3}du=\infty$ there.

*Proof.* Suppose not. At a critical end $\theta\to1$, so the rate is integrable there. At an end with $p_*>3/2$ choose $r\in(3/2,p_*)$. Then $\psi\le Cu^{-r}$ (`exists_bound`), and $\int u^q\psi\,du<\infty$ for some $q>1/2$ (`arm_moment`). By `IsEnd.rate_of_falls` the rate is integrable at this end. At the other ends and poles it is integrable as in `rate_integrable_of_ends`, because $f$ is bounded or zero there. So $I(f)<\infty$, a contradiction. $\square$

`rate_at_end` as it stands does not give this. It asks for the moment of the whole density, and at index $3/2$ no moment of order $q>1/2$ is finite. Its proof only uses the moment near the end, so a local version is needed.

**Cells.** Let $h=\frac12\log2$. The *cell* at $v$ is the set $v\le u<v+h$ of an arm. Two cells make one shell of `shells_few`. Let
$$\nu(v)=n\int_v^{v+h}\psi\,du,\qquad w(v)=n^{2/3}\int_v^{v+h}\psi^{2/3}\theta^{1/3}du .$$
So $\nu$ is the expected number of observations in the cell, and $w$ is the $w$ of (U).

**Lemma 2.** Let $p_*<\infty$. As $t$ tends to the end, the function $y\mapsto f(ty)/f(t)$ tends to $1/y$ in $C^1$ on compact subsets of $(0,\infty)$. Here $t$ stands for the distance, and $f(t)$ for $f$ at this distance. So a cell with large $v$, scaled to $[0,1]$, is close in $C^1$ to the shapes in section 2. It also satisfies `FlatOn`: $f$ is monotone and its values are within a factor 2. As $v\to\infty$, uniformly in $n$,
$$\nu(v)=(1+o(1))\,h\,n\psi(v),\qquad w(v)=(1+o(1))\,h\,(n\psi(v))^{2/3}.$$

*Proof.* On a live arm $tf'/f=-\theta$. So $f(ty)/f(t)=\exp(-\int_1^y\theta(ts)\,ds/s)\to1/y$, since $\theta\to1$. The derivative is $-\theta(ty)/y$ times this function, and tends to $-1/y^2$. Let $t$ be the distance of the left end point of the cell on the line. For an arm to the right the cell is $y\in[1,\sqrt2]$ and $c=\sqrt2-1$. For an arm to the left it is $y\in[\frac1{\sqrt2},1]$ and $c=\frac1{\sqrt2}-1$. This holds at infinity and at poles. The ratio of two values on the cell is at most $\sqrt2+o(1)<2$. The formulas for $\nu$ and $w$ hold because $\psi'/\psi\to0$. $\square$

## 4. The tail of the count in a cell

(U) allows a cell to be bad with a small probability. The number of cells grows with $n$, so some bound for the mean count on the bad events is needed. The next lemma gives it.

**Lemma 3 (tail).** For every $\varrho>0$ there are $K_\varrho$ and $\nu_0$, which depend on $\varrho$ only, such that the following holds. Let $f$ be a density, $J$ a window with `Win` and `FlatOn`, $\nu=n\int_Jf\ge\nu_0$. Then there is an integrable $U\ge0$ with $EU\le\varrho\nu^{2/3}$ such that almost surely all near fits have at most $K_\varrho\nu^{2/3}+U$ bins that meet $J$.

*Proof.* Let $k$ be the number of observations in $J$ and $T=k^{1/3}$.

*Few or many observations.* A fit has at most $k$ occupied bins that meet $J$. If $k<\nu/2$, then $k\le\nu\le4(k-\nu)^2/\nu$. If $k>2\nu$, then $k\le2(k-\nu)\le2(k-\nu)^2/\nu$. Since $E(k-\nu)^2\le2\nu$ (`tally_moments`), these cases contribute at most $8$ to $EU$. Let now $\nu/2\le k\le2\nu$. Given which observations lie in $J$, they are $k$ independent observations from the conditional density. Scale $J$ to $[0,1]$. The scaled density $\varphi$ is monotone with $\frac12\le\varphi\le2$.

*Parameters.* Let $\beta\ge1$ and $\varrho_1\in(0,1]$ be fixed numbers, chosen at the end. We ask that $\nu_0$ is so large that $T\ge2\beta$, $T\ge 2$ and $\varrho_1T\ge2$ whenever $T^3\ge\nu_0/2$. Constants $C$ below are universal. The random variables $V$, $Z$, $\mathcal N$ below are set to $0$ if $k$ is not in $[\nu/2,2\nu]$.

*Step 1. The count from the loss.* Apply `flat_window` to $\varphi$ on all of $[0,1]$. `loss_energy` with the lower bound $\frac12$ gives an energy of at most $2k\,\mathrm{loss}(P)$. With `occupied_le_ups`, for all partitions $P$ of $[0,1]$,
$$\mathrm{occupied}(P)\le V+A\,k\,\mathrm{loss}(P),\qquad A=2CT\sqrt\beta,\qquad EV\le CT^2/\sqrt\beta .$$

*Step 2. A comparison with few places.* Let $m=\lceil\varrho_1T\rceil\le2\varrho_1T$ and $R=(\varrho_1T)^2$. Take the mesh of `exists_mesh` with at most $5m$ points, on which $\varphi$ varies by at most $1/m$ between neighbours. Use `modulus_long` with $2R$ in place of $R$. This is allowed since $1\le2R\le2T^2$. It gives $Z$ with $EZ\le C\varrho_1T$, which is nonnegative almost surely, and
$$k\,\mathrm{err}(l,r)^2\le Z(r-l)\quad\text{for }r-l\ge1/(2R).$$
Then `mesh_patch` with $s=1/(2R)$ gives, between any two places at distance at least $\delta_0=1/R$, a comparison partition with
$$k\cdot\mathrm{loss}\le \mathcal N+2Z+k\Big(\frac{4}{R}+\frac1{m^2}\Big)\le\mathcal N+2Z+\frac{5T}{\varrho_1^2}=:W .$$
Here $\mathcal N$ is the sum of $k\,\mathrm{err}^2/\mathrm{length}$ over the mesh intervals. Each term has mean at most $2$ (`Dens.mass_var`), so $E\mathcal N\le10m\le20\varrho_1T$.

An interval of length at most $1/R$ lies in one of length exactly $1/R$. That one has expected count at most $2k/R=2T/\varrho_1^2$, and a count error $x$ with $x^2\le kZ/R=(T/\varrho_1^2)Z$, so $x\le T/\varrho_1^2+Z$. So every such interval has at most $3T/\varrho_1^2+Z\le W$ observations.

*Step 3.* The hypotheses of `count_le` hold with this $W$, $V$, $A$ and $\delta_0\le\frac12$. For all fits within $\tau$ of the least loss,
$$\text{meets}\le V+3W+3+6AW+A\,k\Big(24\frac{(k-\nu)^2}{k^2}+2\frac{n^2}{k^2}|J|\tau\Big).$$
We used $\int\varphi^2\le4$. For $\tau$ small, depending on the sample, the term with $\tau$ is at most $1$.

*Step 4. Means.* The deterministic part is
$$4+(3+6A)\,\frac{5T}{\varrho_1^2}\le K'T^2,\qquad K'=K'(\beta,\varrho_1),$$
and $T^2\le(2\nu)^{2/3}\le2\nu^{2/3}$. Set $K_\varrho=2K'$. The random part is $V+(3+6A)(\mathcal N+2Z)+24A(k-\nu)^2/k$. Given $k$, the first two terms have mean at most
$$\frac{C}{\sqrt\beta}T^2+C'\sqrt\beta\,\varrho_1T^2 ,\qquad T^2=k^{2/3}.$$
Since $Ek^{2/3}\le\nu^{2/3}$, the same bound holds with $\nu^{2/3}$ after averaging over $k$. This is the step `sub_integral`. For the last term, $24A/k\le C\sqrt\beta/T^2\le C\sqrt\beta\,\nu^{-2/3}$, so its mean is at most $C\sqrt\beta\,\nu^{1/3}$.

*Choice.* First take $\beta$ with $C/\sqrt\beta\le\varrho/4$. Then take $\varrho_1$ with $C'\sqrt\beta\varrho_1\le\varrho/4$. Then take $\nu_0$ so large that the condition under *Parameters* holds and $C\sqrt\beta\nu^{1/3}+8\le\varrho\nu^{2/3}/2$ for $\nu\ge\nu_0$. $\square$

**Why it works.** A long window makes the noise in Step 1 small, and a coarse comparison makes the noise in Step 2 small. Both choices cost only a larger deterministic part. So first moments are enough. The same idea is in `SharpCount/UpsLimitTail.lean`, for one fixed density.

**What few_goal gives.** `few_goal` and `flat_piece` give a mean of at most $C\nu^{2/3}$, and no tail bound. Their majorant contains $24T\cdot6W$, and only the first moment of $W$ is known. A second moment would need fourth moments of the count errors, uniformly over intervals. Lemma 3 needs only a change of the parameters in the same proof: $\varrho_1T$ in place of $T$ in the comparison, and `flat_window` in place of `uniform_majorant`.

## 5. One cell and a row of cells

**Lemma 4 (one cell).** Consider an arm with $p_*<\infty$. For all $\eta>0$ and $K$ there are $\Lambda\ge1$ and $v_0$ such that for all $n$ and all $v\ge v_0$ with $n\psi(v)\ge\Lambda$ there is an integrable $G\ge0$ with $EG\le\eta w(v)$, and almost surely near fits have
$$|D_k(\text{cell at }v)-\kappa p_kw(v)|\le G\qquad(0\le k\le K).$$

*Proof.* Let $J$ be the cell. If the last observation of a bin is in $J$, then the bin is inside $J$ or it contains an end point of $J$ in its interior. At most two bins do the second. Conversely, an occupied bin inside $J$ has its last observation in $J$, up to a null set of samples. So $D_k(J)$ and the number in (U) differ by at most $2$. Moreover $D_k(J)$ is at most the number of bins that meet $J$.

Let $\varrho,\varepsilon,\delta$ be small numbers, chosen below, and let $K_\varrho,\nu_0,U$ be as in Lemma 3. Take $v_0$ and $\Lambda$ so large that (U) holds for $\varepsilon,\delta,K$, and by Lemma 2 also `FlatOn`, $\nu\ge\nu_0$, $\nu^{2/3}\le2w$ and $w\ge\frac h2\Lambda^{2/3}$. This is possible since $\nu^{2/3}/w\to h^{-1/3}<\frac32$. Let $H$ be a measurable set that contains the exceptional set of (U) and has the same outer probability, at most $\delta$. Put
$$G=2+\varepsilon w+(\kappa+2K_\varrho)w\mathbf 1_H+U .$$
Outside $H$ near fits satisfy the bound by (U). On $H$ both numbers $D_k(J)$ and $\kappa p_kw$ are nonnegative, and they are at most $K_\varrho\nu^{2/3}+U$ and $\kappa w$. The mean of $G$ is at most
$$2+\big(\varepsilon+(\kappa+2K_\varrho)\delta+2\varrho\big)w .$$
Choose $\varrho\le\eta/8$, then $\varepsilon\le\eta/4$ and $\delta\le\eta/(4\kappa+8K_\varrho)$, then $\Lambda$ with $2\le\frac\eta4\cdot\frac h2\Lambda^{2/3}$. $\square$

**Lemma 5 (a row of cells).** Let $\Lambda,v_0$ be as in Lemma 4. Consider cells at $v,v+h,\dots,v+(J-1)h$ with $v\ge v_0$, and with $n\psi\ge\Lambda$ at each of these points. Let $S$ be their union and
$$A=n^{2/3}\int_v^{v+Jh}\psi^{2/3}\theta^{1/3}du .$$
Then there is an integrable $G\ge0$ with $EG\le\eta A$, and almost surely near fits have $|D_k(S)-\kappa p_kA|\le G$ for $0\le k\le K$.

*Proof.* $D_k(S)$ and $A$ are the sums over the cells. Add the $J$ functions of Lemma 4. $\square$

The number $J$ may depend on $n$. No independence between cells is used.

## 6. Which range matters, and the proof of F2

Let $\Lambda\ge1$. On a critical arm with start $a$ let $J$ be the least $j\ge0$ with $n\psi(a+jh)<\Lambda$. It exists, since $\psi\to0$. Put $u_J=a+Jh$, and take the row of the cells $j<J$. Let $A_e$ be the $A$ of this row, and $A=\sum_eA_e$ over all critical ends $e$.

Let $u_*$ depend on $f$ only, such that for $a\ge u_*$ the arms are as in section 3, and on all critical arms $\theta\ge\frac12$ and $u^{5/4}\psi$ falls (`rpow_antitone`, since $\frac54<\frac32$).

**Lemma 6.** Let $\Lambda\ge1$ and $a\ge u_*$ be fixed, and $n\to\infty$.

1. $A/n^{2/3}\to\infty$.
2. $u_J/A_e\to0$ at every critical end, heavy or not.
3. The complement of the rows is met by at most $R_n$ bins of near fits, with $ER_n=o(A)$.

*Proof.* We have $n\psi(u_J)<\Lambda$. So $\psi(u_J)\to0$ and $u_J\to\infty$, since $\psi$ is continuous and positive.

(1) $A_e=n^{2/3}\int_a^{u_J}\psi^{2/3}\theta^{1/3}du$, and at a heavy end the integral tends to infinity.

(2) Put $u'=u_{J-1}$, so $n\psi(u')\ge\Lambda\ge1$. Let $\zeta\in(0,\frac12)$ and $r=\frac32(1-\zeta)<p_*$. By `rpow_antitone`, $u^r\psi$ falls beyond some $u_\zeta\ge a$. So $n\psi(u)\ge(u'/u)^r$ for $u_\zeta\le u\le u'$, and
$$A_e\ge2^{-1/3}\int_{u_\zeta}^{u'}\Big(\frac{u'}u\Big)^{1-\zeta}du=2^{-1/3}u'\int_{u_\zeta/u'}^1x^{\zeta-1}dx .$$
The last integral tends to $1/\zeta$, and $u_J/u'\to1$. So $\liminf A_e/u_J\ge2^{-1/3}/\zeta$ for every $\zeta$.

(3) There are three parts.

- *The complement of the arms.* At most $C_an^{2/3}$ in mean. This is $o(A)$ by (1).
- *Arms with $p_*>3/2$.* Take $r\in(3/2,p_*)$ with $r\le2$, so $\psi\le Cu^{-r}$. The first $n$ shells give $Cn^{2/3}\sum_jj^{-2r/3}=O(n^{2/3})$ by `shells_few`. Beyond them there are at most $n\int_{cn}^\infty\psi\,du=O(n^{2-r})=O(n^{1/2})$ observations in mean.
- *Critical arms beyond $u_J$.* Since $u^{5/4}\psi$ falls, there are at most
$$n\int_{u_J}^\infty\psi\,du\le n\psi(u_J)\,u_J^{5/4}\int_{u_J}^\infty u^{-5/4}du\le4\Lambda u_J$$
observations in mean. This is $o(A)$ by (2), since $\Lambda$ is fixed. $\square$

**In words.** Places where $\lambda=n\psi$ is bounded have about $\Lambda u_J$ observations. The places with $\lambda\ge\Lambda$ have many more bins. The centre has about $n^{2/3}$ bins, and the ends have $n^{2/3}\int^{u_J}\psi^{2/3}du$, where the integral diverges. All scales of $\lambda$ between $\Lambda$ and $n$ contribute.

**Proof of F2.** Fix $\eta>0$ and $K$. Take $\Lambda,v_0$ from Lemma 4 such that they serve for all critical ends, of which there are finitely many. Then fix $a\ge\max(u_*,v_0)$. Every bin has its last observation in one of the rows or in their complement. In the second case it meets the complement. So Lemmas 5 and 6 give an integrable $G$ with $EG\le\eta A+o(A)$, and almost surely near fits have
$$|D_k(\mathbb R)-\kappa p_kA|\le G\qquad(0\le k\le K).$$
By Markov's inequality, for large $n$, with probability at least $1-2\sqrt\eta$ near fits have $|D_k(\mathbb R)-\kappa p_kA|\le\sqrt\eta A$ for all $k\le K$. So the total count divided by $A$ is close to $\kappa$, and $D_k/D_0$ is close to $p_k$ for $1\le k\le K$. Both $(D_k/D_0)_{k\ge1}$ and $(p_k)_{k\ge1}$ are probability vectors. So the sum of all differences is small if $K$ is large (`shares_law` with $W_k=\kappa p_k$). Since $A/n^{2/3}\to\infty$, also $m/n^{2/3}\to\infty$. $\square$

The order of choice is $\eta,K$, then $\Lambda,v_0$, then $a$, then $n$. The row depends on $\eta$. This does no harm, since the shares do not contain $A$.

## 7. The number of bins

This section is not needed for the contents law. For large $n$ let $b_n$ be the solution of $n\psi(b_n)=1$ beyond $u_*$ on a critical arm. It is unique, since $\psi$ falls strictly. Let
$$A_n=n^{2/3}\sum_eB_e,\qquad B_e=\int_{u_*}^{b_n}\psi^{2/3}du,$$
with the sum over the critical ends. This depends on $f$, $n$ and the fixed number $u_*$ only.

**Proposition.** $m/A_n\to\kappa$ in probability, for all best histograms.

*Proof.* Write $A(\Lambda,a)$ for the $A$ of section 6. The proof of F2 gives, for every $\eta$, a pair $(\Lambda,a)$ such that for large $n$ we have $|m-\kappa A(\Lambda,a)|\le\sqrt\eta A(\Lambda,a)$ with probability at least $1-2\sqrt\eta$. So it is enough that $A(\Lambda,a)/A_n\to1$ for fixed $\Lambda\ge1$ and $a\ge u_*$.

*Ends that are not heavy.* They add $O(n^{2/3})$ to both sums. At a heavy end $b_n\to\infty$ and $B_e\to\infty$, so this is $o(A_n)$.

*Heavy ends.* First, $b_n=o(n^{2/3}B_e)$. This is the computation of Lemma 6 (2) with $b_n$ in place of $u'$. Next, $\int_a^{u_J}\psi^{2/3}\theta^{1/3}du=(1+o(1))\int_{u_*}^{u_J}\psi^{2/3}du$, since $\theta\to1$ and the integral diverges. It remains to compare $u_J$ and $b_n$. If $u_J\le b_n$, then $n\psi\le\Lambda$ on $[u_J,b_n]$, and this range adds at most $\Lambda^{2/3}b_n$ to $n^{2/3}B_e$. If $u_J>b_n$, then $u_{J-1}\le b_n$, since $n\psi(u_{J-1})\ge1$. So $[b_n,u_J]$ has length at most $h$, and $n\psi\le1$ there, and it adds at most $h$. Both are $o(n^{2/3}B_e)$. $\square$

For one critical end with $\psi\sim c_0u^{-3/2}$ this is $m\sim\frac23\kappa(c_0n)^{2/3}\log n$.

## 8. Continuity at 3/2

This is also proved in [contents-high.md](contents-high.md), sections 6 and 8. Here it is a short consequence of the row lemma. In Lean one of the two proofs is enough.

Let $\rho$ be functions with `IsProfile`, with $\rho_0$ for all bins, and $\pi^{(p)}_k=\mathrm{weight}(\rho,p,k)/\mathrm{weight}(\rho,p,0)$ (`lawOf`).

**Lemma 7.** $\lambda^{1/3}\rho_k(\lambda)\to\kappa p_k$ as $\lambda\to\infty$, for every $k\ge0$.

*Proof.* Take the example `ex s` with $s=5/4$ and $D=\mathbb R$. It satisfies `Shape` and `LogShape` (`ex_inClass`). Here $\psi=\frac14u^{-5/4}$ and $\theta=1+s/u\to1$, so $p_*=\frac54$ and Lemmas 4 and 5 apply. Fix $\eta\in(0,1)$ and $k$, and take $\Lambda,v_0$ from Lemma 4 for $\eta$ and $K=k$. Let $\Lambda\le\lambda_0<\lambda_1\le2\lambda_0$, and
$$I=\{u:\lambda_0<n\psi(u)<\lambda_1\}=(u',u'').$$
As $n\to\infty$, $u'\to\infty$ and $u''-u'\to\infty$.

*From last observations to cells.* Let $J$ be the number of full cells $[u'+jh,u'+(j+1)h)$ in $I$, and $S$ their union. The rest $I\setminus S$ is one interval of length at most $h$. It has at most $h\lambda_1$ observations in mean. Since $D_k$ is additive, $|D_k(I)-D_k(S)|$ is at most the number of observations in the rest. Now $n\psi\ge\lambda_0\ge\Lambda$ at the start of each cell. So Lemma 5 gives an integrable $G$ with $EG\le\eta A+h\lambda_1$, and almost surely near fits have
$$|D_k(I)-\kappa p_kA|\le G,\qquad A=n^{2/3}\int_S\psi^{2/3}\theta^{1/3}du=(1+o(1))\int_I(n\psi)^{2/3}du .$$
Since $A\to\infty$ and $\lambda_1$ is fixed, $EG\le2\eta A$ for large $n$. By Markov's inequality near fits have $|D_k(I)-\kappa p_kA|\le8\eta A$ with probability at least $\frac34$.

*Comparison with $\rho_k$.* The number $D_k(I)$ is the `tallyAt` of the window `window_ex` (`between_ex`). It counts bins by the place of the last observation too. By `IsProfile.law`, with probability tending to one near fits have
$$\Big|D_k(I)-\int_I\rho_k(n\psi)\,n\psi\,du\Big|\le\eta'\int_In\psi\,du$$
for every fixed $\eta'>0$. So for large $n$ some sample has a near fit with both bounds (`exists_fit`). Divide by $\int_In\psi\,du$. On $I$ we have $\lambda_1^{-1/3}\le(n\psi)^{2/3}/(n\psi)\le\lambda_0^{-1/3}$. Let $n\to\infty$ and then $\eta'\to0$. Then an average of $\rho_k$ over $(\lambda_0,\lambda_1)$, with a positive weight, lies between $\kappa p_k\lambda_1^{-1/3}-8\eta\lambda_0^{-1/3}$ and $\kappa p_k\lambda_0^{-1/3}+8\eta\lambda_0^{-1/3}$. Let $\lambda_1\downarrow\lambda_0$. Since $\rho_k$ is continuous, $|\lambda_0^{1/3}\rho_k(\lambda_0)-\kappa p_k|\le8\eta$. This holds for all $\lambda_0\ge\Lambda(\eta)$. $\square$

**Lemma 8.** $\pi^{(p)}_k\to p_k$ as $p\uparrow3/2$, for every $k\ge1$.

*Proof.* For $5/4\le p<3/2$ the part $\int_0^1\rho_ks^{-1/p}ds$ is at most $5$. Let $\alpha=1/p-2/3$, so $\alpha\downarrow0$. By Lemma 7, for every $\eta>0$ there is $M$ with $|\rho_k-\kappa p_ks^{-1/3}|\le\eta s^{-1/3}$ on $[M,\infty)$. Moreover $\int_M^\infty s^{-1/3-1/p}ds=M^{-\alpha}/\alpha$, and the part on $[1,M]$ is bounded. So $\alpha\cdot\mathrm{weight}(\rho,p,k)\to\kappa p_k$, also for $k=0$ with $p_0=1$. Divide. $\square$

## 9. The full contents law

`LowContentsLaw` says that laws exist for $p<3/2$. It does not say which ones, so continuity at $3/2$ does not follow from its statement alone. It is simplest to state it for `lawOf ρ`. The proof of `low_of` gives this already. The $\rho$ must be the same as in Lemma 8.

Let $\pi^{(p)}_k=\mathtt{lawOf}\ \rho\ p\ k$ for $1\le p<3/2$ and $k\ge1$, $\pi^{(p)}_k=p_k$ for $p\ge3/2$, and $\pi^{(p)}_0=0$. The parts of `ContentsLaw` are:

- *Probability vectors.* From `LawsGoal` for $p<3/2$, and from the Borel law for $p\ge3/2$.
- *Index 1.* `lawOf` is `sparse` there. *Index at least $3/2$.* By definition.
- *Continuity on $[1,\infty]$.* From `LawsGoal` on $[1,3/2)$, from Lemma 8 at $3/2$ from the left. The function is constant on $[3/2,\infty]$.
- *Convergence.* If the index is below $3/2$, use `low_of`. If it is above $3/2$, use `count_law_of_index`. If it is $3/2$ and $I(f)<\infty$, use `count_law`. If it is $3/2$ and $I(f)=\infty$, use F2.

## 10. Alternatives that were tested

**First moments and (U) only.** This is not enough. Let each cell have $w_jM$ extra bins with probability $1/M$, with one $M=M_n\to\infty$ slowly. Every cell satisfies the limit law in probability, and the means are at most $Cw_j$. But the sum of the extra bins has mean $\sum w_j$. So the mean of the total, and in general the total, is wrong. Some control of the tail is necessary.

**A second moment by subadditivity.** Suppose the majorant $G$ of a cell were a function of the observations in the cell, and subadditive over a division into $r$ parts. Given the counts, the parts are independent. If $a=\sup EG^2/\nu^{4/3}$ and the means are at most $C\nu^{2/3}$, then division gives $a\le C^2r^{2/3}+r^{-1/3}a$, if $a$ is finite. So a second moment would follow from the first. But `MeetD` does not say that the majorant is local, so few_goal would have to be restated. This is longer than Lemma 3.

**Upper bound for the mean by comparison with truncated densities.** The mean convergence `oracle_sharp_count_mean` is for one fixed density on $[0,1]$. It does not give a bound that is uniform over the cells. A monotone coupling does not help either, because the number of bins is not monotone in the sample.

**Truncation.** Lemma 3 is the truncation argument. The truncation is at $K_\varrho\nu^{2/3}$, and Lemma 3 bounds what is above it.

## 11. Numerics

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

The part of the mean above $1.5Em$ gets smaller as $\lambda$ grows, as Lemma 3 predicts. The values for $\lambda=3$ agree with [contents-tame.md](contents-tame.md), section 8. A run with $\lambda=1000$ gave $0.224$ for $k=1$. The optimizer misses many singletons there, so I do not use it. Without the refinement the shares are wrong already at $\lambda=30$.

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

## 12. Plan for Lean

The line counts are guesses. Names without a file are in `lean/TameBins`.

| | Part | Reuse | Lines |
|---|---|---|---:|
| 1 | Comparison with few places: `flat_unit` with $\varrho_1$ | `exists_mesh`, `mesh_patch`, `consec_card` (`LineCount/Mesh`), `prim_two` (`LineCount/Modulus`), `Dens.mass_var` (`H1Counts/Upper`), `modulus_long` (`FewModulus`) | 90 |
| 2 | occupied $\le V+A\cdot$ loss on $[0,1]$ with small $EV$ | `flat_window` (`SharpCount/WindowFlat`), `loss_energy`, `time_ne`, `ups_le_of_imp` (`SharpCount/WindowLoss`), `occupied_le_ups`; copy of `ups_long` | 45 |
| 3 | Lemma 3 | `count_le` (`FewCount`), `sub_integral`, `sub_ae` (`NearLaw`), `tally_moments` (`LineUpper/Mean`); variant of `Few.flat_piece` | 150 |
| 4 | Lemma 2: convergence in $C^1$, `FlatOn`, $\nu$ and $w$ | `drop`, `hasDerivAt_psi`, `exists_drop_lim` (`SparseEndsLimit`), `End.f_pt` | 130 |
| 5 | $D_k(S)$: additive, at most `meets`, differs from the bins inside by at most 2 | `lastIn`, `allAt`; pattern of `Finite.straddle` | 70 |
| 6 | Lemma 4 | parts 3 to 5, (U) as `CellGoal`, `toMeasurable` | 90 |
| 7 | Lemma 5 | pattern of `MeetD.sum` | 50 |
| 8 | Lemma 1, with a local form of `rate_at_end` | `index_le`, `exists_bound`, `arm_moment` (`ProfileTailsIndex`), `IsEnd.rate_of_falls` (`MomentEnds`), `rate_at_bounded`, `rate_integrable_of_ends` (`MomentMain`) | 120 |
| 9 | Arms with $p_*>3/2$ | `shells_few` (`SparseEndsThin`), `exists_bound`, `MeetD.tally` | 60 |
| 10 | Lemma 6, the rest | `Nat.find`, `rpow_antitone`, `MeetD.union` | 120 |
| 11 | F2: Markov, shares, `Likely` | `meet_markov`, `shares_law`, `Finite.ae_links`; end of `Assembly.law_of_window` | 130 |
| | **F2, given (U)** | | **1,055** |
| 12 | Lemma 7 | `ex`, `window_ex`, `between_ex`, `total_avg`, `exists_fit`, `fail_and`, `le_of_avg`, `ge_of_avg` (`ProfileRho*`), part 7 | 150 |
| 13 | Lemma 8 | `weight`, `lawOf` | 130 |
| 14 | `ContentsLaw` | `low_of` stated for `lawOf ρ`, `count_law`, `count_law_of_index` | 75 |
| | **All, given (U)** | | **1,410** |
| | Section 7, not needed for `ContentsLaw` | part 10 | 80 |

**Together with contents-high.md.** Lemma U for all arms needs rows 1, 2, 4 and 8 to 18 of the plan there (section 10), about 1,820 lines. The two plans overlap in three places, which are counted here and not there:

- row 5 there, the tail lemma, is parts 1 to 3 here;
- rows 6 and 7 there, the limit of $\rho_k$ and the limit $p\uparrow3/2$, are parts 12 and 13 here, and these are shorter because they use part 7;
- the convergence in $C^1$, which row 18 there uses, is in part 4 here.

Row 3 there is only for the short route to the limit of $\rho_k$ and is not needed. So the whole of `ContentsLaw` is about $1410+1820=3230$ lines from here.

**Points to watch.**

- `Power` and `other_end` ask for $p<3/2$, so they do not apply here. `Slow` asks for a growth condition for every $\beta>1$, which fails at $p_*=3/2$. The lemmas `rpow_antitone`, `shells_few`, `exists_cover` and `index_le` do apply.
- Part 6 needs one integrable function that bounds $|D_k-\kappa p_kw|$ for $0\le k\le K$. This has the form of `MeetD`, with another quantity in place of `meets`. A definition with this quantity as an argument would serve for parts 6, 7, 10 and 11.
- Part 1 with $\varrho_1=1$ is `flat_unit`, up to constants. Part 3 with one fixed $\varrho$ implies the bound of `flat_piece` for $\nu\ge\nu_0$. So these parts can replace the old ones, if someone wants fewer lines.
- Parts 1 to 5 and 8 to 10 do not use (U) and can start now.

## 13. What is open

- *Lean.* Section 7, the first order of $m$ at index $3/2$, is not in Lean. The rest is, in the files `Critical*.lean` in `lean/TameBins`.
- *Convergence almost surely* is not proved here.
