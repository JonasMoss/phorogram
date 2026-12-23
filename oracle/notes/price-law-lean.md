# Theorem P in Lean: a plan (draft)

Goal: `∃ c, PriceLaw c`, with `PriceLaw` from [Slope.lean](../lean/PriceLaw/Slope.lean): $A(s)=s^{-5/6}(P(s)-C)\to c$ as $s\to0+$. Corollaries B and C are already in Lean with this hypothesis. The proof is section 6.1 of [limit-constants.md](limit-constants.md) on a fixed mesh, with sums only.

**Status.** Worked out on paper by one agent, not refereed. Nothing is in Lean. Sections 2 to 5 are complete in outline, but some constants are not written out. There is no contract file yet.

## 1. Two simplifications

**The function $h$.** $h(x)=\mathbb E|x+g|-|x|=\mathbb E(|g|-|x|)_+$, since $\frac12(|x+g|+|x-g|)=\max(|x|,|g|)$. So $h\ge0$, $h$ is 1-Lipschitz, $|h(x)-h(x')|\le|x-x'|\,\mathbb P(|g|>\min(|x|,|x'|))$, and $\int h=\mathbb Eg^2=1$. The step (3.1) is exact for sums, because $\mathbb E|x+S_k|-|x|$ telescopes.

**(S) of the referee holds.** I checked it. There is a shorter form without a Riemann sum. Let $K(z)$ be the mean cost of one block of length $N_1$ from $z$, $m(x)=N_1^{-1/2}K(x\sqrt{N_1})$, $a=\int m$ and $\psi=m-ah$. Then $\int\psi=0$, $|\psi|\le Ce^{-cx^2}$, and for $i\ge1$
$$|\mathbb E\psi(x+\sqrt i\,g)|=\Bigl|\int\psi(z)\bigl(\varphi_i(z-x)-\varphi_i(x)\bigr)dz\Bigr|\le\frac Ci .$$
Also $\sum_{i<R}\mathbb Eh(x+\sqrt i\,g)=\sqrt R\,h(x/\sqrt R)$ exactly. So the mean cost of $R$ blocks is $\sqrt{N_1}\,(a\sqrt R\,h(x/\sqrt R)+O(1+\log R))$.

**S5 can be avoided.** Neither the comparison of $a_N$ on two meshes nor the convergence of $a_N$ is needed. Take $s=n^3s'$. Give the price $s'$ the mesh $d$ and the price $s$ the mesh $nd$. Then $d/\sigma'=nd/\sigma$, and both constants are the same number $a_N(\rho)$ by scaling. Other pairs follow from `priceP_mono`: for $s'\to0$ choose $n=q4^k$ with $Q\le q<4Q$ and $s\le n^3s'\le(1+1/Q)^3s$. The step by the factor $q$ is one use of Lemma C with a constant that depends on $Q$. The comparison of a fine and a coarse mesh does not vanish. It is inside Lemma E.

## 2. The sandwich on the mesh

$W=$ `path d g`, $\ell=md$, $c'$ is the interpolation `Itp` of an optimum $\pi'$ for $s'$, and $e=W-c'$. A cell $x$ is a *contact* if $e_xe_{x+1}\le0$. $Z'$ is the set of contacts with $0$ and $m$. It contains $\pi'$. For $Z\subset[p,q]$ with $p,q\in Z$ let $\mathrm{cub}\,Z=\sum_xd\,w_Z(x)^2/12$, with $w_Z(x)$ the width of the gap that contains the cell $x$, and
$$M_s(Z)=\min_{p,q\in K\subset Z}\bigl(\mathrm{cub}\,K+s\cdot\#\text{bins}\bigr)-\mathrm{cub}\,Z .$$

* **Lemma A1 (separation).** $Z$ has a subset with the same ends, spacing at least $\beta$ (if $\ell\ge\beta$), and cubes at most $\mathrm{cub}\,Z+C\beta(\ell+\mathrm{cub}\,Z)$. Go from left to right and take the next point at distance at least $\beta$. Each new bin is one gap plus a slack below $\beta$.
* **Lemma A2 (above).** $\mathrm{opt}_s\le F(\pi')+M_s(Z')+r$. Apply A1 to the optimal $K$. For the noise use $(a+b)^2\le(1+\kappa)a^2+(1+1/\kappa)b^2$, with $\kappa\ll s$.
* **Lemma A3 (below).** $\mathrm{opt}_0\le F(\pi')+s'|\pi'|-M_{s'}(Z')+r$. Apply A1 in each bin of $\pi'$. There the cross term vanishes, because $c'$ is linear and $e=0$ at both ends (`stepOf_split`).
* **The error.** At a contact $|e_x|\le|\Delta W_x|+|\Delta c'_x|$. Use $\sum_x(\Delta c'_x)^2\le d\cdot\text{energy}$ and $(\Delta W)^2\le\theta+(\Delta W)^4/\theta$. So $\mathbb Er/\ell\to0$ as $d\to0$ for fixed $s,s',\kappa,\beta$, uniformly in $\ell$. $r$ is an explicit measurable function of $g$.
* **Lemma A4 (blocks).** Let $M_J=M_s((Z\cap J)\cup\{\text{ends of }J\})-s$. It is $0$ if $J$ has no contact. Then $|M_s(Z)-\sum_JM_J|\le5sV+2s$ with $V$ the number of visited blocks. The comparison holds cell by cell, for the widths. With $N=1$ this gives the crude bound $M_s(Z)\le C s(V_1+1)$.
* **Lemma A5 (stability).** If two sets with the ends of a block of length $N\sigma$ have Hausdorff distance at most $\eta\sigma$, then $M_J$ changes by at most $C_N\eta s$. With the ends included, contacts near the end of a block need no extra estimate.

## 3. One scale, on $[0,\ell]$

Curves are $u:\mathbb N\to\mathbb R$ with $\sum(\Delta u)^2/d\le\Lambda\ell$. $T_\tau(u)=\sum_J\sqrt\tau\,h((W-u)(t_J)/\sqrt\tau)$. The trees have the lengths $4^i\tau$ up to a top length in $[\tau_1,4\tau_1)$. $\tau_1$ is a constant that depends only on $\Lambda$.

**Lemma B1 (one list).** Let $0\le X_k\le b$ be functionals of the block $k$ and of a start that depends only on earlier blocks, with conditional mean $\mu_k$. For $0<\theta b\le1$, $\mathbb P(|\sum(X_k-\mu_k)|>\theta b\sum\mu_k+H/\theta)\le2e^{-H}$. *Proof.* $e^{\pm x}\le1\pm x+x^2$ for $|x|\le1$ gives $\mathbb E\exp(\pm\theta(X-\mu)-\theta^2b\mu)\le1$. Induction over the blocks. No Freedman inequality is needed.

**Lemma B2 (lists).** A list gives some tree intervals a level $W(t_I)+z\varrho$, $|z|\le Z$. This is known at the start of $I$. The tree has at most $2\ell/\tau$ nodes. By the binomial theorem the number of lists of size at most $n_*$ is at most $e^{2\ell}((2Z+1)/\tau)^{n_*}$.

**Lemma B3 (wild intervals).** Let $a=A\log(e/\tau)$. An interval of length $w$ is wild if the oscillation of $W$ on it exceeds $a\sqrt w$. The blocks in wild intervals number at most $\ell\tau^2$, outside an event whose probability tends to $0$ as $\ell\to\infty$. Use $\mathbb P(\max|S_j|>\lambda)\le4\mathbb P(S_n>\lambda)$, and B1 with the top intervals as blocks.

**Lemma B (one scale).** Let $X(\omega,z)$ be a block functional with $0\le X\le B\sqrt\tau$, $\mathbb EX(\cdot,z)\le B\sqrt\tau e^{-|z|/\sqrt\tau}$ and $X\le B\sqrt\tau e^{-a}$ if the path stays at distance at least $a\sqrt\tau$. Let $T_w(u)\le A_0\ell$ for all curves and all tree lengths $w\ge\tau$, with a constant $A_0$. Then outside an event whose probability tends to $0$ as $\ell\to\infty$, for all curves,
$$\Bigl|\sum_{J\text{ in good leaves}}(X_J-\mathbb EX_J)(v_u)\Bigr|\le C\ell\,\log^C(e/\tau)\,\tau^{1/12}\delta^{-1/3}+CB\ell\tau .$$
*Proof.* Leaves are as in limit-constants.md, section 3, with $\varrho=\delta\sqrt\tau$. Of length $w$ there are at most $C\Lambda\ell w/\varrho^2$. Of these at most $CaA_0\ell w^{-1/2}$ are active and tame. And $\min(\alpha w,\beta w^{-1/2})\le\alpha^{1/3}\beta^{2/3}$. So $n_*\le C\log^C(\delta^2\tau)^{-1/3}\ell$. Use B1 and B2 with $H=3\ell+n_*\log((2Z+1)/\tau)$, $b=B\sqrt\tau$, $\sum\mu\le CBA_0\ell$.

**Lemma C (chain).** With $\delta=\tau^{1/20}$: outside an event whose probability tends to $0$, $T_\tau(u)\le A_0\ell$ on all scales, and $|T_{\tau/q}(u)-T_\tau(u)|\le C_q\tau^{1/20}\ell$. *Proof.* At the top $T\le\ell\tau_1^{-1/2}$. Then recursion: the factors $1+C\tau^{1/20}$ have a product of at most $2$ for small $\tau_1$. There are finitely many scales between $\tau_1$ and $\tau'$, since $s'$ and $d$ are fixed while $\ell\to\infty$. So no moments, no Hölder and no analogue of Lemma 4 are needed.

## 4. Thinning for all curves

**Lemma D (mean).** $m_N\le Ce^{-cx^2}$ uniformly in $N$, by A4 with $N=1$ and a bound for the visited cells. With $\tau=RN\sigma$ and section 1, the mean of $\sigma^{-5/2}\sum_{J'\subset J}M_{J'}$ is $a_N(\rho)\sqrt\tau h(x)$ up to $C\sqrt\tau\,(R^{-1/2}(1+\log R))^{1/2}e^{-|x|}$.

**Lemma E (levels instead of curves).** Let $|u-v|\le b=2\delta\sqrt\tau$ on $J$. Outside an event $E'$ the contacts of $W-u$ on the fine mesh and of $W-v$ on the coarse mesh, with the block ends, have Hausdorff distance at most $2\eta\sigma$. And $\mathbb P(E')\le p\to0$ as $\rho\to0$, then $\delta\to0$, for fixed $\eta,N,R$, uniformly in $n$ and the start. *Proof.* Cut $J$ into intervals of length $\eta\sigma/2$. In each take the first cell whose step meets $[v-b,v+b]$, and restart there. Look at $k$ coarse times $t_i=q_0^{-i}\eta\sigma/2$. The path is above $v+b$ at one of them outside probability $(1-p_0)^k+4k/q_0$, by independent increments and Chebyshev. Below in the same way. Steps longer than $b$ are excluded by the fourth moment.

**Lemma F.** For $s\le s_0$ there is an event with probability tending to $1$ as $\ell\to\infty$ on which all curves satisfy $|\sigma^{-5/2}M_s(Z(u))-a_N(\rho)T_\tau(u)|\le\varepsilon\ell$, uniformly in $n$. *Proof.* A4, then B for three functionals: the block costs, the number of visited blocks, and the indicator of $E'$. Then A5, D and E.

## 5. The end of the proof

Let $G$ be the good event, with energy at most $\Lambda\ell$. On $G$, pathwise,
$$\mathrm{opt}_s\le\mathrm{opt}_{s'}+(s/s')^{5/6}(\mathrm{opt}_{s'}-\mathrm{opt}_0+r)+r+s^{5/6}\varepsilon\ell .$$
Always $\mathrm{opt}_s\le\mathrm{opt}_{s'}+Cs(\ell/\sigma+1)+r$. The optimum $\pi'$ has disappeared, so no measurable choice is needed. Take means. `priceP_mul_le` bounds $\mathbb E\,\mathrm{opt}_s$ and $\mathbb E\,\mathrm{opt}_0$ from below, `priceRisk_near` bounds $\mathbb E\,\mathrm{opt}_{s'}$ from above, and `priceP_zero` gives $P(0)=C$. First $\ell\to\infty$ for fixed $d$, then $d\to0$. This is (6.1) for $s=n^3s'$. With `priceP_mono` and `priceP_order`, $\limsup A\le\liminf A<\infty$. Positivity is `PriceLaw.pos`.

## 6. Lemmas, lines and risk

| Part | Needs | Lines | Risk | In `oracle/lean` |
|---|---|--:|---|---|
| A1 to A3, error | | 700 | medium | `stepOf_split`, `exists_best`, `Itp`, `energy_le` fit |
| A4, A5 | | 400 | medium | `lo`, `hi`, `tot` give the widths. No functional over subsets of $Z$ exists |
| $h$, section 1, D | A4 | 450 | medium | `gaussLaw_sum`. `Count/Tanaka` not compared |
| B1 to B3 | | 650 | medium | `sig_indep`. `block_max` has only fourth moments, too weak for B3 |
| B, C | B1 to B3, $h$ | 1100 | **high** | `Count/Entropy`, `Count/ListedTail` are for Poisson paths on $[0,1]$. Only a model |
| E | | 400 | medium | `sig_indep`, `no_pin` as a model |
| F | A, B, C, D, E | 500 | medium | |
| Section 5 | A, F | 300 | low | all of `Budget` fits. `ind` in `SharpCount/BlockMean` |

The sum is about 4500 lines, a guess. I would expect 4000 to 7000. A, ($h$, D), (B1 to B3) and E can run in parallel. The riskiest step is Lemma B, the count of active leaves with relative levels.

## State and next steps

* Done here: the check of (S), the shortcut on $[0,\ell]$, a way around S5, the lemma table.
* Not done: the contract in Lean. No draft exists and no Lean was run. Start with `hat`, `contacts`, `cub`, `thin`, `locT`, `aN` and the statements of A2, A3, B1, B, F and section 5.
* Not done: S1 to S5 and S7 in limit-constants.md. That file is unchanged. The text for them is in the [second reading](../reviews/limit-constants-referee.md). Its status lines still say "not refereed" for section 6.1 and section 14.
* Next in limit-constants.md: put (S), in the form of section 1, in place of the proofs of Lemmas 6 and 7. The simulation of $c^*$ uses inverse local times, so keep one remark that $c^*=\lim g(\lambda)/\lambda$.
* Section 15.1 there should point here, and say that Corollaries B and C are now in `oracle/lean/PriceLaw`.
* Still to read: exact statements in `Count/Bernstein`, `Count/LeafSum` and `Count/Tanaka`.
* A second reader should check Lemmas B and E and the use of $n=q4^k$ before any Lean work.
