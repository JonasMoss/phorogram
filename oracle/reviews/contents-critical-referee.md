# Referee report on `contents-critical.md`: the contents law at index 3/2

*Referee report by an AI agent.*

This agent did not write [the note](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/contents-critical.md). I read the whole note, the definitions in `Defs.lean` and `Goals.lean`, and the statements (and where needed the proofs) of the cited Lean lemmas. Nothing was built in Lean.

## Verdict

**Correct, given (U).** I found no false step in the proof of the contents law, no wrong quantifier order and no hidden uniformity in $f$. Lemma 4, the new part, is right with the parameters as chosen, and its constants depend on $\varrho$ only. The cases of section 8 add up to `ContentsLaw`.

There are two gaps. Neither touches the contents law on paper:

1. The claim $m/A_n\to\kappa$ in Theorem F2 is not well posed and rests on a comparison that is not proved.
2. (U) is not `InsideLaw` for a moving window. With `InsideLaw` as it stands the proof fails. This matters for Lean.

| Part | Verdict |
|---|---|
| (U) | stated correctly on paper, plausible, and what is used (findings 2, 3, 4) |
| Lemma 1 | correct |
| Lemma 2 | correct, $\theta\to1$ is enough for $C^1$ |
| Lemma 3 | correct, also for outer probabilities (finding 3) |
| Lemma 4 | correct |
| Lemma 5 | correct (finding 6) |
| Section 6, the shares | correct |
| Section 6, the count $m/A_n$ | true, but a proof is missing (finding 1) |
| Lemma 6 | correct (finding 5) |
| Lemma 7 | correct |
| Section 8 | correct |

## Findings

### Errors

None.

### 1. (gap) The count: $A_n$ depends on $\Lambda$ and $u_1$

*Where.* Theorem F2 ("$m/A_n\to\kappa$, where $A_n$ is the sum in section 5") and the end of section 6 ("By Lemma 5, $A=(1+o(1))\dots$ for all choices").

*Problem.* Section 6 takes $\Lambda,u_1$ after $\eta$. It shows $|D_0-\kappa A(\Lambda,u_1)|\le\eta A(\Lambda,u_1)$ for one pair $(\Lambda,u_1)$ that depends on $\eta$. So no single sequence $A_n$ has been compared with $m$. The bridge is the sentence at the end of section 6. Lemma 5 does not state it, and it needs an argument, because $\theta^{1/3}$ is not $1+o(1)$ near a fixed $u_1$ and critical arms need not be heavy.

*Repair.* Define $A_n=n^{2/3}\sum_e\int_{u_*}^{b_n(1)}\psi^{2/3}du$ with one fixed $u_*$, and add to Lemma 5:

> (4) For fixed $\Lambda$ and $u_1$: $A(\Lambda,u_1)/A_n\to1$.

*Proof.*

- An arm that is not heavy adds $O(n^{2/3})$ to both sides, which is $o(A_n)$ by (1). So does the range between $u_*$ and $u_1$.
- At a heavy arm $\int\psi^{2/3}$ diverges and $\theta^{1/3}\to1$. So the factor $\theta^{1/3}$ changes the integral by a factor $1+o(1)$.
- The ranges $[u_1,b_n(1)]$ and the union of the cells differ by a part of $[b_n(\Lambda)-h,b_n(1)]$. There $n\psi\le2\Lambda$ for large $n$. So this part gives at most $(2\Lambda)^{2/3}(b_n(1)+h)$, which is $o(A_e)$ by (2) with $\Lambda=1$. $\square$

`ContentsLaw` does not contain the count. If only `ContentsLaw` is wanted, drop the claim from F2, and keep $m/n^{2/3}\to\infty$, which section 6 does prove.

### 2. (gap, for Lean) `InsideLaw` has the wrong scale for (U)

*Where.* Section 2, last sentence, and row 5 of the plan ("(U) as `InsideLaw`").

*Problem.* `InsideLaw f u w ε K` allows the error $\varepsilon n^{2/3}$. (U) has the error $\varepsilon w_i^*=\varepsilon n_i^{2/3}\int_{J_i}(f|f'|)^{1/3}$. For a fixed window the two are equivalent. For moving windows they are not. In a cell with $n\psi\approx\Lambda$ we have $w_j\approx h\Lambda^{2/3}$, a constant, so an error $\varepsilon n^{2/3}$ says nothing there. The sum of these errors over the cells, about $b_n/h$ of them, is far larger than $A$.

*Repair.* Use `InsideLaw f u w (ε * ∫ x in u..u + w, rate f x) K`, or a new definition with the error relative to $w^*$. Note that `InsideLaw` has `k < K` for the sizes $k+1$, which agrees with $1\le k\le K$.

### 3. (unclear) The scope of Lemma 3

*Where.* Lemma 3 and its uses in section 6 and Lemma 6.

*Problem.* Two things are not said.

- The cells $[u_j,u_j+h]$ are defined from a start $u_1$, and section 6 takes $u_1$ from Lemma 3. So Lemma 3 must hold for **all** intervals $[v,v+h]$ with $v\ge u_0$, and not for the cells of one division. Its proof gives this without change.
- The cells are defined on critical arms, $p_*=\frac32$. Lemma 6 uses them at $p_*=\frac54$.

*Repair.* "Let $e$ be an arm with $p_*<\infty$. For all $\varepsilon,\delta,K$ there are $\Lambda,u_0$ such that for all $n$ and all $v\ge u_0$ with $n\psi(v)\ge\Lambda$, the bounds of (U) hold for the window $[v,v+h]$ ..." In F2 take the maximum over the finitely many arms.

### 4. (unclear) (U) is better stated without sequences

*Where.* Section 2.

*Remark.* The limits that occur are, after division by $f(a)$, exactly
$$\varphi_1(s)=\frac1{1+(\sqrt2-1)s},\qquad\varphi_2(s)=\frac1{1-(1-\frac1{\sqrt2})s},$$
$\varphi_1$ for arms to the right ($+\infty$, right side of a pole) and $\varphi_2$ for arms to the left. Lemma 2 divides by $f(t_j)$, and $t_j$ is the left end of the window only in two of the four cases. So a constant factor has to be moved. This is harmless, but Lean will ask for it.

*Proposal.* State (U) as follows, for $\varphi\in\{\varphi_1,\varphi_2\}$:

> For all $\varepsilon,\delta,K$ there is $\varrho>0$ such that for all $n$ and all $a,w$ with $w>0$, $n\int_a^{a+w}f\ge1/\varrho$ and
> $$\Bigl|\frac{f(a+ws)}{f(a)}-\varphi(s)\Bigr|+\Bigl|\frac{wf'(a+ws)}{f(a)}-\varphi'(s)\Bigr|\le\varrho\quad(-\varrho_0\le s\le1+\varrho_0)$$
> the conclusion holds with outer probability at least $1-\delta$.

Here $\varrho_0>0$ is fixed and $f$ is $C^1$ on the larger window. This follows from the form with sequences, and it is all that is used. Then Lemma 3 is one line from Lemma 2. For Lemma 3 $\varrho$ may depend on $f$ and $D$. One should say that $f$ is any `Density`, $D$ any `IsDomain`, and that the two bounds hold for one $\tau$.

### 5. (unclear) Lemma 6: which bins are counted

*Where.* "except that the two ends of the interval cost at most two cells".

*Problem.* `IsProfile.law` counts the bins whose *last observation* lies in the interval (`tallyAt`). Section 6 counts bins inside cells. The step between them is not written.

*Repair.* A bin with its last observation in the interval lies inside a full cell, or contains a boundary point of a cell, or meets one of the two incomplete cells at the ends. Lemma 4, for the two full cells that contain the incomplete ones, bounds the last kind by $C_\varrho\lambda_1^{2/3}$ in mean. This does not depend on $n$, and the number of full cells tends to infinity. So it is $o(A)$. Conversely, a bin inside a full cell has its last observation in the interval.

### 6. (small) Lemma 5

- "For fixed $\Lambda$ and $u_1$" needs $u_1\ge u_*$, where $u_*$ depends on $f$ only: the arms exist, $\psi$ decreases strictly, and $\theta\ge\frac12$. The constant $c$ in (2) must not depend on $\eta$. It does not, but this is what makes "$\liminf\ge c/\eta$ for every $\eta$" work, so say it.
- The last bullet of (3) uses $\psi(b-h)/\psi(b)\to1$, that is $\psi'/\psi\to0$.

### 7. (small) Other places

- Theorem F2 does not mention the domain $D$ (`IsDomain f D`). The result is for each $D$.
- "Bins that meet $J$" means bins with an *observation* in $J$ (`meets`). The case distinction in section 6 is right only with this meaning. Say it once in section 1.
- `exists_drop_lim` gives only that the limit exists. $p_*\ge1$ is `one_le_lim`.
- `ae_links` does not say that best histograms are near fits. It says that every best list of contents is, for every $\tau>0$, the list of a fit within $\tau$. That is what is needed.
- Lemma 2: "uniformly in $n$" can go, since $n$ does not occur.
- Lemma 4: $\nu_0$ is fixed twice ("Parameters" and "Choice"). Take the maximum. The random variable $Z$ of `modulus_long` is nonnegative only almost surely, so use its positive part in $U$.
- Plan, row 1: `prim_two` is in `LineCount/Modulus`, not in `LineCount/Mesh`. `mass_var` is `Dens.mass_var`.
- Section 7: the remark "Another agent may prove Lemma 6" is about the work and not about the mathematics.

## Is (U) plausible?

Yes. I tried to break it and could not.

- The scaling is right: $w^*=N^{2/3}\int_0^1(\phi|\phi'|)^{1/3}$ for the conditional density $\phi$ on $[0,1]$ (`Win.rate`).
- What lies outside $J_i$ does not matter, since $f$ is regular on a neighbourhood whose length is a fixed share of $w_i$. Without the words "on a neighbourhood" this would need another argument at the ends of the window.
- Some condition like $\varphi'\ne0$ is needed. If $\varphi$ is constant, then $w_i^*=o(N_i^{2/3})$, and nothing makes the count follow $w_i^*$.
- For one fixed window it is `window_goal`, in Lean.
- [contents-lean.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/contents-lean.md), section 3, has a short way from a fixed density to a sequence: transport $\varphi_i$ to $\varphi$ by the increasing map $T_i$. I checked the main point. The count error of a bin changes by the factor $1+o(1)$ because $T_i'\to1$. The bias $\frac1{2h}\iint(\varphi(x)-\varphi(y))^2$ does too, for bins of every length, since $\varphi'$ has one sign and $\varphi_i'/\varphi'\to1$ uniformly. So `unit_law` applies to the moved histogram. What is still missing is a uniform form of the cheap cuts at the two ends (`hcut₁`, `hcut₂` in `inside_law`). The note should cite this section.

## Simplifications

1. **Lemmas 3 and 4 in one statement.** For every $\eta$ and $K$ there are $\Lambda,u_0$ such that for each cell beyond them there is an integrable $G\ge0$ with $EG\le\eta w$, and almost surely all near fits have $|D_k(\text{cell})-\kappa p_kw|\le G$ for $0\le k\le K$. Take
$$G=\varepsilon w+(\kappa+2K_\varrho)w\,\mathbf 1_{H}+U,$$
with $H$ a measurable hull of the bad event. This has the form of `MeetD`. After that no bad events, no outer probabilities and no $\varepsilon,\delta,\varrho$ are needed. Section 6 is a sum of means and one use of Markov's inequality.
2. **One row lemma for F2 and Lemma 6.** For consecutive cells beyond $(\Lambda,u_0)$ on one arm with $p_*<\infty$, with $A=\sum w_j$, the total error has mean at most $\eta A+C$. F2 adds Lemma 5. Lemma 6 adds the two end cells.
3. **No separate start of the arms.** `exists_cover` holds for all large $a$, and the constant of the Mild set may depend on $a$. Take $a=u_1$. Then the second part of Lemma 5 (3) disappears.
4. **No level $b$.** Let $J$ be the first $j$ with $n\psi(u_j)<\Lambda$, and use the cells $j<J$. Lemma 3 asks for $n\psi\ge\Lambda$ at the start of a cell only. Beyond $u_J$ there are at most $4\Lambda u_J$ observations in mean, so the incomplete last cell disappears too. In (2) use $n\psi(u_{J-1})\ge\Lambda$. No intermediate value theorem is needed.
5. `Finite.split_count` holds for any finite set of windows, so its proof covers a number of cells that grows with $n$. Only the form of the rest (intervals $S_k$) has to be changed to one set.

## What I checked and found correct

**Lemma 1.** By `index_le` all live arms have $p_*\ge\frac32$. If no critical arm is heavy, the rate $\psi^{2/3}\theta^{1/3}du$ is integrable there. For $p_*>\frac32$ (also $p_*=\infty$), `exists_bound` with $r\in(\frac32,p_*)$ and `arm_moment` with $\frac12<q<r-1$ satisfy their hypotheses. `IsEnd.rate_of_falls` asks for the moment near the end only, for $f\ge0$ and differentiable near the end, and for $f$ falling with the distance. All hold on a live arm, since $|\log t|=u\le$ `ell f` there (`le_ell`). At infinity an end that is not live has $f=0$. A side of a pole that is not live has bounded $f$, so `rate_at_bounded` applies side by side. The remark on `rate_at_end` is right: it asks for the moment of the whole density. The proof also covers the case without critical arms.

**Lemma 2.** $tf'/f=-\theta$ on a live arm, so the formula with the exponential is right at infinity and at poles. The scaled derivative is $-\theta(t_jy)/y$ times the ratio. So $\theta\to1$ gives convergence of the function and of the derivative, uniformly for $y$ in compact subsets of $(0,\infty)$. No second derivative is used. The signs in $\psi'/\psi=\pm(1-\theta)$ are right, and so are $\nu_j$ and $w_j$. The ratio $\nu_j^{2/3}/w_j\to h^{-1/3}=1.424<2$. `Win` and `FlatOn` hold on closed cells.

**Lemma 3.** The negation gives $n_i$ and cells with $u\ge i$, $n_i\psi(u)\ge i$ and outer probability of failure above $\delta$. Pass to one arm. $\psi$ is bounded, so $n_i\to\infty$, and $N_i\ge c\,n_i\psi\to\infty$. (U) says that the same outer probability is at most $\delta$ for large $i$. No measurability and no additivity is used, so outer probabilities do no harm.

**Lemma 4.**

- *Conditioning.* `sub_integral` and `sub_ae` give what is used: given which observations are in $J$, they are independent with the density $\varphi$, and a bound $b(k)$ for the mean given $k$ may be averaged. $V$, $Z$ and $\mathcal N$ must be defined for every $k$, and may be $0$ outside $\frac\nu2\le k\le2\nu$. The term $(k-\nu)^2$ is not conditioned.
- *Few or many.* Both inequalities are right, and $8$ is a correct bound.
- *Step 1.* `flat_window` with $t_0=0$, $t_1=1$ asks for $T\ge2$, $k=T^3$, $1\le\beta\le T/2$ and $\beta\le T$. All follow from $T\ge2\beta$, $\beta\ge1$ and $T\ge2$. The energy is $k\,\mathrm{loss}/\frac12$, so $A=2CT\sqrt\beta$. `occupied_le_ups` is for H¹ densities, which holds by `Win.h1`.
- *Step 2.* $\varrho_1T\ge2$ gives $m\le2\varrho_1T$ and $R\ge4$. `modulus_long` at $2R$ asks for $1\le2R\le2T^2$, which holds since $\varrho_1\le1$, and gives $EZ\le\sqrt2\,C\varrho_1T$. `mesh_patch` asks for distance at least $2s=1/R$, and its error is $k(8s+m^{-2})=k(4/R+m^{-2})\le5T/\varrho_1^2$, since $k/R=T/\varrho_1^2$. $E\mathcal N\le2\cdot5m\le20\varrho_1T$. For short intervals $x^2\le(T/\varrho_1^2)Z$, and the count is at most $3T/\varrho_1^2+Z\le W$.
- *Step 3.* `count_le` gives exactly the displayed bound, with $6\cdot4=24$ and $\delta_0\le\frac14$. It holds for every density on the line and every order connected $D$, and $f$ need not be square integrable elsewhere. The term with $\tau$ is at most $1$ for a small $\tau$ that depends on $n,k,J$.
- *Step 4.* The deterministic part is at most $K'T^2$. The random part has mean at most $\frac C{\sqrt\beta}T^2+C'\sqrt\beta\varrho_1T^2$, and $24A/k=48C\sqrt\beta/T^2$. So $EU\le\varrho\nu^{2/3}$ comes out, as $\frac14+\frac14+\frac12$ of $\varrho\nu^{2/3}$.
- *Order and dependence.* $\beta$ from $\varrho$, then $\varrho_1$ from $\varrho,\beta$, then $\nu_0$. All constants come from lemmas that are uniform over `Flat` densities. So $K_\varrho$ and $\nu_0$ do not depend on $f$, $J$, $n$ or $D$.

**Lemma 5.** (1), and (2) with $v^{\eta-1}$ and the limit $1/\eta$, are right. (2) holds at every critical arm, heavy or not. I tested $A_e/b$ for $\psi=u^{-3/2}$, $u^{-3/2}/\log u$ and $u^{-3/2}/\log^{3/2}u$: it grows without bound in all cases. (3): for $p_*>\frac32$ the sum converges since $\frac{2r}3>1$, and $n^{2-r}\le n^{1/2}$. Beyond $b$ the bound $4\Lambda b$ is right with the exponent $\frac54<\frac32$, and $\Lambda b=\Lambda^{1/3}\cdot\Lambda^{2/3}b=o(A)$ for fixed $\Lambda$.

**Section 6.** The three cases for a bin are complete, and each boundary point is inside at most one bin (`straddle`). $w_j\ge c\Lambda^{2/3}$ with a universal $c$ gives $C\Lambda^{-2/3}A+C$. The order $K,\eta\to\varrho\to(K_\varrho,\nu_0)\to(\varepsilon,\delta)\to(\Lambda,u_1)\to n$ is not circular, since $\Lambda,u_0$ of Lemma 3 are uniform in $n$ and in the cell. For fixed $n$ there are finitely many cells, so the common $\tau$ exists (`common_tol`), and the exceptional null sets add up to a null set. Measurable hulls are the right tool: outside the hull the property holds, and the mean of its indicator is the outer probability. No independence between cells is used. One application of Markov's inequality covers all $k\le K$, since the right side does not depend on $k$. `shares_law` with $W_k=\kappa p_k$, $W_0=\kappa$ asks for these bounds at $k\le K$ and for the Borel law to have sum $1$.

**Lemma 6.** `ex s` has $\psi=(s-1)u^{-s}$ and $\theta=1+s/u\to1$. `window_ex` asks for $1<s<\frac32$, so $s=\frac54$ is allowed (and $s=\frac32$ would not be). The window has a length of order $n^{4/5}$ in $u$. `IsProfile.law` is for every $k\ge0$, and `tallyAt` at $0$ counts all occupied bins. Both events have probability above $\frac12$, so a common sample with a near fit exists. $\Lambda$ does not depend on $\lambda_1$. So first $n\to\infty$, then $\lambda_1\downarrow\lambda_0$, then $\eta\to0$ is allowed. The two bounds with $\lambda_1^{-1/3}$ and $\lambda_0^{-1/3}$ are right. The result holds for every $\rho$ with `IsProfile`.

**Lemma 7.** $\int_0^1s^{-1/p}ds=\frac p{p-1}\le5$ for $p\ge\frac54$. $\int_M^\infty s^{-1/3-1/p}ds=M^{-a}/a$ with $a=\frac1p-\frac23$. The limit $\kappa p_k$ of $a\cdot\mathrm{weight}$ also holds for $k=0$, where it is $\kappa>0$, so the quotient converges.

**Section 8.** I compared with `ContentsLaw` clause by clause.

- *Nonnegative for all $k$, also $k=0$:* this is why $\pi_0^{(p)}=0$ is set. *Sum:* `LawsGoal` for $p<\frac32$, the Borel law for $p\ge\frac32$.
- *Index 1:* `lawOf` at $p=1$ is `sparse` by definition.
- *Continuity on* `Ici 1` *in* $[0,\infty]$: `toReal` is continuous at finite points, `LawsGoal` covers $[1,\frac32)$, Lemma 7 and the constant part give $\frac32$ from both sides, and $\infty$ is inside the constant part.
- *Convergence:* index below $\frac32$ (with index 1), index above $\frac32$, index $\frac32$ with an integrable rate, and index $\frac32$ without. These are all cases. The clause $\exists x,\ f'(x)\ne0$ is needed for `count_law` and follows from $I(f)=\infty$ in the last case.
- It is right that `LowContentsLaw` does not give the continuity at $\frac32$ by its statement. The proof of `low_of` does take `lawOf ρ`, so the stronger statement costs nothing. The same $\rho$ must be used for Lemma 7.

**Section 9.** The example with rare extra bins is right, and so is the inequality $a\le C^2r^{2/3}+r^{-1/3}a$.

**Section 10.** I recomputed the table of the range from the table in contents-tame.md. I get $m/n^{2/3}=5.9,\ 7.6,\ 12.4,\ 22.0,\ 41.1$ and shares $0.53,\ 0.50,\ 0.45,\ 0.41,\ 0.39$. This agrees up to the interpolation. One third of the weight at $\lambda<100$ for $n=10^6$ is right. I did not repeat the simulation of one cell.
