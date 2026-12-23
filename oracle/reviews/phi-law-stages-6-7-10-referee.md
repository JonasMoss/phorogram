# Referee report on the Lean statements of stages 6 to 10

Read against [phi-law-finite.md](../notes/phi-law-finite.md) at commit 3d56975. The files for stages 7 and 10 were not committed when I read them, and the one for stage 6 has changed since commit 728b2f6. I read both versions of it. I built nothing in Lean.

| Stage | Ready? | In one line |
|---|---|---|
| **7** | **Yes** | All statements are true. Stage 9 needs two more, `passErr_sq` and a joint measurability |
| **10** | **Yes** | `LocalLaw` and `KinksAgree` are exactly what section 3 needs, and stages 9 and 6 can deliver them in this form |
| **6** | **Yes** | All statements are true, and they give `KinksAgree` as stated. No correction is needed |
| **8** | **Yes** | All statements are true. Add $\theta_0\le\varepsilon$ to `ends_small_all` |
| **9** | **Yes** | All statements are true, and the new proof of Proposition 4 is right on paper. Two steps in the text need one more sentence |

## Stage 7

File: [phi-law-stage7.lean](../notes/wip/phi-law-stage7.lean), against (4.1), (4.2), (4.4) and Lemma 7.

**All statements are true as written.** The five points that were asked:

1. **`window_fresh` and `bridge_bend` are enough for the conditional laws.** *Outside:* take the window $[a,a+N-1)$. Then $g_{b-1}$, $X_{n_1}$, $\mathcal H_c$, $m$ and $\kappa_c$ are not changed by `bend`, and the inside is `bridge` by `bend_in`. *Path up to $\tau$:* split into the events $\tau=k$. Such an event depends on the sums up to $k$ and on the total increment $S_n$, and `bend k (n-k)` changes neither. The rest is a bridge from $S_k$ to $x$ by `bridge_bend`. I checked its algebra, and also $k=n$ and $n=0$.
2. **The floor and the parity are right.** The loss at the height $o$ over the level is $M-\max(-o,M^o)$, so $r=1$, $m=-o$. For $r=1$ the loss only falls when $m$ rises, and for $m\to-\infty$ it is $M-M^o$. For $r=0$ every $m\le0$ gives the same loss, since $S_0=0$ is an even time. So `loss_tail` and `loss_sq` hold for all real $m$ by `loss_anti`. $n\ge1$ is needed: for $r=1$, $n=0$ the loss is $-m$.
3. **`gapErr` is right.** For $n\ge1$ the second term of the minimum in the note is the smaller one up to a factor. For $n=0$ there is $\tau=n$, so $y=0$ and `gapErr` is $1$. This covers $|0-\gamma_2|\le1$ for even times.
4. **`lastErr` is right.** On its event $S_\tau=x$, so the overshoot is $x-m$.
5. **`pass_tail`, `pass_steep` and `loss_last` cover 9.10 for calm windows.** The three cases $|y|\le n-\tau$, $|y|>n-\tau\ge1$ and $\tau=n$ are complete. In `pass_steep` $1+\frac{|y|}{n-\tau}\le\frac{2|y|}{n-\tau}$, so (4.4) gives it. All integrands are integrable, so no integral is $0$ by convention.

*Other edge cases.* (4.1) holds for odd $n$ and for $n=0$. In `firstUp` the set contains times after $n$ too, but on `Live` the least one is at most $n$. $m\ge0$ in `firstUp_spec` is needed for $1\le\tau$. `pass_mean` and `pass_firm` hold for $n=0$, since then nothing is live.

**What stage 9 needs in addition.**

1. **The second moment of the error.** `pass_mean` and `pass_firm` hold for all insides. In 9.5(d) the error $q$ is summed for calm insides only. So 9.8 and 9.5(e) also need the error on the insides that are not calm, and the note does not say this. Add
   $$\int\texttt{passErr}^2\le K\Bigl(1+\frac{|x|}n\Bigr)^2\qquad(m\ge0).$$
   It is true: `passErr` is at most $1+\sup_k\frac{|X_n-X_{n-k}|}k$. This is at most $1+\frac{|x|}n+2\sup_k|\bar g_k|$, where $\bar g_k$ is the mean of the last $k$ steps, and $\mathbb P(|\bar g_k|>\lambda)\le2e^{-k\lambda^2/2}$ can be summed over $k$. A bound by $\max|X_j|$ would give a factor $\sqrt N$ and is not good enough. With Cauchy and Schwarz the part that is not calm is then $K_1A^2e^{-cA^2}$ without $N$. For `lastErr` the same follows from $0\le x-m\le|\text{last step}|$ on its event.
2. **Joint measurability** of `passErr` and `lastErr` in $(m,x,g)$, as you have it for `loss`, `Live` and `firstUp`. In stage 9 $m$ and $x$ are functions of the outside.
3. *Optional:* the tail of the bridge, $\mathbb P(\max_j|X_j|>A\sqrt n)\le Ke^{-cA^2}$ for $|x|\le\frac A4\sqrt n$. It follows from `walk_max`.

*A remark on 9.5(f)* (paper, stage 9). The bound $\frac{K_1}{\sqrt N}$ for the part with $D$ is not derived. With Cauchy and Schwarz over the windows and (4.4) given the outside I get $\bigl(\frac{K_1}N\bigr)^{1/2}(K_1A^2)^{1/2}=\frac{K_1A}{\sqrt N}$. This is enough, since $N$ is chosen after $A$. But row 13 of 9.12 should then have $\frac{K_1TA}{\sqrt N}$.

*Test.* Bridges with $n=1,2,3,4,7,16,65,256$, nine values of $x$ from $-4n$ to $4n$, four floors and four thresholds, $4\cdot10^4$ to $2\cdot10^5$ paths each:

| Statement | Largest ratio |
|---|--:|
| (4.1), 72 cases | 3.1 standard errors |
| `loss_mean`, both $r$ | 0.93 |
| `loss_sq` | 0.68 |
| `loss_tail`, $T=3$ | mean 0.073 |
| `pass_mean` | 0.91 |
| `pass_firm`, $a=0,1,4$ | 1.00 |
| `pass_steep` | 1.07 |
| `passErr_sq` (proposed) | 1.31 |

`loss_last` held on every path. The value $3.1$ is the largest of $72$ and no sign of an error.

## Stage 10

File: [phi-law-stage10.lean](../notes/wip/phi-law-stage10.lean), against section 3.

**All statements are true** (those with `h4`, `h5` as implications), **and the two propositions have the right form.** The five points:

1. **The order in `LocalLaw` is the one of 9.12.** $e$ is row 1, $N$ row 13, $\delta$ row 16, $\ell=\delta Nm$ row 17. $m$ may depend on $\delta$, because the convergence to $\varphi$ in 9.1 is multiplied by $\sqrt r$. One $e$ and one $N$ are enough: they are chosen once from $\varepsilon$ and used for both meshes, and `KinksAgree` is then applied with this $e$.
2. **The constant is right.** $\varphi(r)-\varphi(2r)\approx2\gamma_2\sqrt\delta\int\beta$ and $\sqrt{r\delta}=\sqrt{1/2}$. $\varphi(2r)$ has the mesh $\delta$ and $\varphi(r)$ the mesh $2\delta$. $T=\emptyset$ and $T=\{0,\dots,m-1\}$ give exactly these two.
3. **`KinksAgree` is what section 8 gives.** $\delta_0$ does not depend on $a,a'$: the common mesh is $\eta=\frac\delta{a'}$ up to a common factor, the constants of Step 2 need only that $\eta,\delta,\delta'$ are small, and the excess is at most $K(\sqrt\delta+\sqrt{\delta'})$. $L$ depends on the two meshes only, not on $S,S'$: $V(S)$ is at most the least $F_*$ on the even points, for every $S$. This uniformity is needed, since `winMean` runs over all $T$. The length $r_1$ in section 8 must be a multiple of $\eta$, not of $\delta$ and $\delta'$. This is no problem, but the note should say it.
4. **`beta` hides nothing.** The final theorem does not mention `beta`. So a wrong convention could only make `LocalLaw` unprovable. And it is always integrable, for a simple reason: $|\kappa_p|\le\frac32\lambda_p$ on every path, so $\sum|\kappa_p|\le3\ell$. This is `kink_short` with $\rho>\ell$. So $0\le\beta\le3$ for all $\delta>0$, $e\in(0,1]$ and every set $S$ of odd points. Put this bound beside the definition.
5. **`odds` and `winMean` are right.** $N$ is even, so an odd $k$ is never an end of a window. The weights are those of independent windows, also for $\theta=0,1$ with $0^0=1$.

**The proof of `dgap_ratio` works in this form.** Let $ra=r'a'$ and $\delta=\frac1{2r}$, $\delta'=\frac1{2r'}$. Then $\delta a'=\delta'a$, so $a$ and $a'$ change places. Take $m=a't$, $m'=at$ and $t$ large. Then $\delta Nm=\delta'Nm'$, both numbers of cells are even, and all three conditions "large" hold. `winMean_near` and $\gamma_2\le1$ give $|D(r)-D(r')|\le2\varepsilon_1+\sqrt2\,\varepsilon_2$.

*Other statements.* `winMean_near` allows $m\ne m'$, and this is needed. In `phi_sum` all terms are nonnegative by `phi_refine`, so `HasSum` is no stronger than convergence. $r\ge1$ is needed only for `mesh_excess_upper`. `law_pos` follows from `mesh_excess_lower`.

*One definition too many:* `gammaTwo` is the same as in stage 7 and must be removed here later, as the comment says.

## Stage 6

File: [phi-law-stage6.lean](../notes/wip/phi-law-stage6.lean), against section 8 without Lemma 11.

**All statements are true as written, and together they prove `kinks_agree`.** No correction is needed. The six points:

1. **Lemma P is right.** With $p=$ `lo π (c-G)` and $q=$ `hi π (c+G-1)`:
   - *Cost.* `left_cost` and `right_cost` use the path only on $[p,q]$, so flatness there is enough. For $h=c-p\le2$ the new bin costs at most $\frac{\gamma^2}{\gamma/2}+\frac{h^3}{12}$, for $h\ge2$ the two bins cost at most $\frac3{100}h^3$. `old_cost` and `side_compare` with $\kappa=0$ give $3\gamma$ per side.
   - *Even middle point.* The multiples of $4$ are at distance at most $2$ from $p+c$. So there is an even $k$ with $|2k-(p+c)|\le2$. The two halves differ by at most $2\delta\le\frac1{64}$, which is what `two_bins` allows. This is where $\delta\le\frac1{128}$ is needed. In `pin_cut` it was $\frac1{64}$, with `mid_diff`, so `left_cost` cannot be cited as it is. Its proof has to be repeated with this $k$.
   - *Bins.* $G\ge1$ follows from $\frac\gamma2\le G\delta$, so $p<c<q$. All new bins have length at least $\frac\gamma2$. Bins outside $[p,q]$ are old, since $p,q\in\pi$.
   - *A pin stays usable.* By `Pinned` the interval $[p,q]$ of $c$ is inside $[c-\Lambda,c+\Lambda]$, and these intervals have at most an end in common. So after $c$ is put in, `lo` and `hi` at another pin $c'$ are the same, $c'$ is still `Pinned`, and earlier pins are not removed. The induction in `pin_all` works in any order.
2. **`long_blocks` is right, and Lemma 2a is not needed in stage 6.** A bin of $L$ cells meets at most $\frac LB+2$ blocks, and $w\ge r$ gives $\frac w{B\delta}+2\le w^3\bigl(\frac1{r^2B\delta}+\frac2{r^3}\bigr)$. With $r=\lambda$ and $l=\lambda^2$ the share of these blocks is at most $K\bigl(\frac1{\lambda^2}+\frac2\lambda\bigr)$, and the zones of the pins have the share $\frac{4N\Lambda\delta}l\approx\frac{4N}\lambda$. Take $\Lambda\delta\ge\lambda+\gamma$, since the bin of the cell $c-G$ is shorter than $\lambda$ but the condition is on $c-p$. $N$ depends on $\gamma$ only, so $\lambda$ can be chosen after it. Lemma 11 still needs Lemma 2a, for (T3).
3. **`good_cells` is right.** There are $2|I|$ pins at $6\gamma$ and two partitions, so $24\gamma|I|$. The excess of a block is not negative and is used once for each of its at most $n$ cells. The pins do not change `lo` and `hi` between $q_{P_i}\le P_i+\Lambda$ and $p_{Q_i}\ge Q_i-\Lambda$, so the slopes on $[y,y+H)$ are those of $\pi$. $H=0$ and $I=\emptyset$ are harmless.
4. **`slopes_agree` is right, and so is its order.** I read the version with $A$, `r₁ ≤ 1` and $\frac{r_1}2\le H\delta\le r_1$. Choose $t$, $\gamma$, $N$, $\lambda$ (with $\Lambda$ and $l$), $x$, $\delta_0$, $L$. The good cells give at most
   $$\ell\Bigl(\frac{2Ct}{r_1^2}+\frac{4lx+48\gamma}{tr_1^2}\Bigr).$$
   $x$, $\delta_0$ and $L$ do not depend on $\pi,\pi'$. $H\delta\le1$ holds for `second_mean`. The hypotheses on $\pi,\pi'$ are enough: finitely many values, measurable, and an integrable cost of mean at most $A\ell$. This $A$ is needed in `long_blocks` and `rest_cells`, and the first version did not have it. In `kinks_agree` it is $C+1$, by `chain_mean`. `Even m` is rightly gone: the pins are even if $\Lambda$ and $B$ are even, and what is left after the last block is shorter than a block.
   *One block at a time*, as the new header proposes, also works. Let $p$ belong to the pin $P_i$ and $q$ to $Q_i$. Both are knots of $\pi$, so the excess of the pinned chain on $[P_i,Q_i]$ is at most the excess of $\pi$ on $[p,q]$ plus $12\gamma$. The intervals $[p,q]$ of different blocks do not overlap, so these excesses add up to at most the whole excess. I have not seen a statement `pin_local`, so I checked only this argument.
5. **`chain_mean` is right.** With $2q\delta\in[w-2\delta,w]$ there are at most $\frac M{2q}$ bins, so the penalties are at most $\frac{eM}{4q^2}=\frac{e\delta\ell}{(2q\delta)^2}$. The taxes are at most $2\sqrt{e\delta}\,\ell$. The points are even, so the site costs are $0$ for every $S$, and this is why $L$ does not depend on $S$. *A shorter way:* `modelRisk_near` in `SharpRisk` already gives $(C+\varepsilon)\ell$ for all meshes below some $\delta_0$, with one $L$ for all of them. With it for the mesh $2q\delta$ neither `mesh_excess_upper` nor `gridC_tendsto` is needed, and $L$ does not even depend on $\delta$.
6. **`cells_le_kink` and `kink_le_cells` are right, with the factor 1.** Let both bins at $p$ have at least $3H$ cells and let $k=\lfloor p/H\rfloor$. The intervals $k-1$, $k$, $k+1$ lie in these two bins, and $(k+2)H\le p+2H\le m-H<JH$. So they are among the $J$ intervals, and $p$ gives at least $|\kappa_p|$. Two such knots have different $k$, at distance at least $3$. If $J$ is so large that intervals reach beyond $m$, the values there have no meaning, but they only add nonnegative terms. The factor $2$ in Step 1 of the note is not needed.

**The end result fits stage 10.** For $\delta a=\delta'a'$ take $d=\frac\delta{a'}$, $p=a'$, $p'=a$. Then $\delta=pd$, $\delta'=p'd$ and $m=pM=p'M'$. $d\le\delta$, so all bounds on $\delta$ hold for $d$. $H$ is a number of cells of the mesh $d$, so $r_1$ need not be a multiple of $\delta$. By `spread_cost`, `chain_mean` and `best_mean_ge` the excess of each chain is at most $\varepsilon\ell$. With $3r_1\le\rho_0$ `short_kinks_rare` bounds the last term of `kink_le_cells`. $\delta_0$ depends on $e,\varepsilon$ only, and $L$ on the two meshes only. `chain`, `beta` and `KinksAgree` are the same as in stage 10.

*Edge cases.* For $M=0$ `beta` is $0$ and `chain_kink_le` is $0\le0$. The integrals in `beta` exist by `chain_kink_le` and `chain_kink_measurable`, so no value is $0$ by convention. `sharpC` is an infimum over $p>0$ and $\delta>0$, so `best_mean_ge` holds on every mesh, also for $m=0$. `chain_integrable` contains the site costs, and they are integrable. The natural subtractions `c-G` and `c+G-1` are safe by the hypotheses.

*For the note.* Step 1 has the factor 1. Step 2 does not need "nearly optimal", and its blocks can be counted by their cost. $r_1$ is a multiple of the common mesh.

*Test* (synthetic paths, not a proof).

| Statement | Cases | Largest value |
|---|--:|--:|
| `pin_replace`, paths on the boundary of the flatness condition, arbitrary outside $[p,q]$ | 144262 | rise $4.00\gamma$, bound $6\gamma$ |
| its bins and even knots | 144262 | no violation |
| `good_cells`, two blocks | 60 | ratio 0.03 |
| `cells_le_kink`, `kink_le_cells` | 30000 | no violation beyond rounding |
| `long_blocks` | 30000 | ratio 0.87 |

The rise $4\gamma$ is attained for $c-p=q-c=\frac\gamma2$. So the $2.6\gamma$ in the note is not the largest rise, but $6\gamma$ is right. The test of `good_cells` is weak, since random partitions have a large excess.

## Stages 8 and 9

Files: [phi-law-stage8.lean](../notes/wip/phi-law-stage8.lean), [phi-law-stage9.lean](../notes/wip/phi-law-stage9.lean), and the new section 9 of the note, all in the working tree after commit 984c3ba. I checked by hand and built nothing in Lean.

**I found no false statement, and the new proof of Proposition 4 is right.** One statement is a little too weak for its use, and two steps in the text have a gap that is easy to close.

### What to change

1. **`ends_small_all` should also give $\theta_0\le\varepsilon$.** `local_law` integrates $\beta$ over $[0,1]$, and `slope_law` covers $[\theta_0,1-\theta_0]$ only. The ends contribute up to $2\theta_0\cdot3$ times the constant. The table in 9.12 has the condition $\theta_0\le\epsilon$, the Lean statement has only $\theta_0\le\frac12$. A smaller $\theta_0$ is allowed, because $f$ increases (`winMean_deriv`, `cost_mono`, `winMean_mono`). So the statement with $\theta_0\le\varepsilon$ is true, and otherwise `local_law` has to repeat this argument.
2. **9.6(b), second claim: the line $l_p$ may be missing in the menu.** `Menu` asks for a positive kink at the place $a$. The kink of a mild knot is positive at $p$, but it can be tiny, and then the one at $a$ can be $\le0$. So $l(m_u)\le l_p(m_u)$ does not follow from the definition of `lev`. The claim is still true. Move $p$ to $a$: this chain has no knot in the open window, so $a_c\le l_p(0)+5Y\sqrt{e\delta}+o(\sqrt\delta)$. And $l_p$ falls by at most $o(\sqrt\delta)$ up to $M'$. With $l(M')\le a_c-2\sqrt\delta\,\sigma_0h$ this contradicts $l_p(M')\le l(M')+\eta$ if $h>\frac{6Y\sqrt e}{\sigma_0}$. So only $h_0$ changes. In the first claim this does not occur, since there $\kappa_p>\sigma_0$.
3. **9.11, from above: windows that are not quiet.** "Quiet may always be assumed" is not enough for $G_c$ itself. The trivial bound for $G_c$ grows with $\ell$, and $\ell$ is chosen after $\delta$. Use (9.1) here too: if the window has a good knot, then $G_c\le K\bigl(\sqrt\delta\,U|g_{p-1}|+\frac{2\delta}\rho g_{p-1}^2\bigr)+K_eE_p$. The first part has on the paths that are not quiet a mean of at most $K\sqrt\delta\,\delta^2$ per window, and $\sum E_p$ is $O(\delta)\ell$. Windows with a knot that is not good are covered by `bad_round` on all paths. From below nothing is needed, since $G_c\ge0$ and $D$ has moments that do not depend on $\ell$.

### The seven questions

1. **`LevelKnot` is right**, with the repair in point 2. Concavity is enough. The error $\eta$ consists of one tax and of $K_{\rho,Y,N}\delta^{7/8}$, and $h$ is chosen after $Y,\sigma_0,x$. In Lean $S$ is any set of odd points and may contain only a part of the window. The proof works for it with $M'$ the highest allowed point, since $M^e\le M'\le M$.
2. **`LevelUnder` and `under_count` are right.** $l_{ij}(M)\le a_c+8Y(h+2)\sqrt\delta+o(\sqrt\delta)$ contains no $N$, and all terms with $N$ have a higher power of $\delta$. So $K$ and $w$ depend on $h$ and not on $N$. `Under` speaks of $t$ to the right of the window without the condition $t\le M$. This is harmless: the menu has $j\le M$ and $\delta(j-a)\ge\frac\rho2$, so take $w\le\frac\rho8$. In `under_count` the two walks and the window are independent. If $M<X_N$, the start on the right is at most $K$. The drift needs $K\sqrt w\le c$, and a smaller $w$ is a weaker condition on the path.
3. **`level_err` is right.**
   - The split at $\eta N$ with $\eta=N^{-1/3}$ gives $N^{5/6}\delta$ on both sides.
   - For $m>h+1$ the level $m-h-1$ is passed, and $m-h-1<M$ gives $m<M+h+2$. This is where the $2$ in the hypothesis is used.
   - For $m\le h+1$, $M\le m$ the bound is $K_hN^{1/4}\delta$, and `Under` applies since $M\ge0$.
   - $T$ comes from `pass_tail` with $\varepsilon=x$ only. The part with $|y'|>n$ goes into $y$.
   - `firstUp` is less than $n_1$ there, because $n_1$ is odd and an even time is above $m$.
   - For $\mathbb E[D;\mathcal N]$ the exponent is $\frac12(\frac{17}{16}+\frac56)<1$. This is enough, but there is not much room.
4. **There is no circle between $e$ and $\theta_0$.** $f_e\le f_{e_0}\le f_e+6\sqrt{e_0\delta}\,\ell+\frac{e_0}M$ holds for each $\theta$, and $\theta_0$ is chosen for $e_0$. `ends_small` is uniform in $N$, which is needed, because $N$ depends on the later $e$.
5. **`Tied`, `ties_rare` and `FirmChain` are right.** $a_c\le V(S)+\gamma$ holds: with $\lambda\le Y$ there is one knot in the window, its bins are at least $\frac{\sqrt{e\delta}}{2Y}$, and on a quiet path each term of the move to $a$ is at most $K\delta^{3/8}$. In `ties_rare` the rare events of Lemma 2a do not mention $S$, so they also serve for the best coarse chain in step 3. $\gamma$ is compared with $\gamma'$ and with $yr_1$, and $\varepsilon l$ comes after $l$. I agree that `slopes_agree` is not enough, for the reason given.
6. **The order is right.** `firm_missing` needs no $s$ after $Y$: a window with a long or steep bin counts $U$, so $Y_0$ depends on $\rho,U,y$ only. $s$ is used first in $\sigma'<\frac s3$ and in $h_0$. Both orders of $s$ and $Y$ are possible with the statement as it is. $T$ depends on $x$ only, so $Ty$ can be made small before $\rho$ is chosen. In `window_sums` take first $U$ from `bad_round` and `bad_kinks`, then $\rho$, then $\sigma$ and $Y$. `good_mono` allows this.
7. **`round_set` and `bad_kinks` are right.** If two neighbours both move, the length of the bin between them does not change. The terms $\delta s^2$ of the two knots cancel, and the squares of the steps cost a factor $2$. So one term for each knot is enough. If $p-1$ is itself a knot, $p$ is dropped. Then $2as'\le\frac{a^2}\delta+\delta s'^2$ with $a=\sqrt\delta\,g_{p-1}$, and the last term is in $K_eE_p$, since here $L'\ge\frac12\sqrt{e/\delta}$. A bin with $L\ll\sqrt\delta$ is covered by $\frac{\delta^2s^2}L\le K_e\delta(L's'^2+\lambda^3)$.

### Other points that I checked

* **`lev_bend`.** $j\ge a+N$ is needed because of the second condition of the flag for odd points, and it is the reason why the last step of the window belongs to the outside. The value of `wall` depends on $W(M)$ and $\chi_M$ only, so it does not change.
* **Walls inside of lines.** `Menu` does not exclude $i,j\in S$. Such a line costs at least $1+F_*([0,\ell])-o(1)>a_c$ on quiet paths. So it has no effect.
* **`lev` is attained.** The set is closed. On quiet paths $\frac1\delta$ is not reached.
* **Signs.** A window has at most one mild knot, so the bounds for the two signs may be added, and the tax occurs once. This gives $4\gamma_2$.
* **`good_count`** is right with $K$ not depending on $U$.
* **`dgap_cost`.** The factor $\sqrt{1/2}$ and the error $6\sqrt e$ are right.

*Test* (a few seconds on one core, weak).

| Statement | Cases | Result |
|---|--:|---|
| `round_set`, random $S$, $A$, also large steps | 341 chains | after $2\,$`moveMain` for each knot at most $0.06\,$`moveRest` is left |
| `cost_price` | 800 | at most $0.9$ in place of $6$ |
| `move_mass` | 800 | ratio $0.38$ |
| `LevelKnot`, $\delta=2^{-11}$ to $2^{-13}$, $N=4$, $e=0.002$ | 28 knots | $m_u-M\le4.2$ for $u=0.8\kappa_p$, and $m_u-M\ge-2.2$ for $u=1.25\kappa_p$ |

The last row agrees with `LevelKnot` for a slack $h$ of about $4$. The proof would ask for about $20$ there. The meshes are too coarse to confirm the asymptotic statements.
