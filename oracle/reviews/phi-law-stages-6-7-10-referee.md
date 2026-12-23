# Referee report on the Lean statements of stages 7, 10 and 6

Read against [phi-law-finite.md](../notes/phi-law-finite.md) at commit 3d56975. The files for stages 7 and 10 were not committed when I read them, and the one for stage 6 has changed since commit 728b2f6. I read both versions of it. I built nothing in Lean.

| Stage | Ready? | In one line |
|---|---|---|
| **7** | **Yes** | All statements are true. Stage 9 needs two more, `passErr_sq` and a joint measurability |
| **10** | **Yes** | `LocalLaw` and `KinksAgree` are exactly what section 3 needs, and stages 9 and 6 can deliver them in this form |
| **6** | **Yes** | All statements are true, and they give `KinksAgree` as stated. No correction is needed |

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
