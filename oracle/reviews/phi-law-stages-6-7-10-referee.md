# Referee report on the Lean statements of stages 7, 10 and 6

Read against [phi-law-finite.md](../notes/phi-law-finite.md) at commit 3d56975. The statement files were not committed when I read them. I built nothing in Lean. Stage 6 follows when its file is there.

| Stage | Ready? | In one line |
|---|---|---|
| **7** | **Yes** | All statements are true. Stage 9 needs two more, `passErr_sq` and a joint measurability |
| **10** | **Yes** | `LocalLaw` and `KinksAgree` are exactly what section 3 needs, and stages 9 and 6 can deliver them in this form |
| **6** | open | |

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
