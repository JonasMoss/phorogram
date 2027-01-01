# Second reading of the Lean statements on tame densities

*By an AI agent. This compares statements. No Lean was built, and the snippets below are not compiled. The refereed notes are taken as given.*

Read: [Defs.lean](../lean/TameBins/Defs.lean) and [Goals.lean](../lean/TameBins/Goals.lean), against [contents-tame.md](../notes/contents-tame.md) = [CT], [normal-limit.md](../notes/normal-limit.md) = [NL], [unbounded-densities.md](../notes/unbounded-densities.md) = [U], [count-gap.md](../notes/count-gap.md) = [CG], [count-gap-heavy-tails.md](count-gap-heavy-tails.md) = [HT], [unbounded-densities-referee.md](unbounded-densities-referee.md) = [UR]. Also [L] = [limit-theorem.md](../notes/limit-theorem.md), [T] = [variance-tails.md](../notes/variance-tails.md), [A] = [variance-all.md](../notes/variance-all.md), [V] = [variance-general.md](../notes/variance-general.md). The plan is [tame-lean-plan.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/tame-lean-plan.md).

$\theta=t|f'|/f$ is `order`, $u=|\log t|$, $L=1/(tf)$, $\psi=tf$, $I(f)=\int(f|f'|)^{1/3}$ is the integral of `rate`.

## 1. Verdicts

| Statement | True, given the notes? | Same strength as the note? |
|---|---|---|
| `CountLaw` | **Yes**, for all of `Shape`. It does not need `LogShape` | Yes, in probability. But the Borel law for $I(f)<\infty$ should be here too (repair 2) |
| `ContentsLaw` | **Yes**, for `Shape` with `LogShape`. Without `LogShape` it is false (section 3.3) | Yes, in probability, for tame densities. Too narrow in the finite case (repair 2) |
| `NormalLimit` | **Yes**, for all of `Shape` | **No.** The limits of the variances are missing (repair 1) |
| `GapLaw` | **Yes**, for `Shape` with `GapEnds` | **No.** The limits of the first two moments are missing (repair 1) |

No statement is false, and none is vacuous. `LogShape` and `GapEnds` say what the proofs need. I propose two changes to the Lean text and one sentence for a note.

## 2. Problems and repairs

### Repair 1. The moments are missing. Should be fixed

*Place.* `ConvergesTo`, used in `NormalLimit` and `GapLaw`.

*Problem.* Theorem 1 of [NL] and [U] also says
$$\frac{\operatorname{Var}m^-}n\to vP\{f'(X)\ne0\},\qquad\frac{\operatorname{Var}m^+}n\to vP\{f'(X)\ne0\}+\Bigl(2-\frac\pi2\Bigr)P\{f'(X)=0\}.$$
Theorem 1 of [CG] says that the first and second moments of $(m^+-m^-)/\sqrt n$ converge, so
$$\mathbb Em^+-\mathbb Em^-=\sqrt{\tfrac{\pi n}2}\sum_k\sqrt{p_k}+o(\sqrt n).$$
Convergence for bounded continuous test functions does not give this.

*Repair.* Allow test functions of quadratic growth. This changes one definition and nothing else.

```lean
/-- Convergence in law, together with the first two moments: the means of all continuous functions
of at most quadratic growth converge. -/
def ConvergesTo {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (f : ℝ → ℝ)
    (Y : ∀ n : ℕ, (Fin n → ℝ) → E) (ν : Measure E) : Prop :=
  (∀ n, AEMeasurable (Y n) (samples f n)) ∧ ∀ φ : E → ℝ, Continuous φ →
    (∃ C, ∀ z, |φ z| ≤ C * (1 + ‖z‖ ^ 2)) →
      Tendsto (fun n => ∫ X, φ (Y n X) ∂samples f n) atTop (𝓝 (∫ z, φ z ∂ν))
```

*It is true.* The notes give convergence in law and of second moments. Together these make the squares uniformly integrable. For the pair in `GapLaw` the norm is the maximum, and $\max(|a|,|b|)^2\le a^2+b^2$. So the two coordinates suffice. With $\varphi(z)=z^2$ one reads off the variances, since `centred` has mean exactly zero. With $\varphi(a,b)=b$ one reads off $\mathbb Em^+-\mathbb Em^-$.

### Repair 2. The finite case should not need `LogShape`. Should be fixed

*Place.* `ContentsLaw` asks for `LogShape` for every density. `CountLaw` says nothing about contents.

*Problem.* The plan says that the finite case needs no logarithm, and this is right. If $I(f)<\infty$, [CT, section 2, steps 1 to 3] uses only the pieces and the limit of $\theta$. Then [L, Theorem B] gives the Borel law. This theorem is not stated in Lean. It does not follow from `ContentsLaw`: the density of section 3.3 has $I(f)<\infty$ and fails `LogShape`.

*Repair.* Put it into `CountLaw`, as in item 1 of the plan. The last lines become

```lean
    ∀ ε : ℝ, 0 < ε → Likely f D fun n c =>
      |(c.length : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) - κ * ∫ x, rate f x| ≤ ε ∧
      ∑' k, |share c (k + 1) - OracleCount.borelMass (k + 1)| ≤ ε
```

`ContentsLaw` stays as it is. Its comment could say that `LogShape` is needed for the heavy tails only.

### Repair 3. $D\ne\mathbb R$ is not written in the sources of the first two theorems. A gap in the notes, not in Lean

*Place.* `IsDomain`, for `CountLaw` and `ContentsLaw`.

*Problem.* [NL, Theorem 1] and [A, section 14] allow the support or any larger interval, and the referee of [NL] checked this. [L] is written for bins that partition $\mathbb R$ only, and [CT] does not say what the bins partition. So $D=\mathbb R$ with $f$ on $[0,1]$ is covered there word by word. $D=[0,1]$ is not.

*The proofs hold for every $D$.* Each comparison in [L] and [CT] is one of these:

* it cuts an existing bin at points inside it,
* it changes knots between two knots of the same histogram,
* it moves the end $l<z$ of a bin to the pole $z$, as in [T, Lemma 2].

All new knots lie between two old ones, so they lie in $D$. In condition (T) replace $S_k$ by $S_k\cap D$. This does not increase $w_k$, and $f=0$ outside $D$. The energy bound and the envelopes of [L] start from the first and the last knot in a given interval, so the ends of $D$ do not enter. In the rows of [CT] no bin crosses a critical pole into the row, by [U, Lemma 4]. That lemma allows $z$ to be an end of $D$.

*Repair.* Add to [CT, section 1]: "The bins partition a closed interval $D$ that contains the support, bounded or not. All comparisons here and in [L] use only new knots between two old ones. So $D$ does not matter." No change in Lean.

### Small points. Optional

1. **Comment of `LogShape`.** It says that a definable density has the property if $\exp$ is definable. More is true: every tame density has it, because its structure has a larger one with $\exp$ [CT, step 4].
2. **The laws $\pi^{(p)}$ for $1<p<\frac32$** have no formula in `ContentsLaw`. Nothing is lost. For each such $p$ the density $c/(x\log^px)$ has index $p$ and satisfies `Shape` and `LogShape`. So the last clause determines $\pi^{(p)}$. One line in the comment would help.
3. **The number $v$** occurs in two separate existence statements. Both values agree, because `GapLaw` contains the limit of $m^-$ and the density $\frac12+x$ on $[0,1]$ satisfies `GapEnds`. No repair is needed.
4. **`GapEnds` at a pole.** The condition $t^2\psi''/\psi\to0$ is needed at infinite ends only. Theorem G in [UR] does not ask for it at poles. Keep it, since one condition for all ends is shorter, and definable densities satisfy it at poles too.
5. **`Shape` is narrower than Theorem 2 of [NL]** in one respect. $f=t^{-3}(C+\sin\log t)$ far out, $C$ large, is convex and regular, but $\theta$ has no limit. [NL] covers it and `Shape` does not. No tame density is lost.

### What the notes prove and the four statements leave out

Almost sure convergence and convergence in $L^r$ (planned for stage 9 or dropped on purpose), Theorem 3 of [CT] (the count for $I(f)=\infty$), and the corollary on visible bins in [CG]. If these are to be theorems in Lean, they need their own statements.

## 3. Do the proofs cover the whole class?

### 3.1 What `Shape` gives

Let $l$ be one side of a point $z$, or an end of the line. Since `pieces` has a finite set $Z$, $f$ is near $l$ zero, a positive constant or `Curved`. An infinite end cannot be constant, since $f$ is integrable. These facts replace definability.

| Place | What follows from the Lean conditions |
|---|---|
| Ordinary point, jump, or finite limit $f\to c>0$ | $\theta\to0$ always. If $\lvert f'\rvert$ grows towards $z$, then $\frac t2\lvert f'(t)\rvert\le\int_{t/2}^t\lvert f'\rvert\to0$. Otherwise $f'$ is bounded |
| Infinite end with $f>0$ | $f$ is convex and decreasing. Integrability gives $\lim\theta\ge1$. If $1\le\lim\theta<\infty$ the end is regular, if $\lim\theta=\infty$ it is light |
| Point where $f$ is unbounded | $f$ is convex and tends to $\infty$. Integrability gives $\lim\theta\le1$. Below 1 it is mild, at 1 critical |
| Zero of $f$, also of infinite order | Convex or concave. [A, section 6] treats both with no condition on the order. The limit of $\theta$ is not used |
| Pieces that are linear | Allowed. [A] and [CG, Lemma 2] ask that $f$ is strictly monotone and convex or concave, not strictly convex. So $\lvert f'\rvert$ may be constant |

So `Shape` satisfies all hypotheses of [U, Theorem 2]. **This proves `NormalLimit`.** Two sides of a pole may differ in any way, by [U, Lemmas 1 and 4]. A value of $f$ changed at a single point enters neither the loss nor the law of the sample. `deriv` is not affected near other points, and `IsFlat` allows finitely many exceptions, so a flat interval is not cut in two.

### 3.2 `CountLaw`

[CT, step 2] shows that (T) holds iff $I(f)<\infty$. It uses that $f$ is monotone near each end and that $\theta$ has a limit. If $\lim\theta\ne1$, $f$ is bounded by a power with a gain, also for $\lim\theta=\infty$. If $\lim\theta=1$, then $\theta\ge\frac12$ near the end, and that is all that is used. No regular variation occurs. So `LogShape` is not needed.

*Positivity.* If `deriv f x ≠ 0` for one $x$, then $f$ is `Curved` next to $x$: a function that is constant on both sides of $x$ and differentiable at $x$ has derivative zero. So `rate f > 0` on an interval and the integral is positive.

### 3.3 `LogShape`

*It gives what [CT] uses.* Let $L$ be a function of $u$. Then
$$\frac{uL'}L=(\theta-1)u\ \text{ at an infinite end},\qquad\frac{uL'}L=(1-\theta)u\ \text{ at a pole}.$$
So `LogShape` says exactly that $p_*=\lim uL'/L$ exists in $[-\infty,\infty]$.

| Use in [CT, sections 2 to 7] | From `Shape` and `LogShape` |
|---|---|
| $p_*\ge1$ | $\int^\infty du/L<\infty$ |
| $L$ is regularly varying with index $p_*<\infty$, and $L'/L\to0$ | $uL'/L\to p_*$ |
| $\theta\to1$ at heavy ends | $\theta=1\pm L'/L$ |
| $L$ increases far out | $uL'/L\to p_*\ge1$ and $f\in C^1$ |
| Critical ends that are not heavy, also with $p_*=\infty$ | They contribute a finite amount to $I(f)$. Step 2 gives (T) on them |
| $p(f)$ is the smallest $p_*$ | Near each end $\ell=u+O(1)$. The tail of $\ell(X)$ is the sum of the $\int_u^\infty dv/L_i$, up to constants |
| $p=\frac32$ and $I(f)=\infty$ | Karamata (K4) and Lemma 11. Lemma 11 needs $\theta\to1$ and $f$ strictly decreasing |
| Several ends | Ends with a larger index have fewer bins by a power of $n$. Ends with the same index have the same law, whatever their slowly varying factors are. **No comparison of two ends is needed**, so no condition on quotients |

*It cannot be dropped.* Far out let
$$f(t)=\frac{\psi(\log t)}t,\qquad\psi(u)=c\sum_{k\ge1}\frac{k^{-6}}{1+\bigl(\frac{u-e^k}k\bigr)^2},$$
and $f=0$ further left.

* *It is in `Shape`.* $\psi'/\psi\to0$ and $\psi''/\psi\to0$, because the $k$-th term changes on the scale $k$. So $\theta\to1$, $f'<0$ and $f''>0$ far out.
* *$I(f)<\infty$.* Up to constants the end contributes $\int\psi^{2/3}du\le C\sum_kk^{-4}\cdot k<\infty$. So the law of the contents is Borel(1).
* *`index f = 1`.* $\int u^q\psi\,du\ge c\sum_kk^{-5}e^{qk}=\infty$ for every $q>0$. So the clause for $\pi^{(1)}$ would ask for the sparse law.

So `ContentsLaw` without `LogShape` is false.

### 3.4 `GapEnds`

Let `Shape f` hold.

* **The first alternative holds by itself at every end that is not critical.** Finite limit: $\sqrt{|f'|}\le1+|f'|$, and $f'$ is integrable there. Mild pole: $f\le Ct^{-b}$ with $b<1$, so $\sqrt{|f'|}\le Ct^{-(1+b)/2}$. Infinite end with $\lim\theta>1$: $|f'(t)|\le\frac2tf(\frac t2)$ and $f\le Ct^{-1-\delta}$, so $\sqrt{|f'|}\le Ct^{-1-\delta/2}$.
* **So `GapEnds` is a condition at critical ends only.** There $\theta\to1$, that is $t\psi'/\psi\to0$.
* **Infinite critical end, second alternative.** $\psi>0$ and $\psi\to0$. If $\psi''\le0$ far out, $\psi$ would be concave and positive on a half-line, so it could not tend to $0$. So $\psi$ is convex, and then it decreases. With $t^2\psi''/\psi\to0$ these are all hypotheses of [HT, Theorem B], (H) included.
* **Critical pole, second alternative.** $\psi>0$ and $\psi\to0$. If $\psi$ were convex, $\psi\le Ct$ and $f$ would be bounded. So $\psi$ is concave. These are all hypotheses of Theorem G in [UR].

The condition is asked for each side and each end separately, as in Theorem G. The sign of $\psi''$ does not change under reflection, so $-\infty$ and left sides are right too. **This proves `GapLaw`**, with the joint limit. The bounds in [HT] and [UR] are in $L^2$, so the moments of repair 1 are proved as well.

## 4. Are the best histograms those of the notes?

Yes. The notes use two forms: limiting minimizers with knots in $[-\infty,\infty]$ [V, section 2], and $\lim_{\tau\downarrow0}$ over $\{L(H)<L_*+\tau\}$ [L]. `best` is the second one.

* *Finitely many lists.* `contents` is a composition of $n$. So for small $\varepsilon$ the set of lists within $\varepsilon$ of the least loss no longer changes, and it is `best`. It is not empty, because the loss is bounded below: an occupied bin with negative loss has probability above $\frac1{2n}$, so its length is bounded below.
* *From near minimizers to limits.* Along a subsequence the knots converge in $[-\infty,\infty]$. Occupied bins do not shrink to a point, since their loss would tend to $\infty$. Every occupied bin contains an observation. So only the first and the last occupied bin can become infinitely long, and each stays one bin with the same count. The contents do not change.
* *Back.* An unbounded bin is the limit of long bins with the same count, and their loss tends to $0$.
* *Outside the knots* the histogram is zero. This is the same as an empty bin, which costs $0$. So on $[0,1]$ the condition that $0$ and $1$ are knots changes neither the least loss nor the contents.
* *Knots at observations* may use the left or the right count, as in the notes. There are no ties almost surely.
* *$D$ matters for fixed $n$, not in the limit.* For five observations from $2(1-x)$ a grid search gave the same contents for $D=[0,1]$ and $D=[-4,9]$ in 37 of 40 samples.

## 5. Other traps, checked

| Item | Result |
|---|---|
| Sets that may not be measurable, in `Likely` | `Measure.real` is the outer probability. That it tends to $0$ is the stronger claim. Harmless |
| `Likely` with an empty `best` | Excluded, `Nonempty` is part of the event |
| `AEMeasurable` in `ConvergesTo` | True. For distinct observations inside $D$ the least loss with given contents is upper semicontinuous in the sample: move the knots with the observations. So `{c ∈ best}` is measurable up to a null set |
| `sInf`, `sSup` in `least`, `greatest` | The set is not empty almost surely, and lengths are at most $n$. No junk value |
| `centred` with a Bochner integral | The count is at most $n$ and measurable, so it is integrable. No junk value |
| $n=0$, division by $0$, $\sqrt0$ | One value of $n$. No effect on limits |
| `tsum` in `ContentsLaw` | `share c` has finite support and $\pi^{(p)}$ is summable. So the sum is not the junk value $0$ |
| `EReal` limits | $\pm\infty$ is allowed, as the notes need. At ordinary points and on zero pieces $\theta\to0$ and $(\theta-1)\lvert\log t\rvert\to-\infty$, so `LogShape` holds there |
| `index` | $q=0$ always counts, as $\ell^0=1$. So the index is in $[1,\infty]$ |
| `3 / 2 ≤ p` | Division in `ℝ≥0∞`, so $1.5$ |
| `poles`, `finsum` | `poles f` is a subset of $Z$, so the sum is finite. The value of $f$ at $z$ does not matter |
| `ell` at a pole, negative $x$ | $\log^+(0^{-1})=0$ at one point, a null set. `Real.posLog` uses $\log\lvert x\rvert$. Both right |
| `sparse` | Equal to $q_k$ of [CT]. The sum is $1$ and the mean $2e^{-1/2}=1.21306$, to 20 digits |
| `borelMass` | $e^{-k}k^{k-1}/k!$. Right |
| Continuity on `Ici 1` | Pointwise in $k$. For probability vectors this is continuity in total variation |
| `rayleigh` | Mass $1$, mean $\sqrt{\pi/2}$, variance $2-\frac\pi2$. Right |
| `gaussianReal 0 s` | $s$ is the variance. $s=v\,P\{f'(X)\ne0\}$ is $\sigma^2$. For $s=0$ it is the point mass, as needed for step densities |
| `Flats` | The `J k` are different, disjoint, maximal, and all of them. Every `Shape` has such a family |
| `Flats` with $K=0$ | Says that there is no flat interval. The sums are empty, and the limit is normal |
| `law.real (J k)` | This is $p_k$ |
| `IsDomain` | `support` is asked at every point. An isolated value $f(x)\ne0$ outside the support enlarges the allowed $D$. Harmless |

## 6. What I checked, and what not

* All definitions and statements in the two files, by hand. Signatures in Mathlib: `Real.posLog`, `IntegrableAtFilter`, `gaussianReal`, `Measure.pi`.
* Every use of definability in [CT, sections 2 to 7], [NL, section 1], [U, section 1], [HT, section 4.6] and [UR, section 5.1], against `Shape`, `LogShape` and `GapEnds`.
* Numbers: `sparse`, `rayleigh`, the limits $(\theta-1)u\to\pm a$ for $1/(t\log^at)$ and the pole of the same type. For the density of section 3.3: $\max|\psi'/\psi|$ near $e^k$ is $0.100,0.050,0.025$ for $k=10,20,40$, while $(\theta-1)u$ runs over $\pm2\cdot10^3,\pm2\cdot10^7,\pm6\cdot10^{15}$.
* The example of [V, section 2] in which the least loss $-0.749$ is not attained: a search with longer and longer bins gives contents $(1,1)$ and losses $-0.7465,-0.74898,-0.749$. This is what `best` returns.
* **Not checked:** the proofs of the quoted notes beyond the hypotheses they use, and whether the snippets compile. The arguments of sections 2 to 4 that are not in the notes are mine, and nobody has refereed them: every $D$ for [L] and [CT], the density without `LogShape`, `GapEnds` at ends that are not critical, and measurability.
