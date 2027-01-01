# Referee report on `unique-poles.md`

*By an AI agent, the same one that wrote [unique-referee.md](unique-referee.md). I read the note line by line and rederived its steps by hand. I read the cited places in [unique.md](../notes/unique.md) = [U], [unique-ends.md](../notes/unique-ends.md) = [E], [gap-lean.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/gap-lean.md) = [GL], [count-gap.md](../notes/count-gap.md) = [CG] and [variance-tails.md](../notes/variance-tails.md) = [T], and the statement of `obs_likely` in Lean. No computation was needed. Nobody has checked this report.*

## 1. Verdict

**Theorem 1 and Theorem 2 are correct. The proof of Lemma 4 has one gap (P1), at a point with a mild pole on one side and a finite positive limit on the other side. It has a short repair.** Everything else is correct, or needs one more sentence.

| Result | Verdict |
|---|---|
| Input (S) | Correct. It is in Lean in the form used (`obs_likely`) |
| Input (K) | Correct, and the argument is local. There is a much shorter proof (section 2) that needs neither Theorem 3 of [U] nor its repairs |
| (F1) to (F4) | Correct. (F3) should ask that $f$ is continuous at $r$ |
| Lemma 3 | Correct. A shorter proof is in section 3 |
| Lemma 4 | Gap (P1), repaired in section 4. (3.3) is correct, and simpler at a pole than written |
| Section 4, reduction to (4.1) | Correct after one word (P2) |
| Lemma 5 | Correct |
| Theorem 2 | Correct, with (a), (b) and (c) |
| Lemma 6 | Correct after a small repair (P3) |
| Section 7 | Correct. The pieces cover all supports (section 8) |
| [U], section 4, one sentence | Wrong reason for a true claim (P4). I missed this in my earlier report |

## 2. The inputs

**(S).** `obs_likely` in `OneCount/ObsCuts.lean` is for every density, every domain $D$, and every interval inside a piece where $f$ is positive, $C^2$, $f'\ne0$, and convex or concave. Nothing is asked of $f$ elsewhere. The knot is an observation with the left count, and it is in every best list. This should be cited in place of a remark in [U].

**(K): the repairs in [U], section 6.** I checked them against my list. The longer middle part answers E1. The shared knots at observations on both sides of all turning points, with Lemma F in its local version, replace the part of my E2 that asked for a local Lemma G. This is right, and simpler.

**(K): is it local?** Yes.

* [T], Lemmas 2 and 4: a bin that meets the outer part and does not contain $K_E$ lies in the regular end. All cuts, comparisons and guards in the proofs use data and values of $f$ in the end only.
* "No bin contains $K_E$" follows from one common knot inside $K_E$. (S) gives it, whatever $f$ does elsewhere.
* An order $b\in(0,1)$ gives (R) near the pole. The setting gives convexity.
* For fixed $n$, [CG], section 4.2, conditions data beyond $\kappa_-$ only.

**A shorter proof of (K).** *No agreement between knots, no sum over shells and no convexity are needed.* One forced knot is enough.

> Number the blocks of [T], section 2, from the pole on, starting at $x_*$ with $nF(x_*)=1$. By [T], Lemma 6, none of the first $k$ blocks is decoupling with probability at most $Ce^{-c\sqrt k}$. Choose $k$ so that this is at most $\frac\eta4$. A decoupling block contains an observation $\tau$ that is a knot, with a fixed count, of every best histogram without a bin $\supset K_E$ ([T], Lemmas 2 and 4). By (S) no best histogram has such a bin, with probability $\to1$. From one block to the next $\lambda$ grows by a bounded factor. So the first $k$ blocks and the piece before them have at most $K=K(k)$ expected observations. $\square$

*Fixed $n$.* The guards are needed only up to the inner side of $K_E$, so the events depend on data of probability at most $1-c$. Given the total number $n$, the law of these data has a density of at most $C$ with respect to the Poisson law. So the bound becomes $C'e^{-c\sqrt k}$.

So the first "weakest point" of section 8 goes away. What (K) rests on is [T], sections 3 to 5, which two referees have read.

## 3. Section 2 and Lemma 3

**(F1).** Correct, also if one of the bins is empty. **(F2).** Correct. **(F3).** The formula $\frac{r-l}HE(r-)=p-2\int_l^rf+2(r-l)f(r)$ is right, and its derivative in $r$ is $2(r-l)f'(r)>0$. "Increases strictly in a neighbourhood of $r$" allows a jump at $r$. Then (F2) does not give that $r$ is at an observation. Ask for continuity. Lemma 5 uses (F3) at $l<z$ only, so nothing changes.

**(F4).** Correct. Lemma 1 of [E] needs continuity of $f$ at $k$ only, so a jump or a pole inside of the bins does no harm. Equal heights and equal $E>0$ give equal means by [E], (2.1). The best histogram with the added knot is covered by Lemma 2 of [E], since this lemma is about all best histograms at once.

**Lemma 3.** Correct. I checked the cases (i), (ii), $l_*\ge z$, and a second march that ends at $k\le z$, also with $k=z$ or $l_*=z$. The second march cannot jump over $l_*$, since $l_*$ is a knot of both.

*A simpler proof.* The cases are not about two histograms. They are about one:

> **Claim.** Let $R$ be best with the knots $l_*<k$ in $[T_1,T_2]$. Suppose that $E(l_*+)\le0$ if $l_*<z$, and $E(k-)\le0$ if $k>z$. Then $R$ has no occupied bin in $[l_*,k]$.
>
> *Proof.* Suppose that there is an occupied bin in $[l_*,k]\cap[T_1,z]$. By 3 all bins between $l_*$ and it are occupied. So the bin that starts at $l_*$ is occupied and ends at or before $z$, and 1 gives $E(l_*+)>0$, a contradiction. In the same way there is none in $[l_*,k]\cap[z,T_2]$. So the only occupied bin is some $[c,d]$ with $c<z<d$, and all other bins in $[l_*,k]$ are empty. By 2 let $E(c+)>0$. Then $c\ne l_*$. So the bin before $c$ is empty, $c$ can move to the left, and the loss falls. If $E(d-)>0$, move $d$ to the right. $\square$

March from $T_1$ up to the first common knot $l_*$ with $l_*\ge z$ or $E(l_*+)\le0$, then from $T_2$ down to $l_*$, or to a common knot $k>l_*$ with $k\le z$ or $E(k-)\le0$. The claim says that $P$ and $Q$ are both empty on $[l_*,k]$. This is Lemma 3, without (i) and (ii).

## 4. Lemma 4

**P1. One constant for both sides is not enough.** *Place:* "If $W$ shrinks to $z$, then $C_W/\mu_W\to0$." *What is wrong:* $\mu_W$ is the infimum over **both** high sides, and $C_W$ the greatest number of both. Let $f=1$ in the limit from the left, and $f=\log\frac1x$ on the right of $z=0$. Then $\mu_W\to1$ and $C_W\ge\sup x|f'(x)|=1$. So $C_W<\frac18\mu_W$ is false for every $W$. This is in the setting of Theorem 1 (a mild pole inside $D$ next to a finite positive limit).

*Repair.* Use the constants $\mu_\pm$, $C_\pm$ of each side. For each high side $C_\pm/\mu_\pm\to0$: if the limit is finite and positive, $C\to0$. If there is a mild pole, $C$ is bounded and $\mu\to\infty$. (3.1), (3.3), and the conditions 1 and 3 are about one side only, so they hold as written. In condition 2 only the case above is new. Let the pole be on the right. For small $W$ $f(l)+C_-<\mu_+$ on the left. So $x=r$, and (3.2) gives $\bar f\le f(r)+C_+$. If $\bar f\le f(r)$, then $E(r-)\ge H^2>0$. If not, the next bin on the right has a mean of at most $f(r)<\bar f$, so by (F1) and (3.3) its height is at most $H$. So $H\ge\frac12\mu_+>2C_+$, and $E(r-)>0$. In short: *treat the side with the finite limit as the lower one, as in the item "one side is high".*

If both limits are finite, or both sides have a mild pole, the text is right with $\mu=\min\mu_\pm$ and $C=\max C_\pm$.

**(3.3).** Correct. With a finite limit the means are monotone on the side, so the heights are monotone by (F1), and they fall by at most $2C_W$ in total. *At a mild pole it is simpler than written.* The means fall away from $z$, so by (F1) the heights fall too. So the bin of greatest height in $[T_2,T_3]$ is the first one after $T_2$, and all bins between $z$ and it have $H\ge\frac34\mu_W$. No third common knot is needed.

**A knot at $z$, or a bin that contains $z$.** A bin with an end at $z$ belongs to one side, and conditions 1 and 3 treat it. For $l<z<r$, (3.2) is right: on a low side the mean is at most the value at the outer end, and on a high side at most this value plus $C$. If $l=T_1$, the bin before $l$ is outside of $[T_1,T_2]$, and (3.3) was stated for it as well. So "Both sides are high" has no hole there.

**Zeros.** Correct, and nothing small is needed: $f(l)\ge\bar f$ or $f(r)\ge\bar f$ in each bin.

## 5. Section 4 and Lemma 5

**P2. The reduction to (4.1).** The argument is right: if the means on the two sides of $t$ are different, there is a force at $t$, and Lemma A makes $t$ a common knot. But the force of $t$ in $P$ is about the bins of $P$ next to $t$, and these may be shorter than $[l,t]$ and $[t,r]$. *Repair:* use Lemma A for the best histogram "$R$ with the knot $t$ added". It is the same function, and its bins at $t$ are $[l,t]$ and $[t,r]$. If it has a force at $t$, then $R$ has the knot $t$, a contradiction.

This fact is in Lean for all densities on $[0,1]$, without continuity: `balance_cut` in `FreeCuts/Balance.lean`. Continuity is not needed, because a cut at equal heights that moves by $\delta$ changes the loss by a first order term proportional to $G(t)=\int_l^t(\bar f-f)$. So the means are equal also if $t=z$. The note does not need this.

**P4. The same place in [U], section 4.** There it says: "the loss does not change if it is added, and the split identity gives equal means." This reason is wrong. If the heights are equal, the function is the same, so the loss is the same **whatever the means are**. In (2.2) of [CG], $d^2=g^2$ holds automatically. The claim is true almost surely, by Lemma A as in P2. Lean is not affected: `one_list` takes the equal means from `balance_cut`, which is an almost sure statement. I had passed this step in my earlier report. That was my mistake.

**Lemma 5, signs.** Correct.

* After the reflection and the change of sign, $f$ increases on $[l,t]$, and $f(l)<\bar f<f(t)$. If $f$ decreases on the right of $z$, its least value on $[z,r]$ is $f(r)$, so $f(r)<\bar f$.
* If $f$ increases there, then $f(z+)<\bar f<f(z-)$, and this is a jump down. For small $W$ the values on the two sides are separated, so $f(r)<f(t)$. This uses only that the limits are different, so it holds with a pole on one side.
* If $f(z+)\ge f(z-)$, then $f$ is strictly monotone on $[l,r]$, and $\varphi\ne0$. This covers the points of $Z$ where only the convexity changes.
* *The case $t=z$.* $\psi=(1-q)l+qr-z$ has the derivatives $1-q$ and $q$, both positive. $f$ need not be continuous at $t$, since $\psi$ does not contain $f$.

**The chain.** Correct.

* The first bin $[u,s_1]$ is on the left of $z$, as $l$ is free. So $E(u+)>0$ by 1, $E(s_1-)\ge0$ by (F2), and $\beta>0$.
* For a bin between two free knots both numbers are at least $0$, and one of them is positive: by 1 for a bin on one side, by 2 for the bin around $z$. So the entries next to the diagonal are strictly negative, and Perron and Frobenius apply to the semidefinite $M$. Here the height condition of [U], Lemma F, is not needed.
* No empty bin is between $u$ and $v$: by 3 it could only end at $l$ or start at $r$, and then $l$ or $r$ is at an observation by (F3).
* $w_l\ne0$ if $\xi\ne0$, as $l$ is one of the variables. So the second equation fails also if $r=v$.

**Isolated zeros and probability zero.** Correct. Only $u$ moves, and the point $(u,s)$ is an isolated zero of a $C^1$ map. So for fixed other observations and one of finitely many cases there are countably many $u$. The bad set of samples is a projection of a Borel set, so Fubini's theorem applies. The events of Lemma 4 depend on the sample too, but they are used only as conditions on $R$. If $l$ and $r$ are both at observations, the same holds with $r$ alone.

## 6. Theorem 2

**(a)** I agree with the coordinator: correct. $g_i(\lambda y)=\alpha_i(\lambda^{-2}-\lambda^{-1-b})$ has the right sign, and the comparison uses (5.1) only.

**(b)** Correct. The induction goes through in this order:

1. *Length $1$.* $M_c(s)=\frac{c_1^2}s-2c_1s^{-b}$ exactly.
2. *Lower bound,* for every length: $F(s)-F(y)\le(s-y)s^{-b}$ gives $M_c(s)\ge m_c^\circ-2c_1s^{-b}$ for all $s$, without an error term.
3. *The infimum $m_c^\circ$ is attained.* The loss of $(c_2,\dots,c_m)$ tends to $\infty$ for $y_1\to0$, since a bin shrinks. For $y_1\to\infty$ it is, by (5.3) for the shorter list, $m^\circ_{(c_2,\dots)}-2c_2y_1^{-b}+O(1/y_1)$. As $b<1$, this tends to $m^\circ_{(c_2,\dots)}$ **from below**. So the infimum is less than the limit at $\infty$, and it is attained.
4. *Upper bound.* With $y_1=y^\circ$ the first bin costs $-2c_1\frac{s^{1-b}}{s-y^\circ}+O(\frac1s)=-2c_1s^{-b}+O(\frac1s)$.

*Existence of a minimum in (a).* Correct. A bin with the content $c$ and length $h$ has a loss of at least $c\,\frac{c-2h^{1-b}}h$. This tends to $\infty$ for $h\to0$, and it is bounded below. So the minimum is attained at a place with $y_1>\dots>y_{m-1}$ inside, where $f$ is continuous.

**(c)** Correct. $\sigma$ is analytic and not constant, so its range is an interval, and the tails of the lists agree on an interval. This is a set with an accumulation point in $(0,\infty)$, so the induction applies.

## 7. Lemma 6

**The claim on the limit problem.** Correct.

* *Lemma A and Lemma 2.* Given their number, the points are independent with a density, so both hold. For Lemma 2 at $T$ itself one moves $T$, and the function $M$ in the proof of [E] is the least loss between $T$ and $0$. This is the part problem. For $T'<T$ it is the part problem of $T'$.
* Every knot with a force is common and at a point of $\Pi$. So between $T'$ and $0$ there are no forces, and $P$, $Q$ are *the* stationary chains of Theorem 2.
* The exceptional set is one fixed countable set, for all pairs of lists of integers. $\Pi$ has almost surely no point in it. So the claim holds for all $T$ and both counts at once.

**Compactness.** Correct.

* *Bins that shrink.* The scaled loss is bounded above by a comparison, every bin has a loss that is bounded below, and a bin that shrinks has a loss that tends to $\infty$, uniformly in $n$, since $nF(\varepsilon_n\,\cdot)$ converges uniformly.
* *Knots that sit at an observation only in the limit.* The condition on the counts is closed, as the limits of the observations are different points. The knot may take either count there. The claim allows both.
* *Bins without observations.* The contents are constant along the subsequence and positive, so the limits have none.
* *Count at $T$.* The index and the count are constant on the subsequence.
* *Optimality of the limit.* Move the knots of a competitor together with the observations. The losses converge.
* If the count at $T_n$ is $0$, both histograms are empty between $T_n$ and $0$. The text should mention this case.

*One word on Skorokhod's theorem.* The event should depend on the scaled observations in $(0,U]$ only. It does: "for some observation $T\le U$ and one count, the part problem has two different solutions without empty bins, with the same $E$ at $T$". This is what the proof uses.

**P3. No empty bins.** *Place:* "There are no empty bins between it and $0$." The argument moves the start of the occupied bin on the side away from $0$. If the empty bin ends at the common knot $S$ at a fixed place, this occupied bin starts at $S$ and is not between $S$ and $0$, and the empty bin can be short. *Repair:* take two common knots $S_1<S_2$ at fixed places in the monotone piece. If there is an empty bin in $[0,S_1]$, all bins from it up to $S_2$ are empty, by the argument of the note. But $[S_1,S_2]$ contains observations with probability $\to1$.

**The last step, from equal contents to equal knots.** Correct. It uses the true $f$ and the true $n$: $E_{P_n}=E_{Q_n}$ at $T_n$ almost surely by Lemma 2 of [E], and $f$ is convex near the pole. So (5.1) holds, and $E$ at the far end of a bin is, for a fixed content, strictly monotone in its other end. The common end is an observation (Lemma 2 again) or a free knot (continuity). This step is what makes the proof work without uniqueness of stationary chains for the true $f$.

## 8. Section 7: do the pieces cover the support?

Yes. $Z$ contains the finite ends of $D$, and an infinite end needs no point.

| $D$ | What covers it |
|---|---|
| Interval | Each inside $z$ by its $[T_1,T_2]$, each end by the item for its type, the rest by [E], Theorem A, between two common knots at observations |
| Half-line | The same. At the infinite end $f\to0$, as $f$ is monotone there and integrable. So [E], Theorem A, goes up to it |
| Line | The same with two infinite ends. $f$ cannot be monotone on the whole line, so $Z$ has a point inside |

*If $Z$ has no point inside $D$* (exponential, $2x$, gamma with shape less than $1$), there is no $T_1(z)$ or $T_2(z)$. Take one common knot at an observation from (S) and go to both ends. The text should say this.

[E], Theorem A, is stated up to the end of the support. Between two common knots the same proof works: $E>0$ on the side where $f$ is greater, and empty bins can only be next to the other knot. If both histograms reach an empty bin, everything beyond it, up to the next common knot, is empty in both.

A finite end with a positive limit or a mild pole is only one high side, so P1 does not matter there. $E>0$ holds at both ends of every bin, so the march outwards works for $f$ that rises or falls.

The last paragraph is right: a bin with a point $t$ as in section 4 has no common knot inside. So if it contains $z$, it lies in $[T_1(z),T_2(z)]$. If it contains no point of $Z$, $f$ is strictly monotone on it, and $t\notin Z$.

The Beta and gamma densities satisfy the setting: a pole $x^{a-1}$, $0<a<1$, has the order $1-a\in(0,1)$, and all of them have finitely many pieces.

## 9. List of changes, by importance

1. P1: one pair $\mu$, $C$ for each side of $z$, and the case "finite limit next to a mild pole" in condition 2.
2. The short proof of (K) from [T], Lemmas 2, 4 and 6, in place of Theorem 3 of [U].
3. P3: two common knots in the proof that there are no empty bins near the pole.
4. P2: Lemma A for $R$ with the added knot. And P4: the reason for equal means in [U], section 4.
5. The claim of section 3 in place of the cases in the proof of Lemma 3.
6. Small: continuity in (F3), the case that $Z$ has no point inside $D$, the case of the count $0$ at $T_n$, the simpler (3.3) at a pole, and `obs_likely` for (S).

**The weakest point that remains** is (K), but now only through [T], sections 3 to 5: the forced knots in A-blocks and B-blocks near a pole. That proof was read by two referees and is not in Lean. I checked how it is used and that it is local. I did not check Lemma 1 of [T] again. Everything else that Theorem 1 uses is proved in the note, in [E], or in Lean.
