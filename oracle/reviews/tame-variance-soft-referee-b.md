# Referee report B: small regions add little to the variance, sections 6, 7, 9 and 10

*Referee report by an AI agent.*

Object: [tame-variance-soft.md](../notes/tame-variance-soft.md), sections 6, 7, 9 and 10, and the use of Theorem B for `ArmSmall` in [RestInterface.lean](../lean/TameBins/RestInterface.lean). Sections 1 to 5 and 8 are in [report A](tame-variance-soft-referee-a.md). I take the lemmas of sections 2 to 5 as given, with the repairs of report A.

## Verdict

**Correct after repairs.** Both parts of Theorem B hold for the Poisson model, with an absolute constant in the first part. Lemma 6 is correct as stated, for all best histograms at once. The repairs are short and change no exponent. One claim of the Lean plan in section 10 is false for Lemma 6 (finding 3), and the plan has to be changed there.

**Two answers for the Lean route** (proofs in section 2).

1. *Fixed $n$: yes.* Theorem B gives the corrected `SmallArm`, also when a bin crosses the pole. The main error is a function of the data in $\bar U$, so its second moment is transferred with a constant factor. The rest is an event of probability $O(n^{-9})$.
2. *The arm that ends at $a_n$: yes.* $Y$ can be `winLo` or `winHi` on the compact interval between $a_n$ and $c$. No problem with a pole or on an unbounded interval is needed. One condition: the events $S_i$ must still be stated for all $l,r$ in the **whole** closed arm, and not only in the compact part.

The shortest list of steps that I found is in section 3.

## 1. Findings

### Moderate

**1. (S1) for dense shells uses (Q1) for knots with right counts.** This is finding 1 of report A, and section 6 inherits it. "All best histograms share a knot" is not available for a dense site. What is available, by `best_with_cut`: on $S_i$ there is a $\tau_i$, a function of the data in site $i$, such that each best histogram $P$ on each $I'\supset$ site $i$ can be changed inside of $E_1\cup E_2\cup E_3$ only, into a best histogram with the knot $\tau_i$.

*Repair.* Let $m_\tau(I')$ be the least count of the best histograms on $I'$ with the knot $\tau$. It is $m(I'\cap\{x<\tau\})+m(I'\cap\{x>\tau\})$. Then
$$
m(I')\le m_\tau(I')\le m(I')+M(E_1\cup E_2\cup E_3).
$$
So in the bound for $\Delta(y)$ the term $M(\text{end of }j)$ appears a few times more, with three stretches in place of two. It has a norm of at most $Ca_j$ as before. For the greatest count the signs are reversed. In sparse blocks nothing changes: Lemma 6 is a statement on all best histograms, with any counts at the ends of $I'$.

**2. Fixed $n$ is not treated.** See section 2.

**3. Section 10: Lemma 6 has no gain that is bounded below.** The text says that both proofs "give a strict gain. The gain must be bounded below for all bins of one sample at once", and names only step 1 as a place to be changed. In step 2, case $c_2=0$, this is not possible. The bin is $[l,r)$ with $r>\tau$ and no observation in $(\tau,r)$, and the gain $\frac{2A-1}{h_a}-Q$ tends to $0$ if $l=a'$ and $r\downarrow\tau$. So a near fit does not have the knot $\tau$. It ends its bin anywhere in a short interval behind $\tau$.

*Repair.* For near fits prove this instead: *the bin with $\tau$ has no observation behind $\tau$*. The gain in the case $c_2\ge1$ is at least $\frac1{t(\tau)}\bigl(\frac{15}8A-\frac98\bigr)$, a fixed number. This is enough for counts. In the case $c_2=0$ step 2 shows that the exchange for $[a',\tau],(\tau,r)$ does not raise the cost, and the number of occupied bins is the same. So the knot can be inserted. This is the form of `isolate` and `exchange` in [ProfileBlockKnot.lean](../lean/TameBins/ProfileBlockKnot.lean).

*Step 1, first case, with a fixed gain.* Let $V(w,\tau)=\frac g2$ and $V(w',\tau)=\frac g2+1$, so $w'<w$. If a bin with $c_1\ge1$ observations left of $x$ ends at $r\in[w,\tau]$, move its end to $w'$, and not "by a little". The derivative is at least $\frac{c_1}{h^2}(\frac12g-2\lambda_0-2)$ on all of $[w',r]$. Since $1=V(w',w)\le F(w')(w-w')$, the gain is at least
$$
\Bigl(\frac g2-2\lambda_0-2\Bigr)\frac{t(w')}{\lambda_0\,t(\tau)^2},
$$
a number that depends on $\tau$ only. No bound that depends on the whole sample is needed.

### Minor

4. *Second part of Theorem B, "right of $r$ the histogram $P$ is best on an interval in $\bar U$".* It is not, if $I$ reaches beyond the outer end of $U$. First take the shared knot $\tau'$ near the outer end, then use $[r,\tau']$.
5. *Same place, the bound for $a_j$.* (6.1) bounds $\lambda$ per shell, but a sparse block can cover any number of shells. The bound $a_j\le C2^{(j-j_0)/16}\sqrt{V_*}$ is right for another reason: after a sparse block $\lambda$ starts again from at most $\lambda_0$, so only the dense shells since then count.
6. *Section 7, "the three parts of the event use disjoint data".* The right guard is stated from $\tau$, which is random. State it from $x_2$ for $N(x_2,r)$. This implies the guard from $\tau$, since there is no observation in $(\tau,x_2)$, and it is independent of the pattern. The bound for $\Pr(S_i^{(q)})$ stands.
7. *The case of a bin over the pole.* If $r$ lies beyond $U$, the bin contains the outer stretch, and Lemma 3 excludes it. The text covers $r$ in the outer shells in the second case only by $\frac{n^2}h$, which is also enough. In the first case say that the bin contains the whole next shell. The term $\frac{c_0(c_0-2y_0)}h$ is not needed: the old bin costs at least $-\frac{n^2}{t(r)}$.
8. *"It is a bounded number of zones."* A dense shell is exactly one zone. $\frac{f(T)}{f(2T)}\le2^{9/8}$ and $\frac{|f'(T)|}{|f'(2T)|}\le\frac97\cdot2\cdot2^{9/8}<5.7<8$. So the sentence "for simplicity" can go.
9. *$Y=m(\bar U)$ in Lean.* `winLo` and `winHi` are defined for compact intervals, and `win_measurable` asks for a continuous $f$. Use the $Y$ of section 2.
10. *`ZoneInterface.lean`: the Poisson versions are missing.* `ZoneCuts` and `ZoneEnvelope` are stated for exactly $n$ observations. The row argument needs both in the Poisson model, because it uses that the data in disjoint sets are independent. The sources (`exists_local_cuts`, `EnvelopeNear`, `EnvelopeAny`) are in the Poisson model, so nothing new has to be proved, but the Poisson versions should be statements too. The third moment in `ZoneEnvelope` is enough for the row, with other exponents in Hölder: $\|M\,1_A1_B\|_2\le\|M\|_3\Pr(A)^{1/12}\Pr(B)^{1/12}$, and $\Pr(S_i^c)\le C\lambda_i^{-12}$ in (S3).
11. *Section 9, the table.* I could not confirm it. See section 5.

## 2. Fixed $n$, and an arm that ends at $a_n$

**Setting.** $U$ is a critical arm with $P(\bar U)\le\frac12$, $c$ is its outer end, and $O=\bar U$. The distance $t$ is as in the note, and all places are given by their $t$. $C,c_0$ are absolute, $C_f$ may depend on $f$ and $U$.

**The place $a_n$**, a power of 2.

* *Pole.* Let $\Lambda=C\log n$ and $V(0,q)=\Lambda^2$. Let $a_n$ be the first power of 2 with $a_n\ge2q$. By (6.1) $\lambda(q)\le\frac18V(0,q)$, so $V(0,a_n)\le2\Lambda^2$.
* *Infinite end.* Let $a_n$ be the last power of 2 with $V(a_n,\infty)\ge1$. By (6.1) $V(a,\infty)\ge8\lambda(a)$, so $V(a_n,\infty)\le1.2$.

Let $I_n$ be the compact interval between $a_n$ and $c$, and $Y=$ `winLo` or `winHi` on $I_n$. It is a function of the data in $O$, and $f$ is continuous and positive on $I_n$. (For `win_measurable` replace $f$ outside of $I_n$ by a continuous function. The counts depend on $f$ on $I_n$ only.)

**The events.** Sites and cells are those of $I_n$. $S_i$ asks for the guards **for all $l,r\in\bar U$**, so also for $l$ between the pole and $a_n$, or $r$ beyond $a_n$. All $S_i$ are functions of the data in $O$. $S_i^{(q)}$ uses the data up to the end of $\bar U$ if fewer than $q$ sites are left on that side. (S1), (S2), (S3) and the rows hold with the proofs of the note, since $f$ is monotone on all of $\bar U$. The windows of sites at distance $2q+1$ are still disjoint.

**Variance.** $I_n$ is a finite union of cells. The first part of Theorem B, read for $I_n$, gives $\operatorname{Var}Y\le C(nP(\bar U)+1)\le\delta n$ for a short arm and large $n$. There is no run with infinitely many shells.

**The error.** Let $P$ be a best histogram on the line, for exactly $n$ observations, with the extreme count. Let $B$ be the event that one of the following fails.

1. *Outer end.* $P$ has a knot in each of three stretches next to $c$, of $n^{1/24}$ units each, and there is a cut $\tau'$ in the middle one. By `NoLongBin` and `ZoneCuts`, which are for exactly $n$ observations and for any $f$ outside, this fails with probability at most $C_fe^{-n^{c_0}}$.
2. *Pole.* No best histogram has a bin $[l,r)$ with $l<0$, $r\ge2q$. This is Lemma 7 of [tame-cuts.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/tame-cuts.md) with the repair in [its report](tame-cuts-referee.md), on the event (c) there. I checked it again, see below. The Poisson probability is at most $n^{-9}$, so it is at most $Cn^{-17/2}$ for exactly $n$ observations.

Off $B$ the histogram $P$ has a knot $\kappa$ in $[0,a_n]$ at a pole. At an infinite end nothing is needed there, $\kappa=\infty$. So $P$ is best between $\kappa$ and a knot in the outer stretches, *an interval in $\bar U$*. This covers every site but the outermost shell, and there the outer stretches do the work. Let $j=1,2,\dots$ number the sites from $a_n$ towards $c$. In the first good site $j$ both $P$ and the best histograms on $I_n$ can be changed near one end of the site so that they have the knot $\tau_j$, and near $c$ so that they have $\tau'$. Between $\tau_j$ and $\tau'$ both have the same extreme count. So with $N_0$ the number of observations in $\bar U\setminus I_n$
$$
|\text{inside}(\bar U,P)-Y|\le E_1+n\mathbf 1_B,
$$
$$
E_1=C\Bigl[N_0+M(\text{stretches at }c)+\sum_j\mathbf 1\{\text{sites }1,\dots,j-1\text{ fail}\}\bigl(M(\text{ends of }j)+M(j)\mathbf 1_{S_j^c}\bigr)+1\Bigr].
$$
If no site is good, the sum covers all of $I_n$.

*Its norm in the Poisson model.* $\|N_0\|_2\le C\Lambda^2$, the stretches give $C_fn^{3/8}$, and the sum is at most $C\sum_je^{-c_0\sqrt j}a_j$ by Hölder. Here $a_j\le C\Lambda2^{j/16}$ and $a_j\le C\sqrt n$. The terms with $j\le\log_2n$ add up to at most $Cn^{1/16}\Lambda\log n$, the others to at most $C\sqrt n\sqrt{\log n}\,e^{-c_0\sqrt{\log n}}$. So $\|E_1\|_2=o(\sqrt n)$.

*Exactly $n$ observations.* $E_1$ is a function of the data in $O$, and $P(O)\le\frac12$. So `transfer_window` for $E_1^2$ gives $\mathbb E[E_1^2\mid n]\le C\,\mathbb E[E_1^2]=o(n)$. And $n^2\Pr(B\mid n)\le Cn^{-6}$. So `Close` holds with every $\delta$. $\blacksquare$

*Why nothing else is needed.* Guards at a large distance were the problem in Proposition 3 of tame-cuts.md, and the outer pieces of Lemma 3 in report A. Here they do not occur, because each $S_i$ stops at the ends of $\bar U$. Everything that depends on data outside of $\bar U$ is in $B$, and $B$ is so rare that a crude transfer is enough. No median, no inequality of Dvoretzky, Kiefer and Wolfowitz.

**The first form of `ArmSmall`** ($E$ a function of the data in $O$) cannot follow from this, because $B$ depends on the data outside of $O$. It is false, as section 12 of tame-cuts.md says. One remark on the outline there: for $O=(\frac12,1]$, with probability exactly $\frac12$, a single cluster does not work. The cheapest wide bin ends at $\frac12$, by a small computation without noise. The example in report A, or a smaller $O$, is safe.

**Lemma 7 with the repair, checked.** Let $\mu_1=V(0,q)/q$. By (6.1) the mean of $nf$ on $[q,2q)$ and on $[q,r)$, $r\le3q$, is at most $\frac{\lambda(q)}q\le\frac{\mu_1}8$. So $\varepsilon_0=\frac18$ is enough, and "for large $n$" is not needed. Cut at $q$, at $2q$ if $r\ge3q$, and at $0$ if $|l|>q$. All pieces have length at least $q$, and one has mean at least $\frac12\mu_1$. Let $\mu_*$ be the largest mean. The bias falls by at least $\frac q2(\mu_*-\frac18\mu_1)^2\ge0.28\,q\mu_*^2$. The noise rises by at most $8\Lambda\mu_*+8\Lambda^2/q\le24\Lambda\mu_*$, as $q\mu_*\ge\frac12\Lambda^2\ge\frac12\Lambda$, and $0.28\,q\mu_*^2\ge0.14\Lambda^2\mu_*$. So the cuts gain for $\Lambda\ge200$. $f$ is arbitrary outside of $[0,2q)$ and, if $r<3q$, of $[0,3q)$.

This replaces the Claim of section 7. The Claim is correct too, with $V_*=n^{2/5}$, but it has two cases and needs the comparison $t(r_*)\ge n^3t(w)$.

## 3. The shortest complete list of steps for critical ends

"There" means that it is in Lean, or in work under this name. The estimates are guesses, in lines.

| Step | Content | Uses | Lines |
|---|---|---|---:|
| 1 | (6.1) from $\theta\in[\frac78,\frac98]$, and $V(0,t)\ge8\lambda(t)$ at a pole, $V(t,\infty)\ge8\lambda(t)$ at an infinite end. A dense shell is *one* `IsZone` | `Critical`, `CurvedEnd` | 150 to 250 |
| 2 | The place $a_n$. Cells and sites of $I_n$: dense shells, blocks of mass between $M$ and $2M$, short rest runs. $\sum a_j^2\le C(nP+1)$, and $a_j\le C\Lambda2^{j/16}$ | 1 | 250 to 400 |
| 3 | Lemma 2 for a finite row | `efron_stein_blocks` | 80 to 150 |
| 4 | Lemma 4 for monotone $f$, with the fixed gain | (2.2) | 150 to 250 |
| 5 | The knot in a sparse block, for attained minimizers: Lemma 8 of tame-cuts.md, or Lemma 6 | costs from `SparseDetMoves`, patterns of `ProfileBlockKnot` | 250 to 400 |
| 6 | $S_i$, $S_i^{(q)}$, (S1) to (S3) for all $l,r\in\bar U$, Poisson model. (S1) in the form of finding 1 | 4, 5, `exists_local_cuts`, `best_with_cut` | 350 to 500 |
| 7 | Rows: $\Pr(u\text{ sites fail})\le Ce^{-c\sqrt u}$ | 6 | 100 to 150 |
| 8 | $\|\Delta(y)\|_2\le C\sum e^{-c\sqrt{\lvert i-j\rvert}}a_j$, and $\operatorname{Var}Y\le C(nP+1)$ | 2, 3, 7, `ZoneVariance`, `EnvelopeAny` | 250 to 400 |
| 9 | Lemma 7 with the repair, for exactly $n$ observations | event (c) | 150 to 250 |
| 10 | The outer end: knots near $c$ and the shared knot | `NoLongBin`, `ZoneCuts`, `best_with_cut` | 100 to 150 |
| 11 | The error $E_1+n1_B$, its norm, the transfer, `ArmCritical` | 7, 9, 10, `transfer_window` | 250 to 400 |
| | **Sum** | | **2,100 to 3,300** |

*Not needed:* Lemma D1 of sparse-lean.md, the Claim of section 7, `gapLo` and `gapHi`, `LogShape`, a second sample in Efron and Stein, far guards at fixed $n$.

*Order.* Step 5 first (it is the only step with a new comparison of costs), then 6 to 8. Steps 9 to 11 do not depend on 5 except for (S1).

*Two languages.* Step 8 is about partitions of $I_n$ with marks for a configuration of any size (`winCounts`, `WinMin`), steps 9 to 11 are about `Gap.IsBest` for exactly $n$ observations. Lemma 4 and the sparse knot are needed in both. State them once for a counting function and an arbitrary monotone $V$, as `Near` in `SparseDetCost.lean` does. There the number of observations and the intensity are not tied to each other.

**The two Lean theorems named in the task.**

* `Tails.no_cross` does not replace step 9. It holds with probability $1-\delta$ for fixed $\delta$, for $\lambda\ge\Lambda(\delta)$, and under `LogShape`. The exceptional event would add $\delta n^2$ to a second moment. Its deterministic part `Cross.no_bin` has the right algebra, but its hypotheses are for all places on the line, and `g3` is a condition on the other side of the pole. Lemma 7 with the repair is shorter than checking them.
* `Profile.block_goal` does not replace step 5. It needs $\lambda\le M$ on the whole region behind the block and enough observations before it ($2h_1\le b$, $3E\le h_1$ with $E$ a bound for *all* deviations). A sparse block between two dense shells has neither. The lemmas `isolate` and `exchange` behind it are the pattern to copy.

## 4. What I checked

**Efron and Stein (section 6).** The cells are fixed, so in the Poisson model their data are independent. When cell $i$ is drawn again, $m(I_{<i})$ and $m(I_{>i})$ do not change. The constant 2 is right. $\Delta_i$ is a sum of two terms $\Delta(y)$, on $I$ and on $I_{\ge i}$. $m$ is at most the number of observations, so square integrable, and it is measurable (`win_measurable`). The number of cells is finite, since each site has mass at least 1 and there is at most one other cell between two sites.

**The other points.**

| Point | Result |
|---|---|
| (6.1), and $K\asymp\lambda^{1/3}$, $N\asymp\lambda^{2/3}$ in a dense shell | Correct |
| Constants absolute, order $\lambda_0,B,g,M$ | Correct. $\lambda_0$ depends on $K_0,b$ only, $g_0$ is of the order $\lambda_0^{4/3}$. $p_1\approx e^{-2g}$ is extremely small, so $C$ is extremely large |
| Bins that cover many shells | Correct. Lemma 4 is for all $l,r\in\bar U$ at once |
| (S2), (S3), the factor $1.8$, $\Phi\ge\frac13(q-1)$, (2.2) with $\mu=\frac13$ | Correct |
| Rows, with the union bound over at most $C\sqrt u$ sites | Correct |
| Hölder, $CK^{1/8}\sqrt N\le Ca_j$, $K\sqrt N\lambda^{-1}\le Ca_j$ | Correct |
| $\lambda$ falls very slowly, for example $f=\frac1{x\log x(\log\log x)^2}$, or stays near 1 for a long range | Correct. Only $\sum a_j^2$ enters, which is the mass, and neither the number of shells nor $\sum a_j$ |
| $\lambda$ goes back and forth across $\lambda_0$ | Correct. A short run has mass below $M$ and a dense neighbour |
| Shells and cells without an observation | Correct. All bounds are for $N(j)$, and $m=0$ there |
| Lemma 6: facts (i) to (iii), (7.2), steps 1 and 2 | Correct, with $r=\infty$, with $l=\tau$, with any counts at the ends, with $I'$ that starts or ends at the block |
| Least and greatest count | Correct after finding 1 |
| All best histograms at once | Correct for sparse blocks. For dense shells after finding 1 |
| Observations next to the pole, and on its other side | Correct. At a cut at $z$ or $w$ any $f$ on the other side is allowed |
| $o(\sqrt n)$ for fixed $f$ and $U$ | Correct. The rate is $\sqrt n\,e^{-c\sqrt{\log n}}$ up to logarithms, not uniform in $f$ |

**Section 9.** The heuristics for the three routes that fail are right in order of size. The sketch for all monotone densities has a step that is not mentioned: in section 6, (S2) uses (6.1), and for a general monotone $f$ this is not available. The step can be repaired for good zones. Let $q$ good zones lie between $p$ and $z_q$, with lengths $x_k$, and let $D_k$ be the change of $nf$ over zone $k$ and $D=|nf(z_q)-nf(p)|$. Then $D_kx_k\ge K_k^3$, $D_k^2x_k\ge K_k^3\,n\varphi_k$ and $\Phi(z_q)\ge\frac12\sum D_kx_k$. Beyond $z_q$ (2.2) applies with $\mu=\frac D{nf(p)+D}$. If $D\ge\frac12nf(p)$, then $\mu\ge\frac13$ and $\mu\Phi(z_q)\ge cq$. Otherwise $\varphi_k\ge\frac12f(p)$ for all $k$, and $\mu\Phi(z_q)\ge\frac{cD}{nf(p)}\sum D_kx_k\ge\frac c{nf(p)}\sum D_k^2x_k\ge cq$. So the far guards are not the obstruction. The runs are, as the text says.

**Section 10.** Steps 9 to 13 are the right ones, with the changes of section 3 above. Finding 3 corrects the first of the points to watch.

## 5. Numerical checks

Scripts in the scratch folder `softref-b`, each at most two minutes. They prove nothing.

* **Lemma 6** (`iso.cpp`). $\lambda$ constant on the block, and growing or falling at the greatest rate $t^{\pm1/8}$ outside. The data outside of the block are clustered at random, up to the limit in (7.1). 250 windows for each setting. Number of windows without the knot at $\tau$:

| $\lambda$ | $B$ | $g=1$ | $g=3$ | $g=6$ | $g=10$ |
|---:|---:|---:|---:|---:|---:|
| 0.3 | 2 | 40 | 0 | 0 | 0 |
| 0.3 | 4 | 79 | 0 | 0 | 0 |
| 1 | 2 | 115 | 0 | 0 | 0 |
| 1 | 4 | 161 | 9 | 0 | 0 |
| 3 | 2 | 181 | 42 | 2 | 0 |
| 3 | 4 | 209 | 97 | 0 | 0 |

  This agrees with the lemma: $g_0$ grows with $\lambda_0$ and $B$.
* **Variance on critical arms** (`var.cpp`, 100 samples, so an error of about 14%). $\operatorname{Var}m/\text{mass}$ is $0.41,0.27,0.32,0.27,0.22$ for constant $\lambda=0.3,1,3,10,40$ and mass 150, and $0.27$ and $0.24$ for $\frac1{x\log^2x}$ and $\frac1{x\log x(\log\log x)^2}$ with $n=300$. No sign of growth.
* **The arm that ends at $a_n$** (`trunc.cpp`, 60 samples). For $\frac1{x\log^2x}$ the counts of the whole problem and of the problem on $I_n$ differ by $1.4$ ($n=100$) and $1.2$ ($n=300$) in mean square root, and by at most 3. For the pole $\frac1{x(1-\log x)^2}$ and $V(0,q)=3$ or $8$ they differ by $2.8$ and $6.8$, the same for both $n$. This was a pole at the end of the domain, without a second side.
* **Lemma 7** (`pole.py`). The least value of the bias over $q\mu_*^2$ in 400,000 random cases was $0.38$. The proof gives $0.28$.
* **The table in section 9 is not confirmed.** My program finds free knots in gaps on a grid with refinement. It is too coarse where $f$ is nearly flat: for $f=2x$, $n=300$ the mean count rises from $31$ to $35$ and the variance from $0.14n$ to $0.20n$ when the grid gets finer, and the table has $0.39n$. For the uniform density it does not see the ties. For the pole I get $0.15n$, where the table has $0.31n$. This looks like the same defect of my program, but I did not settle it. My values are also below $0.5$, so they do not speak against the text. The normal limit does not use the table.

## 6. What I did not check

* The lemmas of sections 2 to 5, (Q1) and (Q2), and section 8. They are in report A.
* The event (c) and Lemma 8 of tame-cuts.md in detail. I use the result of its report.
* The 62 random monotone densities of section 9, the statement quoted from [A, Theorem 3], and [H1, Theorem 2].
* A pole with two sides in a simulation.
* Whether the Lean names in the table of section 3 have exactly the hypotheses that are needed. I read `NoLongBin`, `ZoneCuts`, `ZoneEnvelope`, `ZoneVariance`, `best_with_cut`, `transfer_window`, `win_measurable` and `efron_stein_blocks`, and I compiled nothing.
