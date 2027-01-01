# Referee report on tame-cuts.md, and which route to formalize

*Referee report by an AI agent.*

Object: [tame-cuts.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/tame-cuts.md), all sections. Compared with: [tame-variance-soft.md](../notes/tame-variance-soft.md) (the *soft note*), report [A](tame-variance-soft-referee-a.md) on its sections 1 to 5 and 8, and report [B](tame-variance-soft-referee-b.md) on sections 6, 7, 9, 10, which was not finished when I read it.

## Verdict

**Correct after repairs.** Theorem 1, Corollary 2 and Proposition 3 hold, given the quoted statements. I found no gap in the main line and no counterexample. In Proposition 1 the constant is absolute. The repairs concern bins that come from outside of an arm, and places where a quoted theorem does not fit word for word. All of them are short.

**Route.** Do not formalize this note as a whole. Take Theorem A of the soft note for all ends that are not critical, and the row argument of the soft note for critical ends, with Lemma 7 and Lemma 8 from here. The repaired `ArmSmall` of section 12 is the interface that fits both.

## 1. Findings

### Serious

None.

### Moderate

**1. Lemma 7 needs $r$ in the arm, but it is used where $r$ may lie beyond it.** For a gap this is correct, since the outer end of the arm is a knot. In section 11 (the defect $T$) and in Proposition 3 the problem is on the whole line, and a bin $[l,r)$ over the pole can end beyond the window or beyond the curved piece. Then "the mean of $nf$ on $[q,r)$ is at most $nf(q)$" is not available.

*Repair.* If $r\ge3q$, cut at $2q$ as well. The piece $[q,2q)$ has length $q$ and a mean of at most $\varepsilon_0\mu_1$. It takes the part of $[q,r)$ in the proof. The other pieces have length at least $q$, so the noise rises by at most $8\Lambda\mu_*+8\Lambda^2/q$. The bias falls by at least $\frac q2(\mu_*-\varepsilon_0\mu_1)^2$ as before. If $2q\le r<3q$, then $r$ is in the arm and the old proof applies. So **no best histogram on any interval has a bin with $l<0$ and $r\ge2q$, whatever $f$ is outside of the arm.** This is the form to put into Lean.

*Added later:* the old proof of Lemma 7 and this repair are replaced by a shorter proof of the same statement, in section 7 of the note and in [EdgePole.lean](../lean/TameBins/EdgePole.lean).

**2. Lemma 8 and Proposition 3: bins that enter a critical arm from outside.** Lemma 8 asks that the bins that meet the group lie in the closed arm, and its step 1 uses $\tau-l\le\tau$. In Proposition 3 the first decoupled unit $x_1$ can be a group, and the whole problem has no knot at $c$ or $c^+$. For an infinite end nothing in the text excludes a bin that starts far outside of $O$, or at $-\infty$, and ends in the group.

*Repair.* Near $c$ the arm has $N\asymp n^{2/3}$. So a stretch of $\log n$ units between $I$ and $c^+$ satisfies the hypotheses of Lemma 6, and Lemma 6 allows every $f$ outside of the stretch. Off an event of probability $n^{-9}$ there is a knot in this stretch. Beyond it the histogram is best on an interval inside of the closed arm. At a pole use finding 1 as well. Say the same in section 11 for the tame cells near the window ends, where "top" has to mean the top of the whole piece $U$ and not of the arm.

**3. Section 12: "`WindowClose` follows in the same way" is true only for `Shape`.** `WindowClose` is stated for every `Density f`. `IsWindow` gives $f\in C^2$ and $f'\ne0$ near the window, but $|f'|$ need not be monotone, and there is no top of an arm. Greedy cells, Lemma 3 and Lemma 4 use that $|f'|$ is monotone.

*Repair.* Use short stretches at the two ends of the window. Lemma 6 needs only $|f'|\ge|f'(a)|$ on $Q$ in the sense of a lower bound for the slope, so it applies there after a change of the unit by a bounded factor. The forced knot next to the window end is `exists_local_cuts`. This is the paragraph "Windows" of the soft note.

**4. Lemma 10, step 3: `unit_tube` is used for a curve whose energy is not bounded.** `unit_tube` compares the number of up-crossings on *all* of $[0,1]$ with the tube mass on all of $[0,1]$, for curves of energy at most 1. The curve $\bar u$ has up to three lines. A line over an interval shorter than $\theta_0|J|$ can have any slope, so the hypothesis fails for $\bar u$, and the theorem gives no count on a part of the interval.

*Repair.* Replace $\bar u$ on the short intervals by a constant, equal to its value at the end of the neighbouring long line. The new curve has an energy that is bounded in probability for fixed $\theta_0$, so a fixed number of parts of $J$ is enough. On a short interval both curves have at most $C\theta_0^{1/6}\sqrt n$ up-crossings in $L^3$: the old one by the envelope, the new one by `poisson_window_cdf`. (The definition `HasEnergyOn` uses differences only, so the starting value of the curve does not matter.) None of this is needed if Theorem B of [flat-rayleigh.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/flat-rayleigh.md) is formalized, which is in progress.

**5. (Q4): the unit of `shape_prob_unif` is not the unit of the cell.** The scale there is $T=n'^{1/3}$ with a natural number $n'$. "$T=\sqrt N$ up to rounding" changes the height unit by a factor $1+O(N^{-3/2})$, and the slope ratio, but `forced_knot` asks for exact constants ($61\Lambda^2$, $5\Lambda^2$, slopes in $[1,\Lambda]$). Also the theorem gives the shape for $R<b/4$ and not for $R=b/4$, and it needs a law that is `Steady` on all of $[0,1]$.

*Repair.* Continue $f$ from $I$ to a density on $[0,1]$. Take the length scale exact. Ask `shape_prob_unif` for a corner of slope $62\Lambda^2$ up to $5\Lambda^2+1$ and for errors $\rho,\frac\gamma2$. Multiply the path by the factor near 1. For $\kappa_0\ge C(K)$ the errors on $|t|\le R$ stay below $\gamma$. Take $R=\frac K4-1$. The intervals in Lemma 5 then have length $\frac K4-3\ge\frac K5$ for $K\ge60$.

### Minor

6. *Section 5, the last cell.* The right guard is a condition on complete cells $R_d$. If the fill ends with an incomplete cell or with a run of steps, there is no bound there before $x_2$. Count this remnant as one more cell of the guard. Its measure is at most $8Kq_d^2$, which is all that (b) uses, and the sum in Lemma 3 (2) uses complete cells only.
7. *Lemma 10, step 3, "a cut has $d=0$".* In a bin with end $k_a$ or $k_b$ and $I\ne0$ this is false. There $d=D\ne0$. The conclusion stands: by step 2 the cost depends on the polygon and on $s_1,s_3$ only, and a cut on $\bar u$ changes neither.
8. *The last case of the Efron and Stein sum.* "The influence is at most $Ce^{-c(d_i^{1/16}+d_j^{1/16})}q_j$" needs a word: the two events (no unit in the first run, none in the second) are not independent. The minimum of the two bounds gives the claim with $\frac c2$.
9. *Lemma 9.* "Decoupled for both samples" is a statement on units outside of the resampled piece. The guards of such a unit can refer to the resampled piece. This is the reason for the truncation, and it is correct, but the text should say that the tail bound of Lemma 3 (1) is used once for each sample.
10. *Lemma 1.* For $L=\infty$ the condition $\theta\ge100$ can hold only extremely close to the end. For $f=e^{-\log^2x}$ it means $x\ge e^{50}$. This is allowed, but the exponents $0.42$ and $0.1$ are not visible for any real $n$.
11. *(9.1) in Lean.* $Y$ is the maximum over all best histograms of a partial count. Its measurability is new, and `efron_stein_blocks` asks for it. `IsWin.measurable` covers the counts of intervals only. The soft note uses such counts only.
12. *Lemma 8 is for attained minimizers.* If $r\downarrow\tau$, the gain in step 1 tends to $0$. So it must be stated for best cores (`Gap.IsBest`) or marked minimizers, and not for near fits. Report B, finding 3, says the same of Lemma 6 of the soft note.
13. *Proposition 3, far guards.* The inequality of Dvoretzky, Kiefer and Wolfowitz can be avoided: divide $W(l,y)$ at the median of $f$, as in section 2 of report A.
14. *Section 12, `CriticalCross.no_bin`.* It can be used, but its hypotheses `low`, `g2`, `g3` are for *all* places $s$, also outside of the arm. `low` holds for large $n$, because $P(0,q)=\Lambda^2/n$ and $P(0,t)$ varies slowly, so $q$ is smaller than every power of $n$. `g3` is a condition on the other side of the pole and needs its own argument. The proof of Lemma 7 with the repair above does not have this problem.

## 2. What I checked

**The points named in the task.**

| Item | Result |
|---|---|
| Lemma 1, all four cases, the list of cases | Correct. $n^{1+0.98\cdot(-1/2)}=n^{0.51}$, $n\cdot n^{-0.2}\cdot n^{-0.5}=n^{0.3}$, $\frac23(1-0.396)=0.403$, $n\cdot n^{-4/5}=n^{1/5}$. In each case the end part next to the core has $N\le C_fn^{0.42}$ and the rest has $N\ge c_fn^{0.1}$ |
| Lemma 2 | Correct. $(1.21/2)^{2/3}=0.715$. The cell has measure at most $5.6KN$. $16^{2/3}=6.35<7$ |
| Lemma 3 (1) | Correct. The bound $u\ge\max(\frac12\sqrt N,\frac{cd}N)\ge cd^{1/3}$, and $d_1\le Cq_0/K$ |
| Lemma 3 (2) | Correct, with an absolute $C_1$. $a_dq_d\le2.75\,a_{d-1}q_{d-1}$ (factor $16^{1/3}$ and not 3), so the coefficient 4 is right. The sum over the bad cells converges as stated |
| Lemma 4, two candidates | Correct, also for $l=s$, and for $g(s)$ very negative |
| Lemma 4, the step with $v$ | Correct. $\frac{h_2}h\int_l^p\varphi=\pm D(p)+\frac{h_1}h\int_p^r\varphi$ is the definition of $D$. So a large mass on the left makes $D$ large, or it is harmless. This holds for poles, spikes and holes on the left, and for $l=-\infty$ |
| Lemma 5 | Correct, and stronger than what (Q1) of the soft note gives: `forced_knot` allows left and right counts at both ends of the chain. So the knot is common to *all* best histograms, and finding 1 of report A does not arise here |
| Lemma 6 | Correct for every $f$ outside of $Q$. $\Gamma\ge\frac{H^3}{128}$ |
| Tops, $\beta'$, the count of cells in item 5 of section 10 | Correct. $f(t/2)/f(t)\to2^L<2$ for poles that are not critical |
| Lemma 7 in a gap | Correct |
| Lemma 8 | Correct: (8.1), $K_0$, both steps, both kinds of ends, $r=\infty$. Sum in step 2: $7K_0+5\frac14<G-1=8K_0+2B+7$ |
| Proposition 1 | Correct. The constant depends on $K$, $\kappa_0$, $p_K$, $p(K,\kappa_0)$ and the envelope constant, all absolute. Everything that depends on $f$ (number of arms, pieces that are not cells, influence from one arm on another) goes into $C_f\sup q^2=o(n)$. This uses (3.2) |
| Resampling one cell | Correct. Two doubly decoupled units on the two sides of the cell give the same two knots for both samples. The data beyond them agree, and the maximum in (9.1) splits there. So only cells between them count |
| Lemma 10, $5\iota$ | Correct, with a margin: $2+(1+\sqrt2)=4.42$, and $2\iota$ is the largest value I found |
| Lemma 10, steps 0 and 1 | Correct, also for unbounded bins and for $J$ at the end of $D$ |
| Section 11 | Correct with finding 1. The density of the data outside of the windows given $N=n$ is at most $Cc_1^{-1/2}$. The variance of $Z$ transfers because the *mean square around the Poisson mean* transfers. $T''$ costs $\sqrt n\cdot n^2(e^{-n^c}+n^{-9})$ |
| `RestSmallFor` from Corollary 2 | Correct. The windows are chosen before $n$ and carry all but $\varepsilon$. $C_f$ depends on `slopeMass f` only. The case without windows is Lemma 10 at fixed $n$ |
| Counterexample to the first `ArmSmall` | Correct. A cut at a point gains if and only if $0<H_1-H_2<2(\mu_1-\mu_2)$. So a bin of height $H$ and mean $\bar f$ grows as long as $\lvert H-\bar f\rvert>\lvert f-\bar f\rvert$. Report A has a complete proof for $O=U$ |
| Proposition 3 | Correct with finding 2 |

**The new interface.** `SmallArm` in `RestInterface.lean` now has the form of section 12, with $E$ inside of `Close`. It is what Proposition 3 proves.

**Quoted Lean theorems, read as statements.** `forced_knot`, `forced_knot_anti`: the hypotheses fit with $\Lambda=2$ (slope $244$, height $20$, $\rho+\gamma\le1/44000$, every $R$). `shape_prob_unif`: see finding 5. `unit_tube`: see finding 4. `efron_stein` and `efron_stein_blocks`: finitely many disjoint measurable blocks, a square integrable statistic that is measurable for the data in the blocks. All satisfied, with finding 11. `envelope_at`: for a positive Lipschitz density on $[0,1]$ and intervals of at least $b/T$. It does not give (4.1) for arbitrary first and last knots. `EnvelopeInterface.lean`, in progress, has the right form, but cells and flat pieces still need the affine map to $[0,1]$. `transfer_window`: fits.

**Numerical checks** (scripts `a.py`, `b.py`, `c.py`, under a minute each). They prove nothing.

| Check | Instances | Claimed | Seen |
|---|---:|---|---|
| Lemma 10, distance divided by $\iota$, over all $h_i$, $I_a$, $I_b$, $v_1$, $v_2$ that pass the three removals | 400,000 | $\le5$ | 1.997 |
| `RowSumGoal`, five shapes of $q$ with 20,000 cells, 300 random ones, a greedy one, 4 choices of $K,b,\eta$ | 1,224 | bounded | $C_1\le1.6$ |
| Lemma 4, $\max D(p_i)/\Phi_s$, with random spikes and holes on the left | up to 20,000 | $\ge0.125$ | 0.169 |
| Lemma 4, the bound for $\frac{h_2}hv$ | the same | $\le1$ | no violation |
| Lemma 6, $\Gamma/H^3$ | up to 100,000 | $\ge0.00781$ | 0.00784 |
| Lemma 6, bias against noise with $H^3\ge3000\Lambda$, $N\ge2000\Lambda^2$ | the same | $>1$ | 19.8 |
| Lemma 7 with the repair, any two ends | 200,000 | $>1$ | 231 |
| Lemma 8, exact programme with 90 digits, $F=\lambda/t$, $\lambda=0.3$ and $1$, constants $G$, $A$ as in the note, neighbours random or as many as (8.2) allows, $r$ finite or infinite | 191 | knot at $\tau$ | 191 of 191 |
| The same with $G=2$ and a short empty part behind $\tau$, $\lambda=1$ | 105 | none | 84 of 105 (102 of 102 for $\lambda=0.3$) |
| Lemma 1, exponents for nine densities, $n$ from $10^8$ to $10^{24}$ | 36 | $0.42$, $0.1$ | the two parts meet at exponents between $0.13$ and $0.50$, and the largest ones fall with $n$ ($0.50$ to $0.41$ for a logarithmic pole) |

The second line for Lemma 8 shows that the test can fail when the constants are too small.

## 3. What I did not check

* The proofs of the quoted results: [V, Lemma 1] and [V, section 2], (Q7), and the Lean proofs. I built nothing, and I did not compile the Lean fragments of the note.
* The numbers in the table of section 13 of the note. I repeated only the checks above.
* The estimates of lines in section 14, except for the comparison below.
* Theorem B of flat-rayleigh.md.
* In the soft note I read sections 1 to 7 once, and checked Lemma 2, Lemma 3, Lemma 5, section 5 and the row argument. For the rest I rely on reports A and B. Report B was open in its section on fixed $n$.

## 4. Which route

**The two proofs.** This note treats all arms with one row and one inequality of Efron and Stein. The price is a grid of cells in changing units, guards over many scales, end parts $E$ with exponents, and a new statistic $Y$. The soft note adds $L^2$ norms where they converge. That needs none of these. Only at critical ends does the sum diverge, and only there a row is needed. At a critical end $\theta$ is near 1, so $f$ and $f'$ change by bounded factors in a dyadic shell. The shells are the cells, and Lemma 1, Lemma 2 and Lemma 3 of this note have nothing to do.

**Recommendation: four blocks.**

1. **Ends that are not critical: Theorem A of the soft note**, with $O=U$, $Y=\sum X_i$, and Lemma 3 for exactly $n$ observations (report A, section 2). `NoLongBin` in `LongInterface.lean` is already this lemma. It is better than Lemma 4 and Lemma 6 here: any density outside, no condition $H^3\ge C\log n$, $|f'|$ need not be monotone, and a fixed gain.
2. **Critical ends: section 6 of the soft note, first part**, that is Lemma 2, Lemma 4 and the row of shells, with the repair of the shared knot in report B. Two parts come from here:
   * *Sparse blocks: Lemma 8.* It is correct in that setting with $K_0=\lambda_0$ and $M=G+1+\lambda_0\ln A$. Event: exactly one observation in the block, at a mass between $G$ and $G+1$ from its start. Lemma 6 of the soft note is also correct. Lemma 8 makes two exchanges of finitely many bins and moves no knot by a small amount, and its right guard starts at $x_2$, so it is independent of the pattern. The patterns `isolate` and `exchange` in `ProfileBlockKnot.lean` are the same comparisons.
   * *Bins over the pole: Lemma 7, with the repair of finding 1.* It replaces the Claim with $V_*=n^{2/5}$ and its two cases. The place is $r_*=2q$, with $V(r_*)\le C\log^2n$.
3. **Interface and fixed $n$: `SmallArm` as repaired in section 12, with `close_of_arm`.** So section 11 of this note (gaps, defect at the window ends, transfer for the whole statistic) is not needed. The files `RestGaps`, `RestInside`, `RestCuts`, `RestFixed`, `RestMain` do that work, and the arms do not have to be independent of each other.
4. **Windows and flat intervals.** `WindowClose` by the paragraph "Windows" of the soft note (it covers every density, finding 3). `FlatClose` by Theorem B of flat-rayleigh.md. Drop Lemma 10.

**A simplification for block 2.** Do not use the count of the whole arm. `winLo` and `winHi` are for compact intervals with bounded $f$. Let the arm end at a place $a_n$: at a pole $a_n=2q$, at an infinite end the place with one expected observation beyond it. Let $Y$ be `winLo` or `winHi` on the interval between $a_n$ and the outer end $c$. It is a function of the data in $O=\bar U$, and $f$ is bounded there. The variance bound is the row argument for a finite row of cells, so there is no last run with infinitely many shells. For the comparison with a best histogram on the whole line: near $c$ take the shared knot from `NoLongBin` and `exists_local_cuts`. Beyond $a_n$ there are $O(\log^2n)$ expected observations. Between them the two histograms agree after the first good site next to $a_n$, up to $\sum_je^{-c\sqrt j}a_j=o(\sqrt n)$. Then no histogram problem on an unbounded interval or with a pole has to be defined, and `gapLo`, `gapHi` are not needed. (This paragraph is mine and nobody has checked it. Report B, finding 9, announces a choice of the same kind.)

**Size.** Guesses in lines, before the usual factor of 1.2 to 2.1.

| Part | Mixture | This note alone |
|---|---:|---:|
| Interfaces, assembly, fixed $n$ | 100 to 200 (rest is there) | 400 to 1,300 |
| Ends that are not critical | 2,500 to 4,000 | 3,000 to 3,800 for all arms: files 3, 4, 5, 6, 9, 11 without the parts for critical ends |
| Critical ends | 1,700 to 2,700 | 1,700: files 7, 8, 10 |
| Windows | 200 to 300 | 300 |
| Flat intervals | in progress | 900, or in progress |
| **Without flat intervals** | **4,500 to 7,200** | **5,400 to 7,100** |

The totals are close. The mixture is still the better choice, for three reasons. The part for ends that are not critical stands alone and gives the normal limit for the named densities first. Its two hard inputs (`NoLongBin`, `EnvelopeAny`) are being written. And the riskiest parts of this note (Lemma 3 over many scales, row bookkeeping for many arms with two samples, transport of the shape event to every cell, measurability of (9.1)) do not occur.

**What only this note has.**

* A bound $\operatorname{Var}Y\le C\,nP$ with an absolute constant for *every* arm, without the term $n\Lambda(U)^2$. Not needed for the normal limit.
* Lemma 4 with the mass step, the only cut near a point with any density on one side and no logarithm.
* A knot that is common to *all* best histograms in the dense part (Lemma 5).
* Lemma 7. Lemma 10 with $5\iota$. The defect at the window ends and the gap form.
* The false first interface, its repair, and Proposition 3.

**What only the soft note has.**

* The sum of norms (Theorem A), Lemma 3 with probability $Ce^{-cH^3}$, and Lemma 5.
* Lemma 2: Efron and Stein with cuts for the same data. Two samples are never compared, and only counts of intervals occur.
* Lemma 4 for monotone $f$ without units outside of the stretch.
* `WindowClose` for all densities, and simulations for one inequality for all monotone densities.

**When to come back to this note.** If the transfer in block 2 fails, sections 5 to 9 here are a complete second proof for critical ends, with Proposition 3 for fixed $n$. Lemma 3 (2) should then be proved first, as the statement `RowSumGoal` on two sequences. I checked that this statement follows from the proof in the note.
