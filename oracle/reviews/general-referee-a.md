# Referee report A on general densities

Scope: sections 1 to 4 and 7 of [general-densities.md](../notes/general-densities.md), that is the identities, Theorem 1 with its consequences, and Proposition 4.
Sections 5, 6 and 8 (upper bounds, Borel) are not covered. Read against the [draft](../note/count-growth.tex) and its [audit](../note/count-audit.tex).

## Verdicts

| Part | Verdict |
|---|---|
| Section 2, identities (1), (2), locality | Correct |
| Theorem 1(a), including $c_Jn^{-3}$ and restricted knots | Correct |
| Theorem 1(b) | **Correct after repair of issue 1** (definition of $J'$, one line) |
| Consequences: piecewise densities, $I(f)=\infty$ | Correct (given issue 1) |
| Proposition 4 | Correct |
| Bounded support remark after it | Correct as a sketch |
| "Conjecture 1 is false as stated" | True of the old wording only (issue 2) |

No fatal error. One gap in the text, with an immediate repair.

## Issues

**1. Section 4, choice of $J'$. Severity: gap, easy repair.**
$J'$ is not redefined in (b). The only definition is section 3's, the middle half of $J$. There $J$ was first divided so that $f$ and $f'$ are constant up to a factor two, so $I_{J'}\ge cI_J$.
In (b) no such division is made, and the proof as written gives only $c\,n^{2/3}I_{J'}(f)$. This can be zero while $I_J(f)>0$: take $f$ strictly increasing with $f'=0$ almost everywhere on the middle half and slope one on the outer quarters.

*Repair.* Let $J'$ be $J$ shortened at each end by a small $\epsilon$, with $I_{J'}\ge\frac12I_J$. This is possible since $I_J<\infty$ (Hölder). Require $h_0<\epsilon$.
Nothing else in section 4 uses the middle half: step 1(b) works in the $h_0$-neighbourhood of $x_0\in G$, which must lie in $J$, and this now holds.

**2. Section 1, after Proposition 4. Severity: minor (stale reference, but with content).**
The conjecture in [count-law.md](../notes/count-law.md) now assumes a bounded interval, $\inf f>0$, smooth $f$, $f'\ne0$ almost everywhere. Proposition 4 lives on $[0,\infty)$ and refutes only the earlier version.
The bounded support example does bear on the present wording. With tiny nonzero slopes on its plateaus it has $\inf f>0$, $f'\neq0$ a.e., $I(f)<\infty$ and is smooth in the open interval, but $m^-\gg n^{2/3}$.
So the conjecture must say smooth **up to the endpoints**, or of bounded variation.

**3. Section 3, reflection. Severity: minor.**
Reflection turns $[l,r)$ into $(l,r]$, which matters when a knot is an observation. The argument survives: replace left by right limits at knots. Crossing observations have margin $\beta$ on both sides, so they are not knots under either convention, and
the new knot is never an observation. One sentence should say this. Equivalently, for $f'<0$ split just to the *left* of the *first* zero.

**4. Section 3, step 1, unbounded bins. Severity: minor.**
(2) has no meaning if $r=\infty$ or $l=-\infty$. Such a bin is empty, its outer part keeps height zero, and the change there is zero. If the bin contains $K$ then $|P_n-F|(K)=F(K)$, so the DKW event already excludes it.

**5. Section 1, finiteness of $L_*$ for $f\notin L^2$. Severity: minor.**
Theorem 1(a) is vacuous if $L_*=-\infty$, and then $m^\pm$ are undefined. This has probability zero, and should be said. Each occupied bin contains some $X_i$, so its cost is at least $-2p\,\mathcal Mf(X_i)$, with $p$ its empirical mass and $\mathcal M$ the
uncentred maximal function. $\mathcal Mf<\infty$ almost everywhere, hence $L_*\ge-2\max_i\mathcal Mf(X_i)>-\infty$ almost surely.
All comparisons in the proofs use differences of $L$ on bounded intervals, which need only $f\in L^1$.

**6. Section 3, step 3. Severity: minor (wording).** "Let $x$ be its midpoint" must mean the midpoint of the **buffer**, not of the bin (nearest allowed knot if restricted). Only then is $|Z(x)|\le B_0$ known.

**7. Section 3, step 5. Severity: minor.** $b\ge\beta/(8nf_0)$ and "no jump intervenes" use $\kappa'\le\beta/4$ and $2\kappa'<1$. Both hold for large $n$ since $\kappa'=O(1/n)$. The letter $\beta$ also denotes the right end of $J$ in step 1.

**8. Section 7, $H^1$. Severity: minor.** Only $\int_{B_j}|f'|^2$ is bounded. Also require $|f'|\le C\eta2^{-4j}/|A_j|$ on $A_j$, which contributes a summable amount. A construction meeting everything at once: $-f'$ is a sum of smooth bumps
supported in the $B_j$ plus a positive smooth function with the small prescribed integrals. "In $H^1$" means on $(0,\infty)$, since $f$ jumps at $0$ as a function on $\mathbb R$.

**9. Section 7, simulation. Severity: minor.** The table uses 5000 levels. For $a=1.1$ these carry only 60% of the full mass, and the truncation flattens the ratio. The expected number of occupied plateaus over $n^{2/3}$ is 2.85, 3.31, 3.74, 3.97 at the four sizes
with 5000 levels and then falls (3.28 at $n=30{,}000$). With $10^6$ levels it is 3.34, 4.18, 5.28, 6.47. State the truncation as a limitation. My own run with 900 levels shows no growth of the ratio, for this reason.

## The questions put to me

**No global assumption.** Holds. In step 1 the change outside $K$ is at most $\Delta(B')^2/|B'|$ with $|B'|\ge\delta/2$, whatever $f$ is there. Later steps compare only between two knots in $J$. Attainment is never used in (a), and only near-minimizers in (b).

**Long bins.** $K$ has length at least $\delta/2$ in each case, including bins that stick out at both ends. The saving is at least $g_0^2|K|^3(1/12-1/(3k^2))\ge g_0^2|K|^3/16$ for $k\ge4$. The loss is $O_P(1/n)$. This constant depends on $J$ but enters only through "$n$ large", never through $c_*$.

**$c_*$ absolute.** Holds. In the units (3) every inequality has numerical constants, so $B_0,B_1,L_0,d,\rho,\gamma,\beta$ and the block frequency are absolute. $J$ enters through $n\ge n_J$, $c_J\asymp\min g_0^2/f_0^3$ and $D_J\asymp\max f_0^3/g_0$.

**Chord with varying $f'$.** $D=ab(\mu_b-\mu_a)/w$ and $cw/2\le\mu_b-\mu_a\le Cw/2$. I rederived the crossing, buffer and energy steps with this. The condition $L_0\ge128$, $L_0^2\ge32(2B_0+B_1)$ gives $|\zeta|\le D/2$ as claimed.

**Tolerance and restricted knots.** The allowed window has length $\kappa'/(nH_0)\ge g_0\beta^2/(1024\,n^2f_0^3)$ and the gain is at least $g_0^2\beta^3/(2048\,n^3f_0^3)$, so $c_Jn^{-3}$ and mesh $1/(D_Jn^2)$ are right.
The good event depends on the sample only. So the statement holds simultaneously for all admissible knot sets, even data-dependent ones.

**Uniformity.** After the good event is fixed, everything is deterministic in $H$. The crossing lemma has the required order (one event, then all $u$). Conditioning on $N=n$ costs $O(\sqrt n)$ against $o(n^{-1/2})$. Selecting blocks by $G$ is deterministic.

**Limit in (b).** Sound. For a fixed sample two crossing observations lie in one bin of $H_\tau$ along a subsequence with constant contents and converging knots. The width stays positive since the bin contains two distinct points, so heights converge.
The margins survive and give a last upward zero $x_0'$ strictly inside. $D(x_0')>0$ because $f$ is strictly increasing on the limiting bin, which lies in $J$. A fixed non-observation $x>x_0'$ close by has positive gain in the limit, hence a gain bounded below for $H_\tau$. This contradicts $L(H_\tau)\to L_*$.
Steps 1, 3 and 4 hold for small $\tau$, at fixed $n$.

**Rest of (b).** The classes exhaust $\{f'>0\}$ up to a null set as $h_0\downarrow0$, since $f$ is differentiable almost everywhere. In step 3 $C$ is absolute (buffer against block length), so $\eta$ can be chosen absolute.

**Infinite $I(f)$.** Correct. The set $\{f>0,f'\ne0\}$ is open in each $C^1$ piece, so finitely many compact $J$ reach any finite part of $I(f)$. At most (number of $J$) minus one bins could be counted twice, and the proof's buffer knots exclude even that.

**Proposition 4.** All listed properties are compatible (issue 8). By Hölder the sums for $I(f)$ are of order $\sum2^{-j}$ and $\sum2^{-4j/3}$. In the cut:

- old bias on $[c_1,c_3)$ at least $c4^{-i}|A_i|$, since $|A_{i+1}|\ge2^{1-a}|A_i|$. New bias is a fraction $O(\eta)$ of it, uniformly in $i$, because $i^a4^{-i}$ is bounded;
- each of the four noise terms is at most $C2^{-i}\log n$ with $C$ independent of $K$. The $\log^2n$ part is absorbed by $np_i\ge K\log n$, which holds for both $i$ and $i+1\le J$;
- the gain is therefore at least $(cK-C)2^{-i}\log n$. For fixed $n$ its minimum over $i\le J$ is positive, which suffices for $m^-$.

If one bin held observations of $A_{3q}$ and $A_{3q+3}$ it would contain $A_{3q+1}$ and $A_{3q+2}$, with $3q+1<J$. So the count is at least $\lfloor J/3\rfloor$, and $1/a>2/3$.

## Numerical checks

Independent scripts, not reusing the author's.

| Check | Result |
|---|---|
| (1) on 20,000 random bins, quadratic densities, some knots at observations | error below $3\cdot10^{-15}$ |
| (2), and $cab/2\le D\le Cab/2$ | no violation |
| Step 3, random $A_1,A_2\ge L_0$ | $\lvert\zeta\rvert\le D/2$ with factor 6.7 to spare |
| Step 5, 9,004 crossing pairs, curved density | no intervening jump, gain at least 3.0 times the claimed bound |
| $f\notin L^2$ ($x^{-0.6}$ left of $J=[\frac12,1]$, $2.4x^2$ on $J$), shortest path over a mesh $1/(Dn^2)$ in $J$ | bins in $J$ over $I_Jn^{2/3}$: 0.98, 1.00, 0.77, 0.91 at $n=50,100,200,400$ ($D=4,4,4,1$; 5 to 20 samples; relative SE 6 to 12%) |
| Proposition 4, new bias over saved bias at $\eta=0.05$ | at most 0.18 for every $i$ and $a=1.1,1.25,1.4$ |
| Proposition 4, 900 levels, $n\le3000$ | two plateaus were merged only when the smaller-index one had $np_j<\log n$ |

The simulations are consistent with the theorems. They do not test the asymptotic constants.

## Verified and taken on trust

- **Verified by hand:** all of sections 2, 3, 4 and 7, the consequences, the changes of unit, the order of constants, and the relative deviation bound used in section 7 (quantile grid and Bernstein).
- **On trust:** the tube and crossing lemmas of the draft. I checked their statements, hypotheses and normalization (jump $N_0^{-1/2}$, and $(N_0d)^{-1/2}$ after rescaling), and read the audit, but did not rederive their proofs. DKW is standard.
- **Not examined:** Theorems 2, 3 and 5 and the corollary.

## Summary

Theorem 1(a) and Proposition 4 are correct. Theorem 1(b) is correct once $J'$ is defined as $J$ slightly shortened, instead of its middle half. The consequences for piecewise densities and for $I(f)=\infty$ follow. All other points are wording or small omissions.
The sentence on conjecture 1 should be updated: the present conjecture is touched only by the bounded support example, and needs smoothness up to the endpoints.

## Second pass

Recheck of the repaired text, sections 1 to 4 and 7 only. New arguments rederived by hand, no new computations. No fatal error and no gap. Three wording points remain.

| Item | Verdict |
|---|---|
| New $J'$ in Theorem 1(b) | **Correct.** Issue 1 is closed |
| Consequence of Theorem 1 under (M) | **Correct**, with two sentences to add (R1, R2) |
| $L_*>-\infty$ | **Correct**, and stronger than my suggestion |
| Remarks around Proposition 4 | **Correct**, one clause to add (R3) |
| Other repairs (issues 3, 4, 6 to 9) | Correct |

**$J'$.** $I_J<\infty$ by Hölder because $f$ is monotone and finite on the compact $J$. So $\epsilon$ exists, and $h_0<\epsilon$ keeps the $h_0$-neighbourhoods in $J$. This is all that steps 1 to 5 use. Step 6 gives $c\,n^{2/3}I_{J'}\ge\frac c2n^{2/3}I_J$.

**(M).** The set $U$ of points with a neighbourhood of strict monotonicity is open and carries all of $I(f)$. By monotone convergence finitely many disjoint compact $J\subset U$ reach half of $\min(I(f),M)$.
Infinitely many pieces are harmless: only finitely many $J$, fixed before $n\to\infty$, are used. (S) implies (M), since $f'(x)\ne0$ and continuity of $f'$ give a sign near $x$. The two sufficient conditions stated for (M) and (S) are right.

- **R1, minor.** Theorem 1(b) needs strict monotonicity on all of $J$, while (M) gives it only locally. Add: a function that is strictly monotone near every point of an interval is strictly monotone on it, because the directions agree on overlaps.
- **R2, minor.** (b) is stated for the total counts $m^\pm$, but adding over several $J$ needs the count **in $J$** for the same $H$. The proof gives this: on the good event there is $\tau_0>0$, depending on the sample, such that every $H$ with $L(H)<L_*+\tau_0$ has at least $c_*I_Jn^{2/3}$ occupied bins meeting $J$.
  State (b) in this form. The minimum of the sum is then at least the sum of the minima.

**$L_*$.** The contribution $\frac c{nh}(\frac cn-2p)$ is right. It is negative only if $p>c/(2n)\ge1/(2n)$, and absolute continuity of the integral gives $h\ge h_0(f,n)$ uniformly in position. Then it is at least $-2p/h_0$, and $\sum p\le1$. This holds for **every** sample, so it replaces the almost sure argument in my issue 5.

**Proposition 4.** The added bound on $A_j$ gives $\int_{A_j}|f'|^2\le C\eta^22^{-8j}/|A_j|$, so $f\in H^1(0,\infty)$, and the bump construction meets all requirements. The remark on the earlier and present conjecture is now accurate.
The claim that $\sum w^{2/3}<\infty$ cannot be dropped for $f'=0$ a.e. is right: with constant plateaus and jumps the same cut works, with $c_2$ at the jump. The stated limitation of the simulation is right.

- **R3, minor.** For the bounded-support example to bear on the present conjecture it needs $f'\ne0$ almost everywhere. Add "with tiny nonzero slopes on the plateaus". The proof is unchanged.

Sections 5, 6, 8 and 9 were not examined.
