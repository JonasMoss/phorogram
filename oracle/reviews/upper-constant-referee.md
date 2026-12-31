# Review of the upper bound $C<0.238192$: sections 3m, 3n and the sharper noise bound

Written by an AI agent acting as referee. No human has read it. Commit reviewed: `2753090c`.

**Verdict.** The bound $C<0.238192$ may be stated as **Computer-assisted**, with the status line saying that AI agents reviewed the proof and the certificate and that no human has. I found no error in sections 3m and 3n of [the Brownian note](../notes/brownian-constant.md#3m-following-one-chain-of-hull-contacts), in the sharper noise bound of section 3b, or in the code that implements them. All five production meshes were replayed and gave savings above the stated floors. The two items left open by the [earlier partial review](histogram-constants.md#partial-review-of-the-upper-bound), the rounding audit and the replay, are now done, within the limits listed at the end. The repairs below are to wording and stale status lines, none to a number.

| Statement | Verdict |
|---|---|
| Section 3b, sharper noise: $q<0.219164$ | correct |
| Section 3m, density (27) | correct |
| Section 3m, stopping rule and credit (28) | correct |
| Section 3m, area tilt (29) and its use on the final pair | correct; one sentence missing (finding 2) |
| Section 3m, averaging over ordered curvatures and lengths, power tilt | correct |
| Section 3m, moment formulas and tables | correct |
| Section 3m, binary64 allowances and accumulation | correct on hardware with true binary64 arithmetic (finding 3) |
| Section 3m, five depth savings, sum above $0.07756361$ | correct, reproduced |
| Section 3n, comparison (30), Hermite remainder, secants: $b<0.06221025$ | correct, reproduced |
| $C\le 2667748743/11200000000<0.238192$ | correct as computer-assisted |

## Findings

**1. Stale status lines (wording).** Once this report is accepted, change these in one commit: the paragraphs in sections [3b](../notes/brownian-constant.md#3b-the-cost-between-successive-contacts), 3m and [3n](../notes/brownian-constant.md#3n-an-upper-estimate-for-the-long-gaps) that call the replay or audit open, "Upper bound to check" in [the README](../sim/constc/README.md), and "partial numerical review" in [the oracle loss entry](../entries/oracle-loss.md).

**2. The constant $c$ in the area tilt (section 3m, "For the current test subtract").** The proof fixes $c=\frac{3}{64}\sum D^{3/2}$ at the true lengths, and says that $a,b$ may be decreased "apart from $c$". The code evaluates $c$ at the lower lengths. This is valid for a different reason, which the text should give: the law keeps the true $c$, and the bound $wv^2/(1+wv)$ on the reduction increases with $w$, so it may be evaluated at a smaller $w$. Repair: add that sentence.

**3. Arithmetic model (`chain.cpp`, minor).** The error budget needs each operation rounded once to binary64. The code checks the format, the rounding mode and the absence of `-ffast-math`, and the driver turns off contraction. It does not exclude extended intermediate precision, as on 32-bit x87. Repair: add `static_assert(FLT_EVAL_METHOD == 0)` with `<cfloat>`. The 64-bit x86 build used here is not affected.

**4. The margin is thin.** The final fraction is $1.5\cdot10^{-7}$ below $0.238192$, and the five savings exceed the sum of their floors by only $2.4\cdot10^{-8}$. Nothing is wrong, but a later correction of any input by $2\cdot10^{-7}$ would change the last digit. A text that needs only a round number should say $C<0.2382$.

## What I rederived

**Density (27).** On a parent of length $d$, scaling (13) gives $d^{3/2}\,du\,dz/(2\sqrt{2\pi u(1-u)})$. With child lengths $a,b$ this is $d^{3/2}/\sqrt{ab}$. The first factor cancels $t^{-3/2}$, and later parents leave $d_i$. The linear tilt moves from the old to the new curvature, and the energies telescope to $\sum(z_i^2-z_{i-1}^2)d_i^3/24$.

**Rule (28).** Each test uses only what its own stage has revealed, so the expected signed saving of the stopped rule is the sum of the credits. Negative realized savings are allowed because the final cost is compared with the undivided chord.

**Tilt (29).** An exponential of mean one, centered, and a standardized log-concave density differ with at most three sign changes, and three equal moments force all of them. This gives third centered moment at most $2\sigma^3$, and (29) follows by integration. The two successive tilts telescope to $(a+b)v^2/(1+(a+b)v)$ exactly. The two-copy argument for the decreasing variance is sound: the linear tilt sees only the half sum, and the signs of the half difference form a free chain with zero ends. On the final pair, $M\ge su$ holds for both legs. The floor $3/8$ gives $S_*\ge 8c$, which is what the comparison with $g(S_*)$ needs.

**Cell averages.** I checked the following against the code line by line.

* The credit on a cell is at least $\mathcal E R\,(h^3-\mathbb E_R B_j)$, by convexity of the positive part.
* The covariance allowance holds with rank dependence, since the cumulative coefficients are nonnegative and sum to $Q_{I_1}$. The two integrals are $t^5/120$ and $(4+t)t^6/1152$.
* In the length rule with $r=2$, the length of another piece has exponent at most two on each side, so fourth power means suffice.
* Only kernel terms joining opposite sides of a piece can lower $A$ as its length grows. This gives the stated bound on the logarithmic derivative, and the power tilt dominates the law $R$.
* The moment formulas for $F_0$, $L$, $R_0$ and the four pair integrals are right.

**Comparison (30).** The term $\frac12T\eta\|d\|^2$ cancels against the difference of $x^2$ and $y^2$. Prékopa–Leindler followed by Jensen has the stated direction. I rederived the resolvent expansion, all seven basis functions, their second derivatives and the odd signs in [`longgap.py`](../sim/constc/longgap.py). The remainder after degree six is positive semidefinite, and $\|M\|<2\eta$ is asserted at every knot. The function $t^4/(1+t/4)$ is concave in $t^4$, since its derivative there is $(1+3t/16)/(1+t/4)^2$, which decreases. So the secants are upper bounds.

**Sharper noise.** The order of the tilts matters and is right: even part, then the Green form, then $D^2$. The odd norm $1/(4\pi^2)$, the factor $3z/2$ and the reflected subtraction agree with `variance_bound` in [`excursion.py`](../sim/constc/excursion.py). The subtracted terms use the larger frequency and the others the smaller one, as needed.

## Rounding and accumulation

Table entries are rounded outwards in Arb to integers below $2^{53}$, and conversion is exact. Lengths are multiples of $2^{-20}$, so their sums and the frequency test are exact. The operation counts in the note are generous. In the exponential, the $2^{26}$-th power has log error below $2^{-25}$, and the inputs add less than $2^{-25}$, against a guard of $2^{-22}$. The final factor $1-2^{-22}$ covers summation and the volume factors. A NaN cannot pass, because the final range test would abort.

As an empirical test I rebuilt the integrator in 80-bit arithmetic and with rounding forced down or up. The guard is $2.4\cdot10^{-7}$ relative.

| Depth | Raw total, default build | Saving | Floor | Relative change, at most |
|---:|---:|---:|---:|---:|
| 1 | 1689814303409 | 0.0557610963 | 0.05576109 | $1.3\cdot10^{-8}$ |
| 2 | 1276145561974 | 0.0167997416 | 0.01679974 | $1.2\cdot10^{-8}$ |
| 3 | 1567669570360 | 0.0041165840 | 0.00411658 | $1.1\cdot10^{-8}$ |
| 4 | 1500185974999 | 0.0007857920 | 0.00078579 | $0.8\cdot10^{-8}$ (upward not run) |
| 5 | 961117866667 | 0.0001004197 | 0.00010041 | $1.0\cdot10^{-8}$ |

## Runs

* The complete [`verify.py`](../sim/constc/verify.py) passed in 588 s, with GCC 13.3, Node 22 and python-flint 0.9.0. The stages of the upper bound gave $b\le0.0622102415$ and $q\le0.2191639474$.
* `test_chain.py` (9 tests), `test_longgap.py` (2) and `test_verify.py` (10) passed.

**Simulation.** The next checks use my own code and ordinary floating point. They support the result and prove nothing.

* **Whole construction.** I sampled excursions, weighted them by (1) and split them at simulated contacts. With 512 steps the total mass was $1.0008\pm0.0008$, $b=0.0623\pm0.0002$ and $q=0.2193\pm0.0002$. The savings by depth on finer grids were $0.0579,\,0.0171,\,0.0042,\,0.0008,\,0.0002$, above or within sampling error of the certified ones.
* **Density (27).** Direct sampling of (27) on lengths up to 4, with a simple admissible rule, gave $0.0572(3),\,0.0173(2),\,0.0045(1),\,0.00102(5),\,0.00017(1)$. Its expected numbers of nodes with $z_j\le2$ agree with the split paths as the grid is refined. A first version that took minima only at grid points gave about $0.0107$ to $0.0135$ at depth two. That was a slow grid effect. Sampling the minimum inside each step removed it.
* **Single cells.** On 300 random production cells per depth, 1,500 in all, I compared the credit computed by `chain.cpp` with a simulation of the signed saving on that cell. No credit exceeded the simulated value by more than 0.12 standard errors. The mean ratios were $0.86,\,0.83,\,0.71,\,0.63,\,0.50$.
* **Weights and noise.** At seven durations from $0.5$ to $5$, the simulated $f(t)$ lay below (30), and above (4) at the six durations up to $4$ where (4) applies. The simulated $\mathbb E(D^2\mid t)$ lay below the sharper bound at those six durations.

## Dependencies

| Input | Status |
|---|---|
| Section 3a: persistence estimate, finiteness | Paper, reviewed by AI agents |
| Section 3b: gap law (1), (2), basic certificate, lower estimate (4) | Computer-assisted, reviewed by AI agents. I used it, and tested (1) by simulation only |
| Section 3b: Airy bound (5) for long gaps | Reviewed by AI agents. Uses the area transform in [the excursion note](../notes/parabolic-excursions.md). I did not recheck it |
| Section 3d: finite approximation (12), minimum law (13) | Reviewed by AI agents for the quartic barrier. Section 3m uses it for a parabola. The proof carries over, since the ratio still diverges at both ends |
| Brascamp–Lieb, FKG, Prékopa–Leindler | Standard theorems |
| python-flint and Arb, GCC, OpenMP | Trusted software |

None of this is in Lean.

## Not checked

* Sections 3a, 3d and 3e beyond what is used above, and the statistical bound of section 3l. The bound $C<0.238192$ does not use the numbers of sections 3d, 3e or 3l.
* The lower bounds and both bounds on $c$, except that their certificates passed in the full run.
* The correctness of Arb and the compiler. I used one compiler and one machine, and did not run the sanitizers.
* The rounding budget was checked by hand counting and the variant builds, not by a formal error analysis of every expression.
