# Referee report on `split-constants.md`

*Written by an AI agent (Claude), not the author of the note. No human has checked it.* I read [split-constants.md](../notes/split-constants.md) and the programs in [sim/splitconst](../sim/splitconst/README.md), and looked for an error in every step. The limit theorem (`empirical_profile`, `empirical_dense_limit`) is taken as given.

## 1. Verdict

| Statement | Verdict |
|---|---|
| Formula (1), normalization of $g$ | correct, agrees with the Lean definitions |
| Proposition 1, (2) and (3) | correct. The gain should be a supremum (point 5) |
| "Long intervals are always cut" | wrong as worded, harmless (point 5) |
| Proposition 2 | correct in both cases |
| Table for one fraction | confirmed, except the last digit at $p=0.05$ (point 4) |
| Theorem 3 | **correct**. Confirmed in exact integer arithmetic, without the FFT |
| Profile for $p=(3-\sqrt5)/2$ | **wrong numbers**: $[0.7406,0.7423]$ should be $[0.7413,0.7417]$ (point 1) |
| Corollary 4 | correct for the stated $f$ |
| "The halving oracle has a risk that oscillates forever" | **false for general $f$**. A counterexample is below (point 2) |
| Section 4, values and ranges | supported. 40–60 and five fractions confirmed with my own code |
| Comparison with small samples | the explanation is right, but the worst case is left out (point 3) |

No error touches Theorem 3, Corollary 4 or the main table.

## 2. Findings

### Errors

**1. The profile for $p=(3-\sqrt5)/2$ has not converged.** *Place:* end of section 3, and the line `p = (3-sqrt 5)/2` in `one_fraction_table.py`. The program prints $g(\log h)$ for $h\in[7.4,12]$ and calls it the profile. For halving this is right, since $g(x)=g(x-\log2)$ up to the defect. Here $g(x)=q\,g(x-\tau)+q^2g(x-2\tau)$ with $\tau=-\log q$, and this recursion has the second root $-q^2=-0.38$. So $g$ approaches $P$ only like $0.38^k$, with alternating sign. At $h\approx7.4$ to $12$ it is still off by up to $6\cdot10^{-4}$, which is more than the oscillation. Iterated to the limit, my values are

| | min | max | mean |
|---|--:|--:|--:|
| $h\in[7.4,12]$ (reproduces the note) | 0.7404 | 0.7423 | 0.7416 |
| limit | 0.7413 | 0.7417 | 0.74150 |

The mean agrees with $\lim A/\mu=0.74150$ from Proposition 2, and laws computed directly up to $h=27$ agree with the iteration. The author's own solver shows it too: with the longest interval $12$, $19.4$, $31.4$ it prints $[0.7406,0.7423]$, $[0.7413,0.7416]$, $[0.7412,0.7418]$. The true oscillation is $\pm2\cdot10^{-4}$, about a tenth of that for halving. *Repair:* replace the numbers by "between $0.7413$ and $0.7417$", and iterate $e(h)=e(ph)+e(qh)$ some $20$ times in the program before printing.

**2. Oscillation does not hold for every density.** *Place:* section 1, last bullet, and the same words in `oracle/README.md`. Corollary 4 proves it for one $f$. It fails for others, also where $f'\ne0$ everywhere. Let
$$f(x)=c\,(1-bx)^{-1/4},\qquad b=1-2^{-4/3},\qquad \int_0^1f=1 .$$
Then $f'=Kf^5$ for a constant $K$. So $(f|f'|)^{2/3}dx=K^{-1/3}\,d\log f$, and the phase $\frac13\log(f'^2/f)$ is $3\log f$ plus a constant. Since $f(1)/f(0)=2^{1/3}$, the phase runs over exactly one period $\log2$ with uniform weight. By (1) the risk of the halving oracle times $n^{2/3}$ then converges, to $\bar P\int(f|f'|)^{2/3}$ with $\bar P\approx0.7217$. *Repair:* write "for some densities the risk oscillates forever". It is worth adding both extremes. For $f=c(a+bx)^2$ with $a,b>0$ the phase is constant, as recursive-phase.md says, and the relative oscillation has its largest size, $\pm0.28$ percent. This also gives a proof of "no limit" without Fourier coefficients, because then $R(\theta)=J\,P(\theta+\text{const})$.

### Omissions and overstatements

**3. Small samples: the sixth density.** *Place:* section 4, last paragraph. "1 to 8 percent worse for five of six densities" is correct ($0.6,2.2,2.8,5.2,7.5$ percent for the true target, from `scaling.csv`). The sixth density, Gentle, is $47$ percent worse at $n=500$, $53$ percent at $n=125$ and $38$ percent at $n=2000$. The reader must be told. It also supports the note's explanation. Gentle has about $8$ bins on $64$ cells, so its grid is fine compared with its bins. Modes has $33$ bins and loses $0.6$ percent.

I tested the explanation in the Brownian model. The cost of 30–50–70 divided by that of free knots on the same mesh, for length $64$ (20,000 paths):

| mesh | 1 | 1/2 | 1/4 | 1/8 | 1/32 | 0 |
|---|--:|--:|--:|--:|--:|--:|
| ratio | 1.00 | 1.02 | 1.11 | 1.23 | 1.44 | 1.66 |

(The entry for $\frac1{32}$ is for length $128$. The last is the note's limit.) Lengths $8$ to $64$ give nearly the same ratios, so the mesh and not the short interval is the cause. *Repair:* name the $47$ percent, and add this table or the sentence that a mesh of two to four cells per unit hides most of the loss. The present comparison of $0.107$ and $0.145$ does not show an effect of the needed size.

**4. The numerical stability claim is tested only at $p=\frac12$ and $0.4$.** *Place:* section 2, "moves the entries by at most $2\cdot10^{-5}$". The program varies the settings for these two only. At $p=0.05$ the author's code gives $1.60095$ with 8 nodes, $1.60100$ with 14 nodes and $1.60116$ with longest interval $12$ and 8 nodes. The window $\log20\approx3$ is too long for 8 nodes. With 24 and 40 nodes, and longest interval 8 or 12, I get $1.6010$. All other entries that I recomputed ($0.1,0.2,0.25,0.3,\frac13,0.35,0.4,0.45,0.5$) are right to all digits. *Repair:* use 24 nodes, write $1.6010$, and restrict the claim or test all $p$. Longest interval 8 is enough even at $p=0.05$, but not by the bound (3), which gives only $0.012$ there for $D(8)/8$. The computed value is $1.4\cdot10^{-6}$.

**5. Proposition 1, wording.** (a) $G(h)$ should be defined as the supremum over finite trees and $g$ with an infimum. The recursion holds as it stands, since the supremum over pairs of subtrees splits into two suprema, and $0\le G(h)\le\frac{h^3}{12}$ holds for every path. No attainment is needed. If it is wanted: $G(w)>0$ forces $\chi^2_1<\frac{w^3}{12}$, which has probability at most $\frac14w^{3/2}$. The sum of $w^{3/2}$ over the cells at depth $k$ falls geometrically. So by Borel–Cantelli almost surely only finitely many cells gain from a cut, and a best finite tree exists. (b) "So long intervals are always cut" should be "are cut except with probability at most $e^{-pqh^3/8}$". (c) In Proposition 2, "integrate over $x$ in a period" is not needed: each window is already a whole number of periods.

**6. Statements about the simulation that are slightly too good.**
* "The two meshes agree within $0.003$." For the fraction $0.4$ they give $0.5122$ and $0.5163$. The finer one is $2.6$ standard errors below the exact $0.5161$. The README mentions this, the note should too. *Repair:* "within $0.003$ for two or more fractions, and $0.004$ for $0.4$".
* "The ranges are 6 to 10 times the sampling errors." For 31 fractions it is more ($0.0016$ against $0.0001$), and for the single fractions it is 2. *Repair:* "at least 6 times, for two or more fractions".

### Small points on `certify.py`

**7.** *The truncated tail in the lower variant.* The mass of $\chi^2_1$ beyond $60$ is put at $60$. That rounds $\chi^2_1$ down, the wrong direction for a lower bound on $G$. It does no harm, because all values of $\frac{h^3}{16}+G'+G''$ on the lower grid are at most $\frac{h^3}{12}\le31.7<60$, so the result is $0$ in either case. This is a condition on $h$, $h^3\le720$, which the program does not check and the note does not mention. *Repair:* add an assertion and one sentence.

**8.** *The allowance $10^{-6}$.* It is an estimate, as the note says, but a very safe one. With the same $\delta=5\cdot10^{-5}$ and 8 levels my exact values differ from the program's, before the allowance, by less than $10^{-10}$. *Repair:* drop floating point altogether, see section 3. Then the sentence "This allowance is an estimate and not interval arithmetic" can go.

**9.** The default grid of the program is $10^{-4}$, but the note and `certify.txt` use $5\cdot10^{-5}$. The README should give the command.

## 3. Theorem 3 without the FFT

I wrote an independent program in Python integers. All masses are multiples of $2^{-80}$ with total exactly $1$. The law of $\chi^2_1$ comes from its Taylor series in 256-bit fixed point with an explicit margin. Products of laws are exact integer products. When a product is cut to 80 bits, the lost mass goes to $0$ for the lower bound and to the largest value for the upper bound. Mass beyond the grid is treated in the right direction. $h$ and $\delta$ are rational. Results for $e(h)/h$:

| $\delta$ | $h=5.12$ | $h=7.24$ | time |
|---|---|---|--:|
| $1/500$ | $[0.71818,0.72086]$ | $[0.72215,0.72508]$ | 1 s |
| $1/2000$ | $[0.71927,0.71995]$ | $[0.72344,0.72418]$ | 5 s |
| $1/20000$ | $[0.7196709139,0.7197375162]$ | $[0.7237348714,0.7238076277]$ | 58 s |

The sum of defects is below $10^{-13}$, as the note says: for $h\ge5$ the first term is at most $\frac{2}{10}e^{-31.25}<10^{-14}$. So already $\delta=\frac1{500}$ proves $P(\log5.12)<0.7209<0.7221<P(\log7.24)$, in one second and with no rounding error to estimate. The last row proves the two bounds in the statement of Theorem 3. I recommend that the note uses such a program. A grid of $1/500$ is also small enough to think about Lean.

I checked each rounding of `certify.py` by reading. $\frac{h^3}{16}$ up or down, $\chi^2_1$ in the opposite direction, the start law ($0$, or $\frac{h_0^3}{12}$ rounded up), the mass collected at zero, the index shifts and the length of the transform are all right, with point 7 as the only remark.

## 4. Section 4

**40–60, without a mesh.** The intervals that can be reached from $[0,L]$ by exact cuts at $0.4$ and $0.6$ number about $L^2$, so the path is needed only at their ends. I sampled it there exactly, with no mesh and no free knots, and used halving with its exact cost $0.72302$ as control variate. Cells below $0.15$ were not cut.

| $L$ | 8 | 16 | 32 | 64 | 128 | 256 | 512 |
|---|--:|--:|--:|--:|--:|--:|--:|
| cost per length | 0.5276(2) | 0.4923(2) | 0.4722(3) | 0.4599(3) | 0.4526(4) | 0.4483(5) | 0.446(1) |

The fit $C_S+aL^{-e}+bL^{-1}$ gives $C_S=0.439(1)$ for $e=\frac12$, $0.443(1)$ for $e=\frac34$ and $0.435(1)$ for $e=0.35$, all with acceptable $\chi^2$ ($1.3$ to $3.8$ on $4$ degrees of freedom). So the data do not determine the exponent, but the entry $0.440(6)$ covers this. The value is confirmed by a method that shares neither the mesh nor $\varphi(m)-C$ with the note.

**Five equally spaced fractions, own dynamic program.** Mesh $\frac1{32}$, lengths $8$ to $128$ or $256$, four runs with 10,300 paths, halving as control. The runs give $0.3130$ to $0.3144$ with $e=\frac12$ and $0.3146$ to $0.3156$ with $e=\frac34$. With the note's mesh correction $+0.0008$ this is $0.3145(5)$ and $0.316$, against $0.315(2)$. The excess over my own free knots gives $C_S-C\approx0.094$, against $0.095$. For 30–50–70 the same route gives $0.145$, equal to the note.

**Extrapolations.** The exponent $\frac12$ is a heuristic, and the note says so. The ranges include the shift for $\frac34$ and half of the rest in the mesh, which is reasonable. For 19 and 31 fractions the correction for the mesh is a large part of the result ($0.0087$ of $0.019$ at 31 fractions on the finer mesh, $0.018$ on the other), and it rests on an assumed ratio $0.6$. The two meshes still agree within $0.0016$. I accept the ranges, but these two rows are the weakest. The oscillation of $g(\log L)$ at finite $L$ is not a problem for the control with $p=0.4$: I computed $g(\log L)$ for $L=8,\dots,256$ and it is within $10^{-4}$ of the constant.

The ratios $C_S/C$, the products $q(C_S-C)$ and the local exponents in section 5 follow from `summary.txt`.

## 5. What was checked, and how

*By proof.* Formula (1) against `phaseIntegral`, `NodalGrid.price` and `SplitField.cost`: `price` is $(|f'|f)^{2/3}P(\log m+\frac13\log(f'^2/f))$ with $m=n^{1/3}$, and a leaf costs $\frac1{12}e^{2x}+e^{-x}Z^2$, which is the note's $g$ after scaling $[0,h]$ to $[0,1]$. Proposition 1 with the independence of $Y$, the two bridges and $Z$. The recursion (2) for suprema. (3) with its constant $2e^{-pqh^3/8}$, from $\Pr(\chi^2_1>t)\le e^{-t/2}$. Proposition 2. The monotonicity behind Theorem 3 and the bounds with the sum of defects. Corollary 4: $\int f=1$, the Fourier coefficients, the factor that is never zero, the period $3\log2$ in $\log n$, and the lack of a limit. The size $\pm0.19$ percent (the factor of the first harmonic is $0.666$). The extension to patterns with $k$ pieces in section 5. The counterexample in point 2 (also checked numerically).

*By computer.* Theorem 3 in exact arithmetic. The table for one fraction and both lattice profiles with a second implementation. 40–60, five fractions and 30–50–70 by simulation. The small-sample ratios from the stored tables, and their dependence on the mesh. A short run of `menus.cpp` agrees with my program.

*Not checked.* The Lean proofs. The value $C\approx0.2197$, and $\varphi(64)-C$, $\varphi(32)-C$ only against `multilevel.txt` and, for $\frac1{32}$, roughly by my own free knots. The long runs behind `summary.txt`, whose raw output is not kept. The rows for 35–65, 7, 9, 15, 19 and 31 fractions. That $\frac12$ is the best single fraction. The first grid experiment in `recursive-haar.md` beyond its stored output.
