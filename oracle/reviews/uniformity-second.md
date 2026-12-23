# Second reading of uniformity.md

Read: [uniformity.md](../notes/uniformity.md), sections 1 and 2 completely, sections 4 and 5 as far as Theorem A.1 needs them, and section 4 of [general-pilots.md](../notes/general-pilots.md) for the quoted selection lemma. I derived every step again by hand and wrote down my judgment before I opened the [first report](uniformity-referee.md).

**Verdict.** Theorems A, 1, 2' and 2, Proposition B and Lemmas 1 to 3 are correct. I found no false statement and no wrong constant. Claim A.2 stands as stated, with an absolute $c_*$.

**The most serious point** is small. The choice of $A$ after Lemma 3 does not ensure the condition $A-A_0\ge1$ that Lemma 2 needs. The repair is one word (G1). No constant that is claimed changes.

**One gain.** The condition $\eta\le\frac1{16}\min(L,1)$ in Theorem A.2 can be replaced by the best possible one. A simpler base density does it (section 5). This answers the second half of open question 3 in the note. It is my own addition and has no second reader.

## 1. Verdict per statement

| Statement | Verdict | Remark |
|---|---|---|
| Theorem A.1 | Correct | Also with Theorem 4 and Theorem 5.2, 5.3 rederived |
| $H^s$ version, $s>1$ | Correct | |
| Theorem A.2 | Correct | The range of $\eta$ can be enlarged (section 5) |
| Remark after A.2 (balls around the uniform density) | Correct | The threshold for $n$ depends on the radius. Say so |
| Units, (1) | Correct | |
| Lemma 1 | Correct | Small wording (G2) |
| Lemma 2 | Correct | |
| Proposition B | Correct with a repair | G1 |
| Lemma 3, parts 1 and 2 | Correct | |
| Theorem 1 and corollary | Correct | |
| Theorem 2' | Correct | |
| Theorem 2, exponents $\frac23$ and $\frac{10}9$ | Correct | |

## 2. Gaps and repairs

**G1. The lower bound for $A$.** The text applies Lemma 2 with $A-A_0$ in place of $A$. The lemma is stated for values at least one. The text ensures only $A\ge2A_0$, so $A-A_0\ge A_0$. In Theorem 1, $A_0=80\Lambda$ and $\Lambda$ can be small, so $A_0<1$ is possible.
*Repair:* write $C_4\ge4\max(1,A_0^2)$. Then $A\ge2$ and $A\ge2A_0$, so $A-A_0\ge\frac A2\ge1$. In Theorems A.2 and 2', $A_0$ is $80$ and $240$, and there is no gap.

**G2. Last sentence of Lemma 1.** The explicit $p$ is positive only if $\int h'^2<\infty$. Absolute continuity alone does not give this. *Repair:* "If $h$ is absolutely continuous with $\int h'^2<\infty$".

**G3. Two meanings of one letter.** In Proposition B, $\lambda$ is the local slope $f_1'(x_j)/\beta$, with $\lambda_0\le|\lambda|\le\Lambda$. In Theorems A.2 and 2' it is the slope unit $\beta$. Both meanings are used at the same time when the proposition is applied. Also $L$ is the Lipschitz constant and the likelihood ratio. The proofs are right, but a reader can take $\lambda_0\le\lambda$ for a condition on $\beta$. *Repair:* rename the local slope and the likelihood ratio.

**G4. "Three choices of units are needed."** The text uses $\beta=1$ and $\beta=\lambda$. This is a matter of wording.

## 3. Steps checked

### Theorem A.2

* *Base.* The two zigzags have integral zero, so $\int f_1=1$. Their maxima are $\frac\lambda8$ and $\frac L{16}$. So $f_1\ge1-\frac L{16}\ge\frac{15}{16}$ and $\sup f_1=1+\frac L{16}$. A numerical check agrees.
* *The set $K$.* It has measure $4\cdot\frac1{16}=\frac14$ and lies in $[\frac1{32},\frac{15}{32}]$. The distance to the kinks is at least $\frac1{32}$. So (3) holds with $\rho=\frac1{32}$, with $|f_1'|/\beta=1$ and no remainder.
* *The class.* A bump has height $A_0\lambda\ell$ and slope $2A_0\lambda=160\lambda$ for every $n$. Bumps are disjoint and lie in $[0,\frac12]$ for large $n$. The total slope is at most $161\lambda=L$. The value $1+\frac L{16}$ is taken in $[\frac12,1]$ and is not touched.
* *What is absolute.* Proposition B is used with $(\mathrm{lo},\Gamma,\lambda_0,\Lambda)=(\frac12,1,1,1)$. So $A_0,\varepsilon,R,A,p,\theta,c_1,D$ are numbers. $L$ enters only through $\ell$, and $\ell$ enters only through $n_0$ and through the number of bumps.
* *Quotient.* The excess has order $M/n$ with $M\ge\frac1{16D\ell}$, that is $cL^{2/3}n^{-2/3}$. The grid with $\lceil1/b\rceil$ cells has bias at most $b^2L^2=L^{2/3}n^{-2/3}$ and variance at most $\frac2{nb}$. Both sides have the same power of $L$. All $\mathbb E_\sigma L_*(f_\sigma)$ are positive, so the largest quotient is at least $\sum_\sigma\mathbb E_\sigma\|\hat H-f_\sigma\|^2/\sum_\sigma\mathbb E_\sigma L_*(f_\sigma)$. This is one plus the mean excess over the mean oracle risk. No bound for a single $\sigma$ is needed.

### Units

$n\beta^2\ell^3=1$ gives $n(\beta\ell)^2\ell=1$, jumps $\frac1{n\beta\ell^2}=\beta\ell$ and variance $\frac{q(1-q)}\ell$. The charge of a bin is $(\Delta Z)^2/a$ with no factor left. $\beta$ and $\ell$ occur in the limits only as $\beta\ell\to0$, $\ell\to0$, $\beta\ell^{1/4}\to0$ and $\rho/\ell\to\infty$. So only $n_0$ depends on $\beta$.

### Lemma 1

* The number $p$ is fixed before the contradiction starts, and it contains only $\mathrm{lo}$, $S$, $R$, $\varepsilon$, $h$.
* The fourth moment: with $a_i,b_i$ the centred indicators, $\mathbb Ea^2b^2\le3q_1q_2$ and $(\mathbb Eab)^2=(q_1q_2)^2$. So the bound $3nq_1q_2+3n^2q_1q_2$ is right. I also compared it with the exact value for 900 parameter values.
* The bound $6S^2|I_1||I_2|$ after division by $(n\beta\ell^2)^4$ uses $n^2\beta^4\ell^6=1$. It is Billingsley's criterion with exponent $2>1$.
* The Cameron-Martin step uses $c\ge\mathrm{lo}$, and the small ball step uses $c\le S$. Both go in the right direction, and the result $2p>p$ gives the contradiction.
* The statement is about the empirical process at finite $n$. The Gaussian process occurs only as the limit of a sequence that is assumed to be a counterexample. This is correct.

### Lemma 2

* The likelihood ratio with respect to the Poisson process depends on the count only. The bound $P(\mathrm{Poi}(\mu)=k)\le(2e\mu)^{-1/2}$ is a known sharp bound, and I checked it numerically. For $q\le\frac14$ the ratio is at most $1.36$.
* The thresholds: $A(1+u)^{3/4}\ge2^{-3/4}A2^{3i/4}\ge2t_i$ on $B_i$. Chebyshev gives $16S/A^2$, and Ottaviani's inequality needs $\frac12$.
* The last block can reach $2^i\le\frac1{2S\ell}$, beyond the window of the comparison. This does no harm, because by then $Z$ is the Poisson process, which exists on the whole range.
* Bernstein: the denominator is at most $2S2^i+\frac23$, so the exponent is at least $\frac{A^2}{32(S+1)}2^{i/2}$.
* The far range: $n\beta^2\ell^4A^2\ell^{-3/2}=A^2\ell^{-1/2}$.

### Lemma 3

* *Part 1.* $2\nu_-=1.6330$ and $\nu_++\nu_-+0.2=1.5329$. The inequality (2) holds for every function, so also for every rule.
* *Part 2 (i).* The three norms are at most $1.2523\,\Lambda$, $2\sqrt2\,\varepsilon$ and $\nu_sA_0$. The first two are each at most $\frac{A_0}{40}$. The gain is $\frac{A_0}{10}N_s$ plus a square.
* *Part 2 (ii).* A piece whose ends are both knots of $\mathcal P$ has no knot of $\mathcal P$ inside, since such knots stay in $\mathcal P^*$. So it is a bin of $\mathcal P$ with the same height.
* *Part 2 (iii), short pieces.* The ends lie in $[-R-\frac18,-\frac18]$ or $[2+\frac18,R+2+\frac18]$, which is in the range of (a). $\Phi$ is zero at both ends. The cost is at most $32\varepsilon^2=\frac{A_0^2}{800}$, at most twice per window.
* *Part 2 (iii), long pieces.* This covers bins that are much longer than a bump, up to all of $[0,1]$. The between-halves term is $\frac{a'}4(M_1-M_2)^2$. The three contributions to $M_1-M_2$ are $\ge\frac{\lambda_0a'}2$, $\le\frac{\lambda_0a'}8$ and $\le\frac{\lambda_0a'}8$. Bumps inside the piece that are not in $J$ are contained in the third. The decrease of the bias is at least the increase of the charge, for all $a\ge R$ by (5), because $a^{5/2}$ increases.
* *The oracle.* The comparison uses only $L_*(f_\sigma)\le$ loss of $\mathcal P^*$. So the gain is a bound against the least loss over all partitions, and no property of the best partition is needed.
* *No double counting.* The $U_j$ and the pieces are disjoint and cover $[0,1]$. All windows of $J$ are changed at once. The losses are integrals over disjoint sets. If one old bin covers several bumps, its loss is split over the pieces, and badness is a property of $H$ on each $[x_j,x_j+2\ell]$ separately.
* *Choice of $R$ and $A$.* $p$ is exponentially small in $R$, the failure of (b) is exponentially small in $A^2=C_4R$, and (5) then compares $O(R)$ with $R^{5/2}$. There is no circle. See G1.

### The two-point argument

* $G_j$ depends on the sample and on $f_1$ only. Under $f_\sigma$, $Z_j=Z^\sigma+\Phi_\sigma$, so (a) says that $Z^\sigma$ is near $(1-\sigma_j)\Phi$. The far bumps do not enter, since their integrals are zero.
* The laws $P_\pm$ are the laws of the full sample of size $n$, with all other signs fixed. So the dependence between locations is contained in them. Only expectations are added over $j$. Independence of the $G_j$ is not used.
* The rule is an arbitrary function of the sample. It may depend on $n$, the class, $f_0$, $\delta$, the points $x_j$ and the family. The proof uses only that $\mathcal P$ is the same function under both laws.
* $\mathbb E_+[(dP_-/dP_+)^2]=\bigl(1+\int\frac{(f_--f_+)^2}{f_+}\bigr)^n\le\exp\frac{16A_0^2}{3\,\mathrm{lo}}$. The truncation at $k=2e^\theta/p$ costs at most $\frac p2$. This gives $\frac{p^2}{4e^\theta}$ and $c_1=\frac{A_0^2p^2}{160e^\theta}$, as stated.
* On samples outside all $G_j$ the excess is at least zero. So the expectations may be restricted.

### Theorem 1

The bumps cost $8A_0^2(\frac1D+\ell)\le\frac{\delta^2}2+O(\ell)$ in $\int f'^2$. $K$ exists because $f_0'=0$ almost everywhere on $\{f_0=0\}$ and $f_0$ is differentiable almost everywhere. $R$ and $c_1$ do not depend on $\delta$. If the interior point in the corollary is the uniform density, use another density near it.

### Theorem 2'

* *Tilt.* $\max g_i=2\lambda\cdot\frac{|E_i|}2=\frac{\lambda\mu}2$. So $|\psi|\le\frac{\mathrm{lo}}4$, and $\psi$ vanishes outside $I$, because $I$ is an interval that contains $E$. On $I$, $f_1\ge\frac{\mathrm{lo}}4$. Elsewhere $f_1=f_0$.
* *Slopes.* On the part with coefficient one, $|f_1'|\in[\lambda,3\lambda]$. On the other part the slope can be close to zero. That part is not used.
* *Radius.* $\|\psi\|_{H^1}^2\le2\cdot4\lambda^2\mu\le\frac{\delta^2}4$, and the bumps add at most $\frac\delta8+o(1)$. The sum is below $\delta$.
* *Constants.* The four numbers are $\frac{\mathrm{lo}}4$, $2\int f_0'^2+2$, $1$, $3$. So $D$ and $c_1$ do not depend on $\lambda$ or $\delta$. $\rho$ does, and it enters only through $n_0$. The supremum over $\lambda$ is taken after the limit inferior, which is allowed.
* *Exponents.* If $m(\lambda)\ge\mu_0$, then $\lambda\sim\delta$ gives $\delta^{2/3}$. If $m(\lambda)\ge c'\lambda$, then $\lambda=\delta^2/\lambda^2$ at $\lambda\sim\delta^{2/3}$, which gives $\delta^{4/9+2/3}=\delta^{10/9}$. These are the best choices of $\lambda$ for this bound. There is no conflict with the upper order $\delta^{1/3}$ of Theorem 3.

### Theorem A.1

The class is closed under $C^1$ limits, and $\sup f\ge1+\eta$ passes to the limit. (F) and (A) follow as written. In the selection lemma the constant depends on $f$ only through $\sup f$, so it is uniform. Theorem 4 is correct: I recomputed the count of pairs ($\frac{3q}{32d}-2\ge\frac q{16d}$), both cases for the knots, and the use of Lemma 1 on a one-sided window where $f\ge1$. The statement of `uniform_holder` in the Lean file agrees with the text, up to the bound on $\|f\|_\infty$, which the Lean version does not need.

## 4. Numerical tests

**Lemma 3 over all partitions.** Average the loss over the signs. For a fixed partition the result is the loss for $f_1$ plus $M\|\varphi\|^2$. So the least mean excess over all partitions is
$$
L_*(f_1)+M\|\varphi\|_2^2-2^{-M}\sum_\sigma L_*(f_\sigma),
$$
with all terms at the same path. Dynamic programming on a grid of step $\frac18$ computes it. The parameters were slope one, $A_0=80$, $\varepsilon=\frac12$, up to three bumps with all signs, and errors of random and of extreme size $\pm\varepsilon$. The paths between the windows were Brownian. The proof needs at least $\frac1{40}MA_0^2$ on the event. The smallest value found was $0.320\,MA_0^2$, for $D=215$, $R=51$ (largest bin 60 units), for $D=40$, $R=8$, and for $D=60$ with no limit on the bin length. These $R$ do not satisfy (5), so this tests the conclusion and not the constants in (5).

**Lemma 1 for the empirical process.** $P(\sup_{|u|\le2}|Z-h|\le1)$ with exact binomial counts, $f=1$, and $h(u)=0$ or $h(u)=\min(u_+,1)$:

| $n$ | $\beta$ | $h=0$ | $h=\min(u_+,1)$ |
|---|---|---|---|
| $10^5$ | $1$ | $0.0125\pm0.0005$ | $0.0080\pm0.0004$ |
| $10^5$ | $0.1$ | $0.0153\pm0.0009$ | $0.0092\pm0.0007$ |
| $10^6$ | $0.1$ | $0.0118\pm0.0008$ | $0.0082\pm0.0006$ |
| $10^6$ | $0.03$ | $0.0163\pm0.0012$ | $0.0082\pm0.0008$ |
| $10^7$ | $1$ | $0.0109\pm0.0007$ | $0.0070\pm0.0006$ |

The Gaussian limit for $h=0$ is $0.0117$. The lemma promises at least half of $0.0071$ for the second path. So the probability does not fall when $\beta$ is small. The larger values belong to windows that contain about $40\%$ of the sample.

## 5. The full range of $\eta$ in Theorem A.2

**Claim.** *There is an absolute $c>0$ such that for $0<L\le2$ and $0<\eta<\frac L2$ and $n\ge n_0(L,\eta)$ the supremum in Theorem A.2 is at least $1+c\,\bigl(1-\sqrt{2\eta/L}\bigr)$ for every histogram rule.*

*Proof.* Let $\tau=1-\sqrt{2\eta/L}$ and $\lambda=\frac L{161}$. Let $f_1$ be increasing with slope $L$ on $[0,1-\tau]$, slope $\lambda$ on $[1-\tau,1]$ and integral one. Then
$$
f_1(1)=1+\tfrac L2(1-\tau)^2+\lambda\tau-\tfrac{\lambda\tau^2}2\ge1+\eta,\qquad
f_1(0)=1-\tfrac L2+\tfrac{(L-\lambda)\tau^2}2\ge0 .
$$
On $[1-\tau,1]$, $f_1\ge1-\frac{\lambda\tau^2}2\ge\frac12$. Use Proposition B with $\beta=\lambda$, $\lambda_0=\Lambda=1$, $\mathrm{lo}=\frac12$, $\Gamma=4$, $\rho=\frac\tau4$ and $K=[1-\frac{3\tau}4,1-\frac\tau4]$. The slopes of $f_\sigma$ are at most $161\lambda=L$, and $f_\sigma(1)=f_1(1)$. There are at least $\frac\tau{8D\ell}$ bumps for large $n$. The rest is the proof in the note, with $\mathbb E_\sigma L_*(f_\sigma)\le3L^{2/3}n^{-2/3}$. $\square$

This is sharp. Every density in $\mathrm{Lip}(L,\eta)$ satisfies $f\ge\sup f-L|x-x_0|$ at a maximum $x_0$, so $\sup f\le1+\frac L2$. For $\eta=\frac L2$ equality holds, and the class consists of the two densities $1\pm L(x-\frac12)$. On this finite set the rule of Theorem A.1 is uniformly sharp by Theorem 5.3. So for $L\le2$ no rule is uniformly sharp on $\mathrm{Lip}(L,\eta)$ if and only if $\eta<\frac L2$.

For $L>2$ the largest value of $\sup f$ is $\sqrt{2L}$, for the triangles with slope $\mp L$ at an end of $[0,1]$. A short piece of slope $\frac L{161}$ at the top of such a triangle gives the same result for every $\eta<\sqrt{2L}-1$, with a constant that depends on $L$ and $\eta$.

The base in the note is also right. This one has a single kink, needs no zigzag and gives more.

## 6. Comparison with the first report

It contains Lemmas 1 and 2, the sketch for A.2 and Theorem 2' in nearly the form that the note now has. My calculations agree with it. It also does not mention G1, and its version of the choice of $A$ has the same gap. In 7.1 it proposes $f_0=1$ on $[0,\frac12]$ and refers to the proof of Theorem 2 for the zigzag. The note writes this out, and this is correct.

## 7. What must change in the note

1. $C_4\ge4\max(1,A_0^2)$ in the choice of $A$ (G1).
2. $\int h'^2<\infty$ in the last sentence of Lemma 1 (G2).
3. Rename the local slope and the likelihood ratio (G3), and correct "Three choices" (G4).
4. The status lines and section 8 can say that Theorem A.2, Theorem 2', Proposition B and Lemmas 1 and 2 now have a second reader.
5. Optional: replace A.2 by the version in section 5 and change open question 3.

## 8. What I did not check

* Section 3 (Theorem 3), section 6, and the simulation table in section 7.
* The proof of the selection lemma. I read its statement and skimmed the proof for the dependence on $f$. I did not run Lean. I compared only the statements of `uniform_holder` and `oracle_lower` with the text. The folder `oracle/lean/NoUniform` is unfinished work of someone else, and I did not read it beyond its first lines.
* The quoted theorems (Lindeberg, Billingsley, Cameron-Martin, Ottaviani, Bernstein, Dvoretzky-Kiefer-Wolfowitz) are taken as standard.
* I did not compute $c_*$. It is far too small to be seen in a simulation.
* The programs for section 4 are not kept in the repository.
