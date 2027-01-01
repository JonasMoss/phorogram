# Referee report on many-knots-rate.md, Theorem 2 and the simulation

Read: [many-knots-rate.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/many-knots-rate.md), section 1 (Theorem 2 and the remarks), Lemma 0, (2.1), sections 5 and 6, and the lower half of the corollary. Compared with [mesh-lower.md](../notes/wip/mesh-lower.md) and section 5 of [mesh-excess.md](../notes/mesh-excess.md). The report is by an AI agent. No human has read it.

**Verdict.** The proof of Theorem 2 is correct as far as I can see. I looked for an error and found none. There is no gap that needs a new argument. The constant $c$ depends on $f$ and $C_0$ only. There are five small points in the proof, each repaired by one sentence, and four on the text around the simulation. Two sentences there claim more than the runs show (S1, S2).

## 1. Points

No point is an error. No point is a gap that changes a statement.

**P1 (minor). Lemma 12, step 3: $y_0<h_0$ is used and not said.** $T_*$ is the first exit from $(0,h_0)$, so the start must lie inside. We have $y_0\le K_3\sqrt r\le K_3\sqrt\mu$. *Repair:* say that $\mu_0$ is chosen after $h_0$ and $\tau$, with $K_3\sqrt{\mu_0}<h_0$ and $3\mu_0\le\frac\varsigma8$. This is allowed, since $h_0,\tau$ depend on $c_3,\varkappa$ only.

**P2 (minor). Lemma 12, step 3: the conditions on $h_1$ also use $n$.** The three conditions $\lambda h_1\le1$, $Bh_1\le\frac14$ and $h_1^2\le\frac\tau{8K_\varkappa}$ are on $h_1=h_0+j$. *Repair:* impose them on $2h_0$ and take $n_0$ so large that $j\le h_0$. The constant in $\frac{y_0}{4h_1}\ge c\sqrt r$ then does not depend on $n$.

**P3 (minor). Order of the constants.** Lemma 11 says "$\epsilon$, then $\mu$", section 5.4 says "$\epsilon$, then $h,\varkappa$, then $c_3,K_3,\Lambda$, then $\mu$, then $n_0$". The second is the right one. It should include $\tau,h_0$ before $\mu$. There is no circle: $\varkappa$ does not depend on $\mu$ (Lemma 10), and $\epsilon$ does not depend on $c_3,K_3,\Lambda$, because (a) to (d) of Lemma 11 use absolute numbers only.

**P4 (minor). Lemma 12, step 4: the quoted limit theorem.** The process has a rate that depends on $t$ and on the centre, and the starting point $(t^*,w^*)$ is random. "Donsker's theorem" is not quite the quotation. *Repair:* quote the functional central limit theorem for martingales with jumps $j\to0$ and bracket $\int g$. Uniformity follows by contradiction: from a sequence $(n_k,e_k,t^*_k,w^*_k)$ take a convergent subsequence, and use that the probability of an open tube is lower semicontinuous. This works because $g\to\frac{f(e)}\varphi$ uniformly on $|t|\le\Lambda$, and $(t^*,w^*)$ stays in $[0,\frac\varsigma4]\times[h_0,1]$.

**P5 (minor). Section 8, "The line. Theorem 2 needs no change in principle".** One step uses the compact interval: in (a), second case, the squares grow by at most $K|I|\le\frac K\rho$, and this is finite only because the total length is $1$. On the line a bin can have any length. A further argument is needed there. This does not touch Theorem 2.

**S1 (over-claim, small). The break at $G\approx n$ is seen for one $n$ only.** The status line and the remark after Theorem 3 speak in general ("agrees with ... the break at $G\approx n$", "the simulation shows this order from $G\approx2n$ on"). Only $n=10^3$ has grids well beyond $n$. For $n=27\cdot10^3$ the last pair is $15360,30720$, so it stops at $n$. For $n=10^6$ the finest grid is $\frac n{40}$. *Repair:* say "for $n=10^3$".

**S2 (over-claim, small). "Agrees with both halves".** Only equal menus and linear densities are simulated. The new part of Theorem 2, menus of any form, is not tested by the runs in the repository. Also the scaled differences still fall at the end of the range, from $.128$ to $.060$ for $n=10^6$. Such data cannot tell a positive limit from a slow decay. *Repair:* one sentence that says this. I ran a small test with uneven menus, see 2.8. It agrees with Theorem 2.

**S3 (minor). Numbers in the text.** The relative standard errors are $1.9$ to $7.5$ percent, not "2 to 7". The quotient for $\frac12+x$ is $.0597/.989=.060$, not $.061$. The run time "about 90 seconds" is too low here: the first of the six runs alone took 77 seconds.

**S4 (minor). `margins.py`** sets $K_3\sqrt r=10^{-3}$, $\mu=10^{-8}$ and leaves out all terms with $\epsilon$. This is right for "small", but the file should say it.

## 2. What was verified, and how

All algebra below was redone by hand.

### 2.1 Units and Lemma 10

* $\beta^2\rho^3=\frac\varphi n$. So bias and squares have the same unit $\frac\varphi n$, and the bias of the function $y$ is $\frac{|I|^3}{12}$. The sign of $\beta$ plays no role.
* *$f$ only in $H^1$.* $f'\in L^2$, so almost every point is a Lebesgue point in $L^2$. $f'=0$ almost everywhere on $\{f=0\}$. So $x_0$ exists. The maximal inequality of weak type for $|f'-\beta|^21_J$ gives (iv) at every $t\le H$ at once, with $\int_{-t}^t(\tilde f'-1)^2\le2\epsilon^2t$. No pointwise property of $f'$ at $e_i$ is needed.
* *Uniformity over menus.* The $K_fT/\mu$ extra points handle menus with no point near $x_0$. Clusters give short gaps, and these are dropped by length. If gaps with total length $\ge\frac h4$ remain and there are at most $N_0$, the inequality of Hölder gives $\sum g_i^{3/2}\ge(\frac h4)^{3/2}N_0^{-1/2}$ for every arrangement. The kept length is at least $h-2\mu\rho-\frac h2-\frac h8\ge\frac h4$.
* *Small $G$.* For $T\le G\le KT$ the extra points dominate. $N_0\le K_{f,\mu}G$ still holds because $G\ge T$. In this case $n\varphi\rho r_i$ is at least of order $\mu n^{2/3}$, so (ii) holds with the same $\varkappa$. This is where $n_0$ depends on $\mu$, and that is harmless.
* *$G$ near $C_0n$.* $n\varphi\rho r_i\ge\frac{\varphi h}{96C_0}$. The numbers $32$ and $96$ are right.

### 2.2 No hidden conditioning, and one free partition

* $A_e$ is a condition on the whole path. Condition 3 covers all $|t|\ge\Lambda$ up to the ends of $[0,1]$. Lemma 11 is a statement for each path. $\pi$ is the best partition with knots in $\tilde S$, and nothing is assumed about it outside.
* The replaced intervals $[u,v]$ lie within $2$ of their centre, and centres in $\mathcal A$ are more than $\Lambda-1\ge99$ apart. So all changes are made in one partition with knots in $\tilde S\cup\mathcal A$. Its loss is at least $L_*$.
* Independence of the events at different centres is not used. Only $\mathbb E\sum_i\sqrt{r_i}1_{A_{e_i}}$ is needed.
* The proof that centres are far apart is right in both cases. The points $e'$ and $e'+\frac12$ are outside the excluded gaps.

### 2.3 Lemma 11 (a), long bins

* *$I\subset[-H,H]$.* The difference of the means is $\int\tilde f'\psi$ with a hat function $\psi$ of height $1$ and integral $\frac\lambda2$. $I\subset[-2\lambda,2\lambda]$ holds because $A<-41$. The error is at most $2\epsilon\lambda$. The slopes are at most $0.3$ and $0.5$ also for $|A|$ or $|z|$ beyond $\Lambda$. $13>0.8$.
* *$I\not\subset[-H,H]$.* If $A<-H$, then $I\supset[-H,-1-\mu]$. Otherwise the right end is beyond $H$ and $I\supset[1,H]$. The bias of $I$ is at least the bias of the four pieces plus $2\cdot\frac H9\cdot(\frac H{32})^2$, for every $\tilde f$ outside. The new squares are at most $K|I|\le\frac{2KH}h$. $H^3$ wins because $h$ is fixed and $H\to\infty$. This step is correct. The number $n_0$ depends on $h$, so on $f$.

### 2.4 Lemma 11 (b) to (e)

* (5.1): the parts are $0.2472$, $1.2\cdot10^{-4}$ and $3.2\cdot10^{-4}$. The sum is $0.2476$, so $0.2490$ leaves room for $\epsilon$ and $\mu$.
* (5.2): the minimum is $0.1158$ at $x(1+x)=2\theta$. With a neighbour above $-0.05$ it is $0.1371$ with the constants in the text. $0.1335<0.1370$ is safe.
* (e): the errors are multiples of $|g|$. $4.05-5.2<0$, and $0.052\ge\frac1{20}$. Both signs of $g$ and $g'$ are covered, also when both are on the same side of $0$.

### 2.5 Lemma 12, step 1

* The density ratio is exact for the law of the configuration in the block. Its logarithm is $-\frac{(N-nP)^2}{2n}+O(1)$ with the errors stated, and all are $O(1)$ for $P$ of order $n^{-1/3}$.
* Only a lower bound for the probability of an event is transferred. No expectation is transferred, so no de-Poissonization of the loss is needed. $A'_e$ depends on the configuration in the block only, and on it $|N-nP|\le\sqrt{nP}$.

### 2.6 Lemma 12, steps 2 and 3

* Step 2 holds for all $\mathfrak m\ge(1-\epsilon)\varkappa$. Each interval contains an integer, and $N\ge0$ because $\mathfrak m\ge2\sqrt{\mathfrak m}$ for $\mathfrak m\ge4$. So the bound is uniform between $O(1)$ and many observations.
* Step 3: the generator of $e^{\lambda y}$ is right on both sides, $0.4\lambda^2-B\lambda=0.2\lambda^2>0$. The generator of $\psi$ is exactly $-g-B(h_1-2y)$ on both sides. $\psi\ge-2jh_1$ at the stopping time. $j\le\frac{y_0}{c_3\sqrt\varkappa}$ is the place where $G\le C_0n$ enters. The two bounds combine to $\frac{y_0}{4h_1}$.
* Exact simulation of the jump process on both sides, with $B=100$, $\varkappa\in\{0.05,1,30\}$, $j\in\{10^{-5},3\cdot10^{-6}\}$, $g\in\{0.95,1.05\}$, $y_0=c_3\sqrt r$. The probability was at least $3.9$ times the claimed bound in all 24 cases. The tight side is the right one.

### 2.7 Lemma 12, steps 4 and 5

* Step 4: the curve has slope at least $\frac5\varsigma=5000\ge B$ on the first piece. A tube of width $\min(\frac{h_0}2,\zeta)$ gives conditions 1 to 3 up to $\Lambda$.
* Step 5: the conditional mean is $q\frac{nP-N}{n(1-P)}$ with $q$ the mass, that is at most $\frac{2\zeta M\rho t}{1-P}$ in natural units. The sum over dyadic ranges is right. This works for every configuration in $A'_e$, so the factor $\frac12$ multiplies. Lemma 0 with $r=1$ is enough and was checked.
* The product is $c\cdot(c\sqrt r)^2\cdot\frac12=c_4r$. With the gain $\sqrt r$ this is $r^{3/2}$, and (iii) gives $(nG)^{-1/2}$.

### 2.8 Numerical tests of the statements

* *Lemma 11.* An exact dynamic program on 800 random paths that satisfy conditions 1 to 3, with uneven meshes and clusters, $r$ between $10^{-9}$ and $10^{-5}$, $\epsilon\in\{0,0.01,0.05\}$, and $\tilde f$ constant, decreasing or random outside $[-H,H]$. There was always a knot with $|t|\le\varsigma$ and none with $\varsigma<|t|<1-\varsigma$. The least gain was $7.2$ times the claim $\frac{c_3}{10}\sqrt r$. The neighbours were always near distance $1$, so these paths do not reach the narrow case $x\approx0.5$ of (d). That case rests on the hand computation.
* *Theorem 2 with uneven menus.* $f=\frac12+x$, $n=10^3$, 40 samples, the loss compared with the grid of width $\frac1{16n}$. The table shows $\sqrt{nG}$ times the mean excess. Standard errors are 3 to 7 percent. Every menu is worse than the equal one at the same $G$, and no row falls to $0$ in this range. This is a check, not a proof.

| menu | $G=10$ | $40$ | $160$ | $640$ | $1280$ |
|---|---|---|---|---|---|
| equal | .31 | .24 | .20 | .15 | .12 |
| random uniform | .40 | .38 | .26 | .21 | .15 |
| $(i/G)^3$ | .50 | .36 | .27 | .24 | .20 |
| half in an interval of length $.02$ | .48 | .37 | .31 | .25 | .21 |
| $\sqrt G$ clusters | .84 | .65 | .67 | .75 | .89 |

### 2.9 The simulation in the repository

* `excess.cpp` computes what the text says. The samplers, the distribution functions, the bias $\frac{\beta^2w^3}{12}$, the bins $(i,j]$ and the nesting are right.
* The first run, `0 10 12 60 1`, was repeated and agrees with `excess.csv` in every digit. The table agrees with the file. The products $G\,\mathbb E(L_G-L_{2G})$ agree.
* The limit of $9n^{-1/3}$ on the bins does not bind: for $f=2x$, $n=10^3$, seven levels, the output without it is the same in every digit.
* `margins.py` reproduces `margins.txt`.
* The ratio $0.99$ to $1.89$ is right: the integrals are $0.989$ and $\frac{2^{5/2}}3=1.886$.

### 2.10 Statements around the theorem

* The lower half of the corollary follows, since the grid has $G+1$ points.
* The range cannot be extended to all $G$: $\frac{n^2}G\ll(nG)^{-1/2}$ if and only if $G\gg n^5$. This is right, given Theorem 3(b).
* The words "fixed in advance" are needed, as the text says.

## 3. Not checked

* Theorem 1, Theorem 3 and sections 2 to 4, except Lemma 0 and (2.1).
* `algebra.py`, which concerns Lemmas 2, 3 and 8. It was read quickly and not run.
* The other five runs of `excess.cpp`.
* The textbook facts that are quoted: the maximal inequality, Rosenthal, Doob, the functional limit theorem.
* The value of any constant. No attempt was made to see how small $c$ is.
