# Referee report on stage 5 of phi-law-finite.md

Read as a new proof, commit c338cb4: (5.2) to (5.6), (6.1), Lemma 8, Corollary 10, the stage 5 plan and 9.3 in [phi-law-finite.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/phi-law-finite.md), and all statements in `phi-law-stage5.lean` (19 theorems, 8 definitions). I rederived the steps by hand and tested what was cheap (section 5). I did not build the Lean file.

## 1. Can the parts start?

| Part | Start? | Why |
|---|---|---|
| **A** | **Yes** | All seven statements are true as written. One small lemma should be added (section 3, item 1) |
| **B** | **Yes** | Both statements are true, and the count gives $\frac{K}{cw}\sqrt d$ as claimed |
| **C** | **Yes** | All four statements are true. $A\ge4$ is needed in the proof of 8(a) |
| **D** | **Yes** | All six statements are true, and A, B, C and stages 1 to 4 are enough. Watch the measurability (item 2) |

**I found no error in the proof of Corollary 10.** The repair for runs at the ends is right and complete. **One gap is in 9.3**, not in stage 5: a short bin that touches $0$ or $\ell$ has no bin behind it (section 4). It has the same cause as the old gap and a short repair.

## 2. The points that were asked

### (1) The exchange and (5.4)

**(5.2) and (5.2') are correct.** The two cubes on the left belong to different bins, because $a'\le i\le j\le z'$. I rederived (5.2') for $u$ of any sign.

**(5.3) is correct.** For $y\ge0$ either $y\le\frac{K}{\tau}(\dots)$ or $y\ge\frac{\tau\rho}{16}$, and two calm steps do not cross the gap.

**(5.4) is correct.** In detail:

* *The point $a$ exists.* $h\le\frac{d_1}2$ and $a_0$ has distance at least $d_1$. $\hat n\le h+\rho_2$ holds in both cases, $a'<p$ and $a'=p$.
* *Denominators.* $|u|\le\frac h2\le\frac{\hat n}2$, so $t-a\ge\frac{\hat n}2>0$. On the right $z-t\ge\frac34\rho_1$.
* *Squares.* $\frac{4y^2}{\hat n}\le\frac{4y^2}h\le\frac\tau8y$. This is where the growth of $h$ with $y$ is used.
* *Cubes.* $\hat n+|u|\le m+2h$, and the rise is at most $h(\rho_2+2h)^2$. With $c=\frac1{32}$ this is at most $\frac{\tau^2}{256}\bigl(2|u|+\frac{32}\tau y\bigr)=\frac\tau8y+\frac{\tau^2}{128}|u|$. The same $c$ gives $\hat\kappa\ge\frac34\tau$. So $c=\frac1{32}$ can be written into the note.
* *Penalty.* $\hat n\ge p-i\ge c_e\sqrt\delta$, since $a\le i$.
* *$\rho_2$ and $d_1$.* The only conditions on $\rho_2$ are $\rho_2\le c\tau$, and $\rho_2\le\rho_1$ later. $d_1$ enters only in $h\le\frac{d_1}2$, that is in the range of $u$ and $y$, so in $w,s_0,\delta_0$. So $\rho_2$ does not depend on $d_1$.

### (2) Lemma 8(b)

**Correct.** The points where an error could hide:

* *Cells down to two steps.* $\frac{D^2}{c^2\delta}\ge\frac14$ gives $\delta\le\frac{4D^2}{c^2}$, so $\Delta\le\frac{10D^2}{c^2}$. The tails of the oscillation and (4.3), (4.3') are uniform in the number of steps.
* *$J'\ge4$.* $\frac D\Delta\ge\frac{c^2}{10D}$, so $c'=\frac1{100}$ is enough.
* *Independence.* The two cells and the three walks use disjoint steps. The start $y=K''(1+R)$ depends on the two cells only.
* *Powers.* $(1+y)(1+y)(1+y)^3$ gives $\mathbb E(1+R)^5$. The factors are $\frac\Delta w$ from the two sides and $(\frac\Delta D)^{3/2}$ from the middle. There are at most $\frac{6D}{\Delta^2}$ pairs of cells. The product is $\frac Kw(\frac\Delta D)^{1/2}\le\frac K{cw}\sqrt D$.
* *The reduction to $w\le K^{-2}$* is allowed, since twins with $w$ are twins with every smaller $w$.

### (3) Lemma 8(a)

**Correct.** The average is over the deterministic numbers $\mathbb Ex_k$ for fixed $\delta,M,S$, and the bins shorter than $\rho_N$ are among those shorter than $\rho_k$ for every $k\le N$. So $k$ may depend on $\delta,M,S$, and $\rho_N$ depends only on $e,\varepsilon$. Two details:

* $h-2\rho'\ge\frac h2$ needs $A\ge4$. Say it.
* $N-1\ge\frac A{\varepsilon'}$ in place of $N\ge\frac A{\varepsilon'}$. For the rounding it is easiest to fix $\rho_k=\frac{h_k}{2A}$ and $H_k=\lfloor h_k/\delta\rfloor$. Then `flat_step` applies as soon as $\delta H_k\ge\frac{h_k}2$ and $\delta\le\rho_N$.

### (4) Corollary 10

**All cases are covered.**

| Situation | Where |
|---|---|
| Slope or $\lambda_p$ above $Y$ | (i), on every path |
| Both bins shorter than $\rho_1$, also if one of them is not shorter than $\rho_0$ | (ii) |
| One bin at least $\rho_1$, $\lvert\kappa_p\rvert<\tau$ | (iii) |
| One bin shorter than $\rho_0$, the other at least $\rho_1$, $\lvert\kappa_p\rvert\ge\tau$ | (iv) to (vi) or the mirror image |
| The run begins at $0$ and is short | (iv), `start_rare` |
| The run begins at $0$ and is longer than $d_1$ | (vi). (5.4) needs only a point of the chain at distance $d_1$, and this may be $0$ |
| Runs at both ends at once | Two different knots, one in `start_rare` and one in `finish_rare` |
| The chain is one single run | There is no bin of length $\rho_2$ or more, so all knots are in (ii) |
| No interior knot | The sum is empty |

*Counts.* In (iv) $p$ is the first point with a right bin at least $\rho_1$, so there is at most one. In (vi) for $p<p'$ the left neighbour of $p'$ is at or behind the right neighbour of $p$. So the left neighbours have distance at least $\rho_1$ too. In (v) the bin on the right of $p$ is at least $\rho_1\ge\rho_2$, so the cluster is isolated.

*Order of the constants.* No circle. $\rho_2$ comes before $d_1$, and this is exactly what (5.4) allows. $\varepsilon_2,\varepsilon_3,\eta$ depend only on $\varepsilon,Y,\rho_1$. Use one $\rho_2$, the smaller one of the left and the right run.

*Lemma 8(c)* is correct. The gap of the first version is closed.

### (5) `start_rare` and `finish_rare`

**Correct.** It looks surprising that $p=0$ is included, since then the first bin itself is long. But the claim is right: a path that begins at $W(0)$ and stays on one side of a line through this point up to the distance $\frac\rho2$ is rare. So for small $\delta$ the optimal chain has short bins next to $0$. The simulation shows this decrease (section 5).

* The slope may depend on the path. $|s|\le Y$ and one barrier with drift $\pm Y$ cover all slopes at once. This gives the factor $2$.
* `one_side` measures the distance to the nearer end. So it covers both ends.
* No parity of $M$ is assumed. For odd $M$ the cells at the end begin at $M-1$.
* If $\delta M<\rho$, the event is empty.

### (6) The Lean statements

All are true as written. The edge cases that I checked:

* `exchange`: $a=0$, $z=M$, $i=j$ and $t\in\{i,j\}$ are allowed. $\frac{e\delta}{\delta(t-a)}=\frac e{t-a}$ is the penalty in `finCost`.
* `peak_of_cluster`, `twin_of_cluster`: vacuous for $\rho>Y$. $w\le\delta i$ in `Twin` holds with $w\le\rho$, by the outer bin.
* `twin_of_run_left`: $a\le i$ follows from $a\in P$ and $a<p$. $w\le\delta i$ holds with $w\le\frac{d_1}2$. For `twin_of_run_right` it holds with $w\le\rho_1$.
* `kink_steep`: the proof gives $\frac{1296}{Y^2}$ for the cubes and $\frac{12}{Y^2}$ for the squares. $M$ may be odd or $0$.
* `kink_short`: also for $\rho\le0$, then both sides are $0$.
* `twin_rare`: $X$ may be negative or not an integer. The order of $d$ and $\delta_0$ is right.
* `flat_step`: $\rho\le\delta H$ because $A\ge1$, so $v\ge x$. $H=0$ is excluded by $A\rho\le\delta H$.
* `run_left`, `run_right`: also for $p=0$ and $p=M$, with $a=p$, and for every $\rho$ and $\delta$.
* `shortKink_mono`, `shortKink_measurable`: true also for $\delta\le0$.

**Sufficient for the assembly: yes**, with `knot_shape` from stage 3 for the distance of the twins (item 1).

## 3. Remarks for Lean

1. **Add a small lemma to part A.** `twin_of_cluster` and the two run theorems do not say that the twins have distance at least $c_e\sqrt\delta$. `twin_rare` needs it, in `clusters_rare` and in (vi). State it once: if $[i,p]$, $[p,j]$ are neighbouring bins and $\delta(j-p)\le Y$, then $\frac{\sqrt e}{2Y}\sqrt\delta\le\delta(p-i)$, and the mirror image. It is one line from `knot_shape`. The proofs in A need it too.
2. **Events that are not measurable.** Mathlib's `lintegral` of a function that is not measurable is a lower integral. So $\int^-(f+g)\le\int^-f+\int^-g$ needs that one of them is measurable. The events in `start_rare` and `finish_rare` contain "for some $b$", and their measurability is not proved. In D bound the sum on each path by indicators of `toMeasurable gaussLaw E`. These sets are measurable and have the same measure. Then all sums can be split. The same trick saves the proofs for `twin_rare` and `calm_rare`.
3. *Unit intervals.* In (vi) `twin_rare` places $i$ in the unit interval and `calm_rare` places $p$. Use the interval of $i$ for the first and that of $p$ for the second, and count twice.
4. *One lemma for (5.4).* The inequality can be one lemma on real numbers with $c=\frac1{32}$ and $u$ of any sign. The test in section 5 is for exactly this lemma.

## 4. 9.3 with `clusters_rare`

**Right for interior short bins, with one gap at the ends.** `clusters_rare` has no condition on the net kink and none on the slopes. So the number of the knots with $n<B_1\sqrt\delta$, $n'\ge\rho_1$, $n_2>\rho_4$ is at most $\varepsilon\ell$ as soon as $B_1\sqrt\delta\le d$. With $\lambda_p\le Y$ the mass is at most $\varepsilon Y$, and Lemma 2 gives the rest. This is simpler than before, and $Y'$ is no longer needed.

*The gap.* If the short bin is $[0,p]$ or $[p,\ell]$, there is no bin $n_2$. This knot is in neither case, and it is not in an isolated cluster.

*Repair.* There are at most two such knots on each path, with $\lambda_p\le Y$. Their mass is at most $\frac{2Y}\ell$, which tends to $0$, since $\ell$ is chosen last (row 17). If 9.3 should hold for all $\ell\ge1$, use `start_rare` and `finish_rare`: the mean number is at most $2\varepsilon_3$ for small $\delta$.

## 5. Checks by program

* **(5.2)** on optimal chains of length $6$, $\delta=2^{-6}$ to $2^{-12}$, $e=1,0.1,0.001$, once with all odd points forbidden: about $1.7$ million random choices, no violation.
* **(5.4)** as an inequality for real numbers, with $c=\frac1{32}$ and $d_1$ down to $10^{-3}c\min(\tau,\rho_1)$: about $10$ million random cases, with $u,y$ also scaled down by $10^{-2}$ and $10^{-4}$. The change of the cost plus $\frac{19}{16}\tau y$ was at most $2.2\,(1+Y^2)(|u|+\sqrt\delta)$ at every scale. This tests the choice of $h$ and the terms for the squares, cubes, penalty and tax.
* **(5.4), (5.3) on optimal chains.** The hypotheses with these constants do not occur at feasible $\delta$. I looked at knots with a kink at least $0.3$, one bin at least $\frac14$ and one below $0.1$. There $|\kappa|\max_t\frac{W(t)-W(p)}{\sqrt\delta+|t-p|}$ for $|t-p|\le0.05$ was at most $2.8$, with no growth as $\delta$ falls. Only up to $83$ knots for each setting, so this is weak evidence.
* **Lemma 8(a)**, share of the length in bins shorter than $\rho$, $e=0.001$:

| $\delta$ | $\rho=\frac14$ | $\frac18$ | $\frac1{16}$ | $\frac1{32}$ | $\frac1{64}$ |
|---|--:|--:|--:|--:|--:|
| $2^{-8}$ | 0.224 | 0.061 | 0.008 | 0.001 | 0.000 |
| $2^{-10}$ | 0.294 | 0.134 | 0.029 | 0.003 | 0.000 |
| $2^{-12}$ | 0.289 | 0.177 | 0.070 | 0.010 | 0.001 |

  At fixed $\rho$ the value still rises with falling $\delta$. The data agree with the lemma but do not show the limit. $\delta=2^{-12}$ has only $28$ paths.
* **The ends**, $\rho=\frac14$, $Y=3$, $e=0.001$: the probability of the event in `start_rare` for $d=\frac14,\frac1{16},\frac1{64}$ is $0.60,0.28,0.17$ at $\delta=2^{-10}$. This falls by a factor of $2.2$ and then $1.6$ for each factor $4$ in $d$. The claim is $2$ for small $\delta$. For $d=\frac1{128}$ it falls from $0.58$ to $0.14$ between $\delta=2^{-6}$ and $2^{-12}$. For $e=1$ it is still $0.45$ at $\delta=2^{-12}$, because the penalty keeps the first bin long.
* **`flat_step`**, $Y=1$, $\delta H=10^{-3}$: an upper bound for the probability is $0.61,0.30,0.16$ for $A=4,16,64$, about $A^{-1/2}$.
* *Not tested:* Lemma 8(b) (the author tested it), Lemma 8(c) and Corollary 10 in the limit.
