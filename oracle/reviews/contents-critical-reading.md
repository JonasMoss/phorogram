# Second reading: the Lean statements for index 3/2, and the repaired parts of the two notes

*Second reading by an AI agent.*

I read two things:

1. all definitions in `lean/TameBins/CriticalUnit.lean` and `lean/TameBins/CriticalInterface.lean`, against the definitions and lemmas that they use;
2. the parts of [contents-high.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/contents-high.md) and [contents-critical.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/contents-critical.md) that were changed after the two referee reports: in the first note Proposition A1, hypothesis (C) and Lemma E, in the second note sections 3 and 5 to 8.

I built nothing in Lean. "True" below means that I have a proof on paper, or that I checked the proof in the notes.

## Verdict

- **Lean statements.** I found no false statement and no statement that is too weak for its use. All 18 statements to be proved can stay as they are.
- **Changed parts of the notes.** Correct. I found no gap. There are four small places where the text should be changed (findings 1 to 4), and none of them touches a Lean statement.

## Findings

### Errors and gaps

None.

### 1. (small) The interval $I$ can be a single point

*Where.* contents-high.md, Proposition A1, order of the constants: "$d\le\frac14$ is so small that ... Put $I=[2d,1-2d]$."

*Problem.* For $d=\frac14$ this is $I=\{\frac12\}$. `tube_limit` and `tubeRate_lim` ask for $l<r$.

*Repair.* Take $d\le\frac18$. `UnitUnif` asks for $d\le\frac14$ only, so the Lean statement stays.

### 2. (small) $\varphi$ has two meanings in Theorem A and Proposition A1

*Where.* contents-high.md, sections 3 and 3.1.

*Problem.* In Theorem A $\varphi$ is the limit of $f(a_i+w_is)/f(a_i)$, so $\varphi(0)=1$. In A1 $\varphi$ is a density on $[0,1]$. Section 3.2 applies A1 to the scaled densities $\varphi_i$. Their limit is $\varphi/\int_0^1\varphi$, and not $\varphi$.

*Repair.* One sentence in 3.2: "$\varphi_i\to\varphi/\int_0^1\varphi$ in $C^1$, and A1 is used with this limit." In Lean this is right already: `unitFun` divides by the mass, and `cellLimit` has the factor $c/\log(1+c)$ and integral 1.

### 3. (small) The condition for the excess

*Where.* contents-high.md, Step 1: "excess $2e\le1$ of $P'$ for $\varphi$, if $\sigma'M\le c_0e$."

*Problem.* The factor $1+O(\sigma')$ also multiplies the term $eT^{-2}$. With $\mathrm{loss}_{\varphi_i}(P)\le(M+e)T^{-2}$ the change is $C\sigma'(M+e)T^{-2}$. The $M$ of the note may be small, so the condition as written does not cover this term.

*Repair.* "if $\sigma'(M+1)\le c_0e$". The order of the constants does not change.

### 4. (small) Remarks that are out of date

- contents-critical.md, sections 2 and 13, and contents-high.md, sections 10.2 and 11, say that the definitions have not been compiled. They are now in the two Lean files.
- contents-high.md, "What must be uniform in the density", says "Only `dens_tube` and `dens_robust`". The bound for the least loss must be uniform too. The item on $M$ says so, and it is `LeastUnif` in Lean.
- A1 ends with `UnitLaw` for $\varphi$, and `UnitUnif` with `UnitLaw` for $g$. The difference of the two rate integrals adds one more $\vartheta T^2$ to the error $8\vartheta T^2$ of the count. The sum is below $28\vartheta T^2$.

## The Lean statements

### On $[0,1]$

| Definition | True | Remarks |
|---|---|---|
| `Smooth01`, `C1Near` | | One-sided derivatives at $0$ and $1$, so values outside $[0,1]$ play no role. `H1Density` uses `deriv`, which agrees in the interior. |
| `TubeUnif` | yes | In `spot_sum` the bound on $n$ depends on $w$, $\varepsilon_0$ and the probability of the interval, which is 1 here. `dens_tube` adds $1/a$ and the number of end points, at most 2. The bound `hi` and the energy of $f$ do not enter. $l=r$ is allowed and harmless. |
| `RobustUnif` | yes | Same reason. $\beta_0$ depends on $w$ only. Negative $\beta$ are harmless, since `weakUps` increases with $\beta$. |
| `LeastUnif` | yes | Markov with `oracle_risk`, whose constant is $\int g'^2+2$. $M=(\lvert L\rvert+2)/\delta$ serves for all $n\ge1$. For $L<0$ there is no such $g$. |
| `moveBins`, `TransportGoal` | yes | See below. |
| `UnitUnif` | yes | This is A1 with all constants before $g$. That $\sigma$ and $N_0$ come after $d,e$ in the proof does no harm, since all four depend on $\varphi,\varepsilon,\delta,K$ only. |

**`TransportGoal` for $n=0$ and for large $\vartheta$.** For $n=0$ all masses are $0/0=0$, and the two losses are $\int g^2$ and $\int\varphi^2$. The formula for the loss of a bin still holds, with count $0$, so the bound holds. `sizeCount` at $k=0$ counts all empty bins, and `moveBins` is injective on bins in $[0,1]$, so these numbers agree. If $\vartheta>1$, then $1-\vartheta<0$ and the lower bounds are trivial. The infimum in `oracleLoss` compares because $S$ is a bijection of the partitions. The gap bound uses that $S'=g/\varphi(S)$ has a small Lipschitz constant.

A small numerical check with $\varphi=c/(\log(1+c)(1+cs))$, 3000 observations and 400 random partitions for each perturbation: for perturbations of relative size $0.1$, $0.01$, $0.001$ the relative change of the loss was at most $0.61$, $0.099$, $0.013$, and the relative shift inside a bin divided by its length was at most $0.040$, $0.0039$, $0.00039$. Both go to zero with the perturbation, as the statement says.

### On the line

| Definition | True | Remarks |
|---|---|---|
| `step`, `cellLeft`, `cellLen`, `strip` | | Right for all four kinds of ends. The cell is $[t_0,\sqrt2t_0]$ in the distance. |
| `CellGoal` | yes, given (C) | The error is relative to the bins in the cell. $\Lambda$ may be taken positive, which excludes $n=0$. Far cells lie in $D$, since $f>0$ there. |
| `cutCost`, `CutIn` | | $n^2\cdot$`cutCost` is the split cost (1), with the right sign. `CutIn` covers the second cut of a bin that contains both ends of the window, since $r=u+w$ is allowed at $v=u$. |
| `WindowCut` | yes | The constant $\kappa$ comes after $\delta$, as it must, since it depends on the bound for the least loss. The second $\delta$ pays for A1 and for the number of observations in the window. The cut points must be in $D$, and this is assumed. |
| `CutArm` | yes | See below. |
| `NoCross` | yes | Lemma D with $y=\frac12e^{-v}$. `Icc b.1 b.2` includes a bin that starts or ends exactly at the pole, and Lemma D covers $l=0$. The cuts at $\pm y$ lie between two knots of the fit, so they are in $D$. |
| `cellLimit` | | $c=\sqrt2-1$ for $\sigma=1$ and $c=1/\sqrt2-1$ for $\sigma=-1$, at infinity and at poles. The integral is 1 and the factor is positive in both cases. |
| `CellShape`, `CellFlat`, `CellSize` | yes | $\theta\to1$ and $\psi'/\psi\to0$ for finite $p_*$. Values on a cell are within a factor $\sqrt2+o(1)<2$. |
| `lastCount`, `mass₀`, `weightOf`, `BoundD` | | At $k=0$ all occupied bins and the mass 1. `borelMass 0` is $0$, so `mass₀` is needed. |
| `TailGoal` | yes | Lemma 3. $f$ cannot vanish on the window by `FlatOn` and $q>0$, so the window is in $D$. |
| `RowGoal` | yes | For $J=0$ both sides are $0$. The integer $J$ may depend on $n$, since $\Lambda,v_0$ come first. |
| `RangeGoal` | yes | See below. |
| `CriticalLaw` | yes | |
| `ProfileHigh`, `LawsHigh` | yes | `lawOf` has a special value at $p=1$ only, and this is not near $\frac32$. |

**`CutArm`, both directions.** At infinity all $l<v<r$ are allowed, also intervals that reach over poles or to the other end of the line. This is right: Lemma C uses only the maximal inequality for intervals with one fixed end, for an arbitrary density, and the negative term in (1). At a pole the condition `e.z ∉ Icc l r` gives $l>z$ for $\sigma=1$ and $r<z$ for $\sigma=-1$. The far end may then reach over other poles. This is covered too, since there the length is bounded below, the expected count is at most $n$, and $v/\psi(v)\to0$. End points at an observation do no harm: the counts of half-open intervals are limits of the generic case. So the reflection of the line is allowed.

**`RangeGoal`, order of the quantifiers.** The start $a$ may depend on $\Lambda$. This is weaker than Lemma 6, where $a\ge u_*$ with $u_*$ from $f$ only. It is enough: the proof of F2 chooses $\eta$, then $\Lambda,v_0$, then $a'>\max(a,v_0)$. The set $G$ comes before $\Lambda$, so one $\Lambda$ serves for all its ends. For $n=0$ the condition with $\Lambda\ge1$ forces $J=0$, and the bound of the number of bins holds with $R_0=0$. The bound `MeetD` for every $n$ is possible, since at most $n$ bins meet a set. The point $u=a'$ is in the strip and not in the open arm, and this is a null set.

**Do the statements fit together?**

- `CellGoal` follows from `WindowCut` with $\delta/2$, from `CutArm` and `NoCross` at $v$ and at $v+h$, and from `CellShape`. The scales agree: $q\asymp\psi(v)$, and the length of the cell is a constant times $e^{\rho v}$.
- `RowGoal` follows from `CellGoal`, `TailGoal`, `CellFlat` and `CellSize`.
- `CriticalLaw` follows from `RowGoal` and `RangeGoal`. `ProfileHigh` follows from `RowGoal` for `ex (5/4)` with `IsProfile.law`. `LawsHigh` follows from `ProfileHigh`.

While I read, the working tree already had files with proofs of `TransportGoal`, `TubeUnif`, `RobustUnif`, `LeastUnif`, `CellShape`, `CellFlat` and `CellSize`, and of the steps to `CellGoal`, `RowGoal`, `LawsHigh` and `ContentsLaw`. I did not build them. If they compile, only `UnitUnif`, `WindowCut`, `CutArm`, `NoCross`, `TailGoal`, `RangeGoal`, `ProfileHigh` and `CriticalLaw` rest on my reading.

**Points for the proofs, not for the statements.**

- `excess_of_near` asks for the whole `Budget`, and `LeastUnif` gives the first half. It has to be restated with this half for `WindowCut`, as the note says.
- `first_knot` and `last_knot` have a bound $\rho$ that depends on the density. In `WindowCut` it has to be uniform. The bound $c_0d^3$ from the slope gives this.

## The changed parts of contents-high.md

**Order of the constants.** Right. $a_0,\beta$ do not depend on $d$. $e$ depends on $a$ and $d$, and `tube_limit` needs this. The constant of `card_between` depends on $\beta$ and $\varphi$, and enters in $N_0$ only. There are seven events of probability at most $\delta/8$ each.

**Step 2.** Right. It uses the excess of $P'$ for $\varphi$ only.

**Step 3.** Right.

- The bound (3): in normal bins $c\,h\le CNL^2T^{-2}=CL^2T$, so the shift is at most $C\sigma'L^2T$. The Lipschitz constant $a^{-2}$ gives the first term.
- The interval $I$ is now the same for both densities, so `tube_limit` applies. This repairs finding 2 of the report.
- The count of the errors in (4) is $\vartheta$ each from `tube_limit`, `tubeRate_lim`, (3) and `dens_tube`, and one more from the choice of $d$. The sum is $5\vartheta$.

**Step 4.** Right. `contacts_card` holds with $D=S=\emptyset$: the slope condition holds on every piece inside an interval of the fixed division, since $\frac18\min|\varphi'|+\sigma\le\frac14|a_p|$. The term for the two ends is $[0,2d]\cup[1-2d,1]$, as the note says. Subtracting it from $\mathrm{ups}(P)$ leaves $\mathrm{ups}(P,I)$, and `TubeUnif` allows $I$ with or without its end points.

**Step 5.** Right. $\mathrm{ups}(P')-\mathrm{occupied}(P')\le9\vartheta T^2$, and then $2\cdot9+1+9=28$.

**The shapes.** The factors of $|\varphi'|$ on the two halves are $1.457$ and $1.373$, and $2$ on $[0,1]$. So two intervals are enough, and one is not.

**Hypothesis (C).** The new form covers both cuts. After the cut at $a_i+w_i$ the piece $[l,a_i+w_i)$ lies inside a bin of the near fit. This repairs finding 1 of the report. Theorem A follows as written. The error from the passage between $g$ and $\varphi_i$ is $O(N^{-5/6})$.

**Lemma E.** Right in both parts. Part 1 does not use near fits. Part 2 uses Lemma D with $y=v/2$: a bin with $l'<v<r'$ has $r'>2y$, so $l'>0$, and all intervals inside it have $l>0$. The failure probability $C/\lambda$ of Lemma D is below the bound of part 1. In the left side, case (i) needs $\bar p_1\ge1.38\bar p_2$, and the limit of the quotient is at least $2\log2=1.386$. This margin is small but enough.

## The changed parts of contents-critical.md

**Section 3.** Right. Lemma 1 needs $q\in(\frac12,r-1)$, which exists for $r>\frac32$. In Lemma 2 the sign of $\psi'/\psi$ and the two values of $c$ are right.

**Section 5.** Right. At most two bins have their last observation in $J$ and are not inside $J$. The constant is $h^{-1/3}=1.4236<\frac32$. The four parts of $EG$ are at most $\frac\eta4w$ each, and the order $\varrho\to K_\varrho\to\delta$ has no circle. Lemma 5 needs no independence.

**Section 6.** Right.

- Lemma 6 (2) holds for heavy and other critical ends. For small $n$ there may be no $u_{J-1}$. For large $n$ there is one, since $u_J\to\infty$.
- Lemma 6 (3): the exponent $r>\frac32$ makes $\sum j^{-2r/3}$ finite, and the case $p_*=\infty$ is covered by $r\le2$. The bound $4\Lambda u_J$ is right.
- In the proof of F2, $EG\le2\eta A$ for large $n$, so Markov's inequality gives $2\sqrt\eta$ as stated.

**Section 7.** Right. In the case $u_J>b_n$ one uses $\Lambda\ge1$, and this is assumed. The example gives $\frac23\kappa(c_0n)^{2/3}\log n$.

**Section 8.** Right. Lemma 7 takes $n\to\infty$, then $\eta'\to0$, then $\lambda_1\downarrow\lambda_0$, and $\Lambda$ depends on $\eta$ and $k$ only. The rest $I\setminus S$ is one interval with at most $h\lambda_1$ observations in mean, and this is fixed while $A\to\infty$. In Lemma 8 the exponent is $-\frac13-\frac1p=-1-\alpha$, and the part on $[0,1]$ is $p/(p-1)\le5$.

## Not checked

- Section 4 of contents-critical.md (Lemma 3), and Lemmas C and D, have their own reports. I read Lemmas C and D again for the comparison with `CutArm` and `NoCross`, and found nothing. I did not check the proof of Lemma 3 again, so `TailGoal` rests on the first report and on my check of the translation.
- The numerics and the line counts of the notes.
