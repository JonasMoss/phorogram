# Referee report A on `sparse-lean.md`: sections 1 to 3 and `DetGoal`

This report was written by an AI agent. It did not write the note.

Scope: sections 1, 2 and 3 of [sparse-lean.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/sparse-lean.md), and `DetGoal` with its definitions in [SparseInterface.lean](../lean/TameBins/SparseInterface.lean). I redid every step by hand. I also ran numerical tests, listed below. Sections 4 to 6 are not covered. I used P2 only for the question whether the hypotheses can hold together.

## Verdict

**The proof of section 3 is correct after two small repairs. `DetGoal` is true as stated.** No idea is missing, and no constant has to change.

* One definition in Lean is not the one of the note. In `Good.gap` the variable `a` is a **natural number** (finding 1). It should be real. `DetGoal` stays true with the present definition, but the proof of D5 in the note does not cover it word for word.
* An observation exactly at $r_0$ is not in $\Xi$. The note forgets it in D4(2) and D5(1) (finding 2).

| Part | Verdict |
|---|---|
| Section 1, constants and their order | correct |
| (2.1), S1, S2, S3, S4 | correct |
| D1 | correct |
| D2 | correct |
| D3 | correct |
| D4(1) | correct |
| D4(2) | correct after repair (finding 2), only if $b=0$ and $l=r_0$ |
| D5(1) | correct after repair (finding 2), only if $a=r_0$ |
| D5(2) | correct |
| D6 | correct |
| D7 | correct |
| D8 | correct |
| `DetGoal` | true as stated, but `Good.gap` should be changed (finding 1) |

## Findings

### 1. Error in the Lean definition: `a` in `Good.gap` is a natural number

*Where.* `Good.gap` has `∀ a, 0 ≤ a → a ≤ j * T + i * (B + 3) → …`. No type is given for `a`, and the bound has only natural numbers. So Lean takes `a : ℕ`. I printed the definition with types. It says `∀ (a : ℕ), 0 ≤ a → a ≤ j * T + i * (B + 3) → ↑(num Ξ (Icc ↑a …)) ≤ …`.

*Effect.* (G1) in the note is for all real $a\in[0,x]$. The Lean condition is weaker. So more blocks are good, and `DetGoal` says more than Theorem D of the note.

*Repair A (recommended).* Write
```lean
  gap : ∃ i < M, num Ξ (Ioo (j * T + i * (B + 3)) (j * T + i * (B + 3) + (B + 3))) = 0 ∧
    ∀ a : ℝ, 0 ≤ a → a ≤ j * T + i * (B + 3) →
      (num Ξ (Icc a (j * T + i * (B + 3))) : ℝ) ≤ 3 / 2 * (j * T + i * (B + 3) - a) + B
```
This is what the proof of P2 gives, since it treats all real $a$. So nothing is lost for `ProbGoal`.

*Repair B (keep the definition, change the proof).* `DetGoal` is true with natural $a$ as well. Here $x=jT+iG$ is an integer. For real $a\in[0,x]$ let $d=x-a$. Use the condition at $\lfloor a\rfloor=x-\lceil d\rceil$. This gives
$$\#[a,x]\le\tfrac32\lceil d\rceil+B<\tfrac32d+\tfrac32+B .$$

* *D5(1).* We need $\frac74(d+B)-\frac14\ge\frac32d+\frac32+B$. This holds if $\frac34B\ge\frac74$, so for $B\ge3$. The field `guard` with $\epsilon\le\frac1{50}$ forces $B\ge111$. For $B=1$ the inequality can fail, so the field `guard` is then really used.
* *D5(2).* The same $k=\lceil2(x-s)\rceil+B$ works. Let $m=\lceil x-s\rceil\ge1$. Then $\#(s,x]\le\lfloor\frac32m\rfloor+B$ and $k\ge2m-1+B$. And $\lfloor\frac32m\rfloor\le2m-1$ for every integer $m\ge1$.

### 2. Gap in D4(2) and D5(1): an observation exactly at $r_0$

*Where.* $R=(r_0,r_1)$ is open. So an observation at $r_0$ is not in $R$, and it has no point in $\Xi$. But it is counted in $N[r_0,\cdot)$. This has probability zero, but `DetGoal` is for every injective sample.

*D5(1).* The note says $N[a,w)=\#[V(a),x]$. The knot $a$ can be $r_0$ itself, since D1 only excludes $a<r_0$. If an observation is at $r_0$, then $N[a,w)=\#[0,x]+1$.

*Repair.* If $a>r_0$ the text is right. If $a=r_0$, then $V(a)=0$ and $c\le\frac32x+B+1$. As $x\ge jT\ge\epsilon Y>0$, we have $j\ge1$ and $x\ge T\ge4GM\ge16$. So
$$2A-\mu(1+A)\ge\tfrac74(x+B)-\tfrac14\ge\tfrac32x+B+\tfrac x4+\tfrac34B-\tfrac14\ge\tfrac32x+B+1\ge c .$$
The rest of the proof does not change. With natural $a$ (finding 1, repair B) the case $a=r_0$ has $d=x$, an integer, so there is no loss from rounding there.

*D4(2).* The bound $C\le K+2(2T+u)$ uses that all observations in $[l,e)$ are in $R$. This fails if $l=r_0$, which is possible only for $V(l)=0$, so for $b=0$.

*Repair.* Add the hypothesis $b>0$, or $l>r_0$, to D4(2). The only use is in D6(c), and there $b=jT\ge\epsilon Y>0$, so $l>r_0$.

No other place is affected. D1, D2 and D3 are about $N$, not about $\Xi$. In D4(1) only $c'=N[w,r)$ with $w>r_0$ is compared with $\Xi$. The knots of an alignment are in $R$ by definition.

*Alternative.* Add the hypothesis `∀ i, X i ≠ r₀` to `DetGoal`. It holds almost surely. It is not needed.

### 3. Remarks

1. **D6, statement.** Say that the new knot is the right end $r$ of the bin that was found. The proof gives this, and D7 uses it to go to the next bin.
2. **D7, one sentence is missing.** All occupied bins of $P$ with last observation in $(\tau_j,\tau_{j+1}]$ are found by the steps. Reason: such a bin has its left end at or after the first knot, since a knot is not inside a bin. It has its right end at or before the last knot. The knots in between are ends of the bins found, and each time the first occupied bin was taken.
3. **D8, the bijection in the other direction.** The greedy bins that contain a point of a calm block start at or after $\tau_{j-1}$ and end at or before $\tau_{j+1}$, because these are greedy points. This is D5(2), and it should be quoted.
4. **S3, second claim.** If $r_1=\infty$ it is empty. For $r_1<\infty$ first use $x''\uparrow r_1$, then $t(x')\ge t(r_1)$.
5. **What section 3 uses of the frame.** Also that $f>0$ on $R$, so that $V$ is injective there, and that $D$ is an interval. Continuity of $f$ is not used. $V$ is continuous because $f$ is integrable. The two kinds of frames ($r_1=\infty$, or $r_0=z$) are not used either.
6. **Fields that the proof does not use.** In `Constants`: `sites`, `right`, the second part of `block`, the third part of `apart`, and of `guard` only $B\ge1$ (with real $a$). Of `eps` only $0<\epsilon<1$. In `Large`: $E>0$. They do no harm. They tie the constants to those of `ProbGoal`.
7. **Finiteness in Lean.** `num`, `count` and `lastIn` use `ncard`, which is $0$ for infinite sets. All sets here are finite, since `marks` is the image of a finite set and `P` is a `Finset`. The sum `∑'` has finite support: `lastIn` is $0$ for sizes above $n$, and `sizeCount l` is $0$ for large sizes. These facts have to be proved first, or `tsum` is not usable.

## Check of the steps

**Constants.** The order $B,M,T,K,\mu_0,\nu,\mu,\delta$ works. Each choice uses earlier constants only. The choice of $\delta$: $\rho_\delta(u)\le6\delta^3u^{-3}$. So the four terms in (1.1) and (1.2) are at most $36C^2\delta^6u^{-4}$, $12C'\delta^3u^{-2}$, $6C^2\delta^3u^{-1}$, $12\delta^3u^{-1}$, with $C=\frac{K_1}\nu+2$ and $C'=3+\frac{K_1+1}\nu$. All are largest at $u=\nu$. We also have $\nu\le\frac1{24}$ and $\mu\le\frac14$, which the proofs use, and $2\nu<\mu_0$.

**S1, S2.** S1 is `ae_links`. In S2, `below (-X) (-x) = n - upto X x`, so $(x,i)\mapsto(-x,n-i)$ maps histograms to histograms and keeps the loss. The least losses over fits and over histograms agree almost surely. The step to left counts costs at most $\tau$, so $2\tau$ is right.

**S4.** The half-open bins $(s,t]$ are used correctly. Point 1 needs that $\Xi$ is finite, so that there is a first point after $s$. In point 2 the second case has $t>s+\frac12$ strictly, so the two cases exclude each other.

**D1.** $r-l\ge r-w$ and $y,c\le n$ give the bound $\frac{2n^2}{t(r)-t(w)}\le\frac{h^2}{16t(w)}$. This also holds for $r\ge r_1$, since only $y\le n$ is used and $Y-h\ge h$. Case 1: $c\ge\frac23y$ and $2y-c\ge\frac23y$, length $\le2t(w)$. Case 2: $c_0(c_0-2y_0)\le(E+y_0)(E-y_0)\le\frac{h^2}9$, and $-\frac14+\frac19=-\frac5{36}<-\frac18$. The point $z$ lies between $l$ and $w$, so it is in $D$. If $z=r_0$, then $[z,w)$ has $y=h$. Correct.

**D2.** The first observation at or after $a$ is in $[a,w)$. Its bin starts at or after $a$, since $a$ is a knot. The second numerator is $-c^2-2cc'+2cy'+2(c+c')y_1$, as claimed. The estimate $2cy'+2(c+c')A\le2c(1+A)(y'+c'+1)$ follows after division by $2c$ from $y'+A+\frac{c'}cA\le y'+A+c'A$. Nothing is assumed on $r$ beyond $r>w$, so bins beyond $r_1$ with foreign mass are covered. Correct.

**D3.** The old bins that end at or before $g$ and start at or after $r$ all have $V(r')<V(r)+\nu$, since $[g,e)$ is the first one that does not. So $y<\nu\le\frac12$, $c\ge1$, and the cost is not negative. In the case $V(e)-V(g)>\frac12$: $t(e)-t(g)\ge\frac12t(e)$, and $\frac1{t(e)}\le\frac1{t(e)-t(r)}=\frac\rho{t(r)}$. The case $g=r$ is allowed, since $t(r)>0$. Correct.

**D4.** $V(w)<Y$ gives $w<r_1$, so $w\in R$. If $r<r_1$, all observations in $[w,r)$ have $V\in[b,V(r)]$, so $c'\le K_1+2u$ by (G3). If $r\ge r_1$, then $c',y'\le n$ and $\rho\le\rho_\delta(\epsilon Y)$, and the condition is the first part of (3.3). In (2) $C\le n$, $u\le n$ and $C^2\rho+2u^2\rho\le3n^2\rho\le\nu$. And $e^{1/(2\delta)}\ge e\ge2$ needs $\delta\le\frac12$, which is assumed.

*Tolerance.* The three uses need $\tau$ below $\frac{h^2}{16n^2t(w)}$ with $V(w)=h$, below $\frac\mu{2n^2t(w)}$ with $V(w)\le(1-\epsilon)Y$, and below $\frac\nu{n^2t(r)}$ with $V(r)\le(1-\epsilon)Y$. All these $t$ are at most $t^*$. And $\tau_*$ is at most half of each bound. So (3.3) and $\tau_*$ cover all uses.

**D5(1).** Two cases for the knot. If $p$ is inside a bin, the bin is $[a,\cdot)$ and has all observations in $[a,p]$, also one exactly at $p$. If not, then $a=p$. An observation in $[a,w)$ is then exactly at $p$. The bin that contains it cannot start before $p$, so it is $[p,\cdot)$. In both cases the first occupied bin is $[a,a')$ with $a'>p$. So $V(a')\in(x,x+B+\nu)$, inside the gap. For $c=0$ no observation is in $[a,V^{-1}(\tau))$ either. The second use of D4(1) has $A'\ge3$. After $\tau$ the next point is more than $\mu_0>2\nu$ away. Correct up to finding 2.

**D5(2).** $s=0$ is a greedy point, so $s$ exists. For $\#(s,x]\ge1$: $k\ge2(x-s)+1$ gives $s+\frac k2>x$, and $\frac{B+1}2<G$. So $s'\in(x,x+\frac{B+1}2]$ is in the gap and $\tau-s'\ge\frac{B+5}2$. Then the bin from $s'$ is $(s',\tau]$. The case $\#(s,x]=0$ is also right. Here $s=x$ is allowed.

**D6.** (a) All points used are in $[b,b+2T]$: $t\le\tau_{j+1}<b+\frac32T$ and $\xi''<b+\frac74T$. If $\xi>s$, then $\xi\ne\xi'$, so (G4) applies. (b) $V(w)>s+\theta\ge V(a)$, so $w>a$. The margin is exact: $2\nu=\mu(2T+2)$. (c) $V(r)+\nu<t+\theta+3\nu\le t+\mu_0<\xi''$. The contradiction with S4(1) uses $1\le c_1<c$. (d) The new error is at most $\theta+2\nu$ on both sides. Correct.

**D7.** At most $K_1$ steps, since each bin has a point in $[b,b+2T]$. In step $i$ the error before the step is $2\nu i$, and $2\nu K_1+3\nu\le(2K_1+6)\nu=\mu_0$. Correct.

**D8.** $\tau_{j-1}<jT$ and $\tau_{j+1}\ge(j+1)T+4$, so the calm block lies in $(\tau_{j-1},\tau_{j+1}]$. A greedy bin with last point in it ends at or before $\tau_{j+1}<(j+\frac32)T\le T_1$. So it is in `Upto Ξ T₁`. A greedy bin that ends just after $T_1$ is not in the list. Its last point can be before $T_1$, but it is not in a calm block, so nothing is lost. Each family has at most one bin for each last observation. This gives the factor $2$, also after the sum over $k$. Correct.

## Comparison with `DetGoal`

| Note | Lean | Same? |
|---|---|---|
| $V$, $Y$, $\Xi$, $P_k$ | `place`, `Frame.total`, `marks`, `lastIn` | yes, also for $x<r_0$ (negative) and $x\ge r_1$ |
| far frame | `Frame`, with $\delta\in(0,\frac12]$ in `Constants.delta` | yes. Slightly more general than the two cases, harmless |
| (1.1), (1.2) | `late`, `early` in `Constants` | yes |
| (3.1) | hypothesis on `sampleMass` for all `a < b` | yes |
| (3.2) | `Large.error` ($\frac h3=\frac{\epsilon Y}6$), `Large.deep` | yes |
| (3.3) | `Large.late`, `Large.early`, `Large.double` | yes |
| different $V(X_i)$ | `Function.Injective X` | yes, since $V$ is injective on $R$ |
| (G1) | `Good.gap` | **no**, `a` is natural (finding 1) |
| (G2), (G3), (G4) | `some₁`, `some₂`, `few`, `apart` | yes. The divisions `T / 4` are real |
| $\mathcal J$ | `Inner` | yes |
| calm block $i$: $i-1,i\in\mathcal J$, blocks $i-1,i,i+1$ good | `Calm … j` with $i=j+1$: `Inner` for $j,j+1$, `Good` for $j,j+1,j+2$ | yes. The set is `Ico ((j+1)T) ((j+2)T)`, which is block $i$ |
| Theorem D | `∃ τ > 0, ∀ P, NearD … → ∀ l, Upto … → …` | yes. The $\tau$ may depend on the sample |

**True?** Yes, by section 3 with the repairs above. All hypotheses that the proof uses are there.

**Can the hypotheses hold?** Yes. Take $f(x)=\frac1{x\log x\,(\log\log x)^2}$ for $x\ge e^e$ and $0$ elsewhere, $D=\mathbb R$, $z=0$, $r_1=\infty$. Its integral is $1$. Choose $L$ with $n=\delta L(\log L)^2$ and $r_0=e^L$. Then $n\,xf(x)\le\delta$ for $x>r_0$, and $Y=\frac n{\log L}\sim\frac n{\log n}$. So `Large` holds with $E=4n^{2/3}$ for large $n$, since all its other left sides are exponentially small in $Y$. Samples with (3.1) and with calm blocks exist by P4, P2 and P3. So `DetGoal` is not empty.

## Numerical tests

Scratch programs, not kept.

| Test | Result |
|---|---|
| D1, both cases, 150,000 draws, exact rationals, (3.2) tight, $E$ up to $\frac h3$, extreme counts | largest change of cost is $-6.7$ times $\frac{h^2}{16t(w)}$. The lemma needs $-1$ |
| D2, 150,000 draws, exact rationals, condition tight, $c'$ and $y'$ up to $1000$ and not related | largest change is $-2.0$ times $\frac\mu{2t(w)}$, needed $-1$. The bracket reaches $0.97$ of its bound |
| D3, 150,000 draws, exact rationals, condition tight, 0 to 3 old bins between $r$ and $g$, both cases for $V(e)-V(g)$ | largest change is $-1.96$ times $\frac\nu{t(r)}$, needed $-1$ |
| S4, 40,000 sets on the lattice $\frac1{12}\mathbb Z$ with many ties, against a direct search | no failure |
| D5(2), 20,000 sets that fill the guard (G1) almost completely, $B\le3$, with real and with natural $a$ | $\tau_j$ is a greedy point in all cases. The count never exceeds $k$ |
| D5(1), the inequality $2A-\mu(1+A)\ge c$, $\mu=\frac14$, for $B<8$ | holds for real $a$. With natural $a$ it fails for $B=1$ only |
| D5 to D7 together, best fit by a shortest path over about $10^4$ places | see below |

*The last test.* I took $n\,tf\equiv\delta$ and two good blocks with $T=16$, $B=1$, $M=1$. The fractional parts modulo $\frac12$ of the points were spread so that (G4) is almost tight. $\nu$ and $\mu$ are those of section 1, and $\delta$ is almost the largest value with (1.1) and (1.2), about $5\cdot10^{-6}$. The places include all half integer shifts of the observations with offsets of the order $\delta$, $\nu$ and $\mu_0$. In 56 samples with 591 greedy bins between $\tau_0$ and $\tau_1$ the best fit had the same bins every time. The ends differ from the greedy ends by at most $18\delta$, which is at most $0.043$ of the allowed error $2\nu i$. With (G4) violated on purpose for some pairs, 2 of 56 samples had a disagreement. So (G4) is needed.

*Limits.* The last test does not use the full constants of section 1. With $\epsilon\le\frac1{50}$ they need $B\ge111$. It has no mass beyond $r_1$ and no bins from the left of $r_0$. These cases are covered by the tests of D1, D2 and D3 one by one.

## Can this be formalized as it stands?

Yes, after these changes.

**In `SparseInterface.lean`:** in `Good.gap` write `∀ a : ℝ, 0 ≤ a → …`. Nothing else has to change in `DetGoal`. If the file must stay as it is, use repair B of finding 1.

**In the note:**

1. D4(2): add "$b>0$".
2. D5(1): add the case $a=r_0$, with $c\le\frac32x+B+1$ and $x\ge T\ge16$.
3. D6: say that the new knot is the right end $r$ of the bin.
4. D7 and D8: add the sentences of remarks 2 and 3.

*Later:* the repairs are in the note, and `Good.gap` has real numbers now (repair A).
