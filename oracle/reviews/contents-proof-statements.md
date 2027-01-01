*By an AI agent.*

# Check of the Lean statements for the contents law, index below 3/2

This agent wrote neither the note nor the statements. Scope: `ProfileInterface.lean` and `ProfileLawInterface.lean` against [contents-proof.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/contents-proof.md), with `chain_goal`, `few_goal`, `Sparse.frame_goal`, `sample_le`, `err_fail` and `sparse_law` as they are in Lean.

## Verdict

One statement is **false as written**: `BlockGoal`, because of the junk value `decay M 0 = 0` at `h = 0`. The repair is `0 < h`. All other statements are true. `MeasGoal` is true but too weak for `StableGoal`. One link is missing before `ErrorLawGoal`: the independence of the stretches. After that the chain closes.

"True" means: checked on paper against the refereed proof and the elaborated types. No goal of the table was proved in Lean.

| Goal | True as written | Follows from the note | Strong enough for the next goal |
|---|---|---|---|
| `NoTieGoal` | yes | yes, Proposition 3 | yes |
| `MeasGoal` | yes | yes, Lemma 1 | **no**, not for `StableGoal` (finding 2) |
| `StableGoal` | yes | yes, Lemma 5 | yes. The form with `a = 0` is enough (finding 3) |
| `BlockGoal` | **no**, false for `h = 0` (finding 1) | yes, if `0 < h` | yes, if `0 < h` |
| `ErrorLawGoal` | yes | yes, Proposition 11 with report B, repair B | yes |
| `ManyGoal` | yes | yes, Lemma 11a | yes |
| `ProfileGoal` (`IsProfile`) | yes | yes, Proposition 13, Lemmas 14 and 15 | yes |
| `LawsGoal` | yes | yes, Lemma 16 | yes |
| `TailsGoal` | yes | yes, section 6 | yes, with a small lemma (finding 4) |
| `LowContentsLaw` | yes | yes, section 7 | last goal |

## Findings

### 1. (error) `BlockGoal` is false for `h = 0`

*Where.* `∀ h, 0 ≤ h → n ^ 2 * decay M h ^ 2 + 2 * decay M h * (2 * n + 1) ≤ 1 / 16 → ...`.

*Why.* `decay M 0 = (exp 0 - 1)⁻¹ = 0⁻¹ = 0` in Lean. So the condition on `h` holds for `h = 0` and every `n`, but it is meant to say that $h\ge C\log n$. With `h = 0` the field `Block.right` only bounds the number of points at the one place $b+T$, $T=2G+1$. So the goal has no guard on the right. Lean confirms that `BlockGoal` implies the first claim of Proposition 8 for all $b$ with $b+T<Y$ and no guard.

*Counterexample.* Let $D=[0,1]$, $z=r_0=0$, $r_1=1$, $\theta=\frac Mn$ and $f(x)=\theta x^{\theta-1}$ on $(0,1)$, zero elsewhere. This is a density, decreasing on $(0,1)$, with $V(x)=nx^\theta$, $Y=n$ and $nxf(x)=Mx^\theta\le M$. So `Frame` and `AntitoneOn` hold. Take $M=3$, $B=1$, $u_0=24$, $G=63$. These satisfy `Sizes`. Put $b=n-T-1$ and

* $n-K-1$ points at equal distances of about $1.1$ in $(0,b)$,
* one point $\sigma=b+G+\frac12$,
* $K$ different points in $(b+T,Y)$, an interval of length one,

with $n\approx11K$. All count errors are at most $E=K+T+2$. $h_1=3E$ and $2h_1\le b$ hold, and `Block` holds at $b$ with $h=0$. The place of $\sigma$ is $x_\sigma\approx e^{-(G+3/2)/M}\approx5\cdot10^{-10}$, whatever $K$ is.

Suppose that a near fit has a bin that holds $\sigma$ only. Let $a$ be the right end of the occupied bin before it. That bin ends before $\sigma$, so it does not meet the $K$ points, and the first step of Lemma 6 gives $V(a)\le b+B+4+u_0$ without a guard on the right. So $a\ll x_\sigma$. Replace everything between $a$ and $1$ by one bin, with height $\bar H=\frac{K+1}{1-a}$. Compare the two costs bin by bin. The part of $[a,1)$ to the left of the $K$ points loses at least about $\frac14x_\sigma\bar H^2-\frac{8M^2}{\bar Hx_\sigma^2}$, and the bins to the right gain at most $\sum\frac{y_i^2}{d_i}\le\frac{(G+2)M}{x_\sigma}$. So one bin is better by a fixed amount as soon as $(Kx_\sigma)^2$ is large against $4M(G+2)$. Then every fit close enough to the least loss has `lastAt f r₀ r₁ {σ} X P 1 = 0`, and `BlockGoal` says 1.

*Numerical check.* A dynamic programme over a grid of knots, with both sides of each point, and the $K$ points in 10 equal lumps:

| $M$ | $G$ | $x_\sigma$ | $K$ | observations in the bin of $\sigma$ |
|---:|---:|---:|---:|---:|
| 3 | 62 | $6.4\cdot10^{-10}$ | $1.6\cdot10^{7}$ | 1 |
| 3 | 62 | $6.4\cdot10^{-10}$ | $1.6\cdot10^{9}$ and more | $K+1$ |
| 5 | 103 | $8.4\cdot10^{-10}$ | $1.2\cdot10^{7}$ | 1 |
| 5 | 103 | $8.4\cdot10^{-10}$ | $1.2\cdot10^{9}$ and more | $K+1$ |

*Repair.* `0 < h`. For $h>0$ `decay M` is positive and decreasing on $[h,\infty)$, and Lemma 6 works as written. The second use of $h>0$: one tolerance has to serve all $b$, so $w-z$ must be bounded, and this comes from $V(w)<Y-h$. The other `decay` in the goal is safe, since $h_1\ge3E>0$. So `0 < E` must stay.

*With `0 < h` the rest is right.* I checked:

* `S` is arbitrary outside of $(0,Y)$. All ends of the bins in `Pack₀` lie in $[\sigma,\sigma']\subset(0,Y)$, and there `S` is the inverse of the scale, because the scale is injective on the region. That $z$ is not subtracted does not matter, only increments occur.
* An observation exactly at $r_0$ is not in `marks` (`seg` is open). It adds one to the count in the first gap, and the margin there is at least 5.
* Observations to the left of $r_0$: a bin that starts there ends before $2h_1\le b$ (`no_cross`). For the place $a$ use $\max(a,r_0)$, as in report A. $r_0\in D$, since $D$ is closed.
* Bins that reach beyond $r_1$: there $\min(V(r),Y)-V(w)>h$, and the count bound $n$ is used.
* `Block` uses `Ico`, `Ico`, `Ico`, `Icc`, `Icc`. They fit together, a point at $b$ is excluded by `before`.
* If a sample has observations outside of $D$, there is no fit and the claim is empty.
* `Between` fixes the list, so "for all `cs`" is right.

### 2. (gap) `MeasGoal` is too weak for `StableGoal`

*Where.* The step from `NoTieGoal` and `MeasGoal` to `StableGoal`.

*Why.* `MeasGoal` says that $\{x:\mathbf c\text{ is the only best list}\}$ is measurable. For Lemma 5 one needs $\Pr(\kappa_0<\kappa)\to0$ as $\kappa\to0$. These sets decrease to a null set, but `gapLaw` of a set that is not known to be measurable is an outer measure, and it need not be continuous along decreasing sets. So something measurable with a quantity in it is needed: the gap $g$, or $\kappa_0$.

*Repair, recommended.* Replace `MeasGoal` by a deterministic statement that is local in the points. It is Lemma 4 with the points allowed to move as well:

```lean
/-- The points `x 0, ..., x N` as a sequence. -/
def pad {N : ℕ} (x : Fin (N + 1) → ℝ) (k : ℕ) : ℝ := if h : k < N + 1 then x ⟨k, h⟩ else 0

/-- **Local stability** (Lemmas 1 and 4). If the points move a little and the scale changes a little,
the best list stays the only best list. -/
def LocalGoal : Prop := ∀ lam : ℝ, 0 < lam → ∀ (N : ℕ) (cs : List ℕ), 1 ≤ N →
  ∀ x : Fin (N + 1) → ℝ, StrictMono x → OnlyBest (model lam) (pad x) N cs →
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ x' in 𝓝 x, ∀ S,
      Close κ (Icc (x' 0) (x' (Fin.last N))) (model lam) S → OnlyBest S (pad x') N cs
```

*Why it is true.* Let $\varphi$ be the piecewise linear map with $\varphi(x_k)=x'_k$. It carries packings to packings with the same counts. It changes each length $r-l$ and each increment of $S$ by a factor near 1. A cost is $\frac{c(c-2(r-l))}{S(r)-S(l)}$, so it changes by at most $\eta|{\rm cost}|+2c\,\eta\frac{r-l}{S(r)-S(l)}$, and the last fraction is bounded. The sum is the estimate in the proof of Lemma 4, uniformly in the packing. No compactness is used.

*What it gives.* (a) The set in `MeasGoal` is open. I proved `LocalGoal → MeasGoal` in Lean, in a few lines. So the rational fractions in the proof of Lemma 1 are not needed for this. (b) The set of $x$ that have a neighbourhood on which $\kappa=\frac1j$ works is open and grows with $j$, and by `NoTieGoal` the union has full measure. So $\Pr\to1$, which is what Lemma 5 needs. (c) The same estimate shows that $W_{\mathbf c}$ is continuous in the points. This is the measurability that `NoTieGoal` needs in Steps 1 and 3.

*Repair, smallest change.* Keep the idea of Lemma 1 and put the gap into the statement:

```lean
/-- `cs` is a best list, and every other list costs more by at least `g`. -/
def BestBy (S : ℝ → ℝ) (x : ℕ → ℝ) (N : ℕ) (cs : List ℕ) (g : ℝ) : Prop :=
  ∃ P, Pack₀ x N P ∧ counts P = cs ∧
    ∀ Q, Pack₀ x N Q → counts Q ≠ cs → packCost S P + g ≤ packCost S Q

def MeasGoal : Prop := ∀ lam : ℝ, 0 < lam → ∀ (N : ℕ) (cs : List ℕ) (g : ℝ), 1 ≤ N → 0 < g →
  MeasurableSet {x : Fin (N + 1) → ℝ | StrictMono x ∧
    BestBy (model lam) (fun k => if h : k < N + 1 then x ⟨k, h⟩ else 0) N cs g}
```

`OnlyBest S x N cs` is `∃ g, 0 < g ∧ BestBy S x N cs g` (checked in Lean). Here one also has to bound $W$ from above, by the cost of the packing with one bin.

### 3. (gap) `ErrorLawGoal`: independent stretches are missing

*Where.* The step from `StableGoal`, `BlockGoal`, `sample_le` and `err_fail` to `ErrorLawGoal` and `ManyGoal`.

*Why.* `sample_le` leads to `gapLaw`, a sequence of gaps. The proof needs three facts about the points of `gapLaw` that are not in Lean: the points in disjoint stretches are independent, each stretch has the same law, and the number of points in a stretch has mean $L$ and second moment $L^2+L$. `independent_regions` in `Count/Blocks.lean` is about counts in `poissonSample`, not about functions of the point set. Report B, finding 2, says the same.

*Repair.* One more statement, in the form of `poissonSample_le`:

```lean
/-- **Stretches.** The points in consecutive stretches of length `L` are independent copies of the
points in `(0, L]`. -/
def StretchGoal : Prop := ∀ L : ℝ, 0 < L → ∀ (m : ℕ) (p : (Fin m → Set ℝ) → Prop),
  Greedy.gapLaw {w | p fun i => (· - i * L) '' (Greedy.points w ∩ Ioc (i * L) ((i + 1) * L))} ≤
    Measure.pi (fun _ : Fin m => Greedy.gapLaw) {v | p fun i => Greedy.points (v i) ∩ Ioc 0 L}
```

It compiles, and `i` is `Fin m` with a cast to `ℝ`. It is true for every property `p`, measurable or not: given the points in the stretches, the rest of each `v i` is fresh, so the conditional probability of a measurable cover is one. Induction on `m` with `join` and `fresh` from `GreedyOrder.lean`, as in the proof of `poissonSample_le`.

On the right side everything is a product measure. $Z^k_I$, ${\rm edge}_I$ and $N_I$ are functions of one coordinate, and Chebyshev's inequality is about independent variables with one law. The guards that look out of the stretch are properties of all coordinates, which `p` allows. Use $m$ with $\beta_n+h_n\le mL$. `room` and `half` allow this, since they hold for every $C$.

*What this saves.* A shift of the places multiplies `model lam` by a constant, which `Close` absorbs. So `StableGoal` is needed for `a = 0` only, and its proof can use `poissonSample_eq` on $(0,L]$ directly:

```lean
def StableGoal : Prop := ∀ ε M L η : ℝ, 0 < ε → ε ≤ M → 0 < L → 0 < η → ∃ κ : ℝ, 0 < κ ∧
  ∀ lam ∈ Icc ε M, Greedy.gapLaw {w | ¬∀ σ ∈ Greedy.points w ∩ Ioc 0 L,
      ∀ σ' ∈ Greedy.points w ∩ Ioc 0 L, σ < σ' →
        ∃ cs, ∀ S, Close κ (Ioc 0 L) (model lam) S → Between S (Greedy.points w) σ σ' cs} ≤
      ENNReal.ofReal η
```

The present form with all $a\ge0$ is true too. It needs the stationarity of the points, which is not in Lean.

*Also needed, all inside of the proof of `ErrorLawGoal`:*

* constants: for each $M>0$, $B\ge1$ there are $u_0$, $G$ with `Sizes M B u₀ G`,
* the constant $B$ and the bounds for (H1) and (H2). `gap_fail` and `few_fail` have the same sums for `sampleLaw`,
* `Window` gives `Close κ I (model lam_I) S` with $\kappa\to0$, by `low`, `slow` and the formula for $S'$. A lemma of its own,
* the change of variables in `total`, for a function that is continuous on $[\varepsilon,M]$,
* $h=C\log n$ with $C>2M$. Then `room` gives the strict inequality `b + 2 * G + 1 + h < Y`.

### 4. (small) `lastAt`, `tallyAt` and the lemmas for `lastIn`

*Where.* The step from `TailsGoal` to `LowContentsLaw`, and Lemma 15 in `ProfileGoal`.

*Why.* `region_tol` (reflection), `region_count`, `two_le` and `frame_goal` are about `lastIn r₀ r₁`, the bins with the last observation in a region. The new goals use `lastAt f r₀ r₁ (Ioo α β)`.

*Repair.* No goal has to change. The places between $\alpha$ and $\beta$ are again a region. I proved this in Lean:

```lean
theorem between_seg (h : Frame f D n M z r₀ r₁ Y) (hM : 0 < M) (h0 : 0 < α) (hab : α < β)
    (h1 : β < Y) : ∃ a b : ℝ, r₀ < a ∧ a < b ∧ between f n r₀ r₁ α β = seg a b ∧
      ∀ (X : Fin n → ℝ) P k, lastAt f r₀ r₁ (Ioo α β) X P k = lastIn a b X P k
```

So all the old lemmas apply with these $a$, $b$. A window has $0<\alpha_n<\beta_n<Y_n$ for large $n$, by `start`, `long` and `room`.

### 5. (small) `BlockGoal`: the clause `1 ≤ k` can go

For $k=0$ both sides are 0: a bin with an observation does not have the count 0, and all entries of `cs` are at least 1. Both were checked in Lean. Then the clause is an equality of functions of $k$. The case "all bins" follows by summation over $k$: `allAt` is the sum of `lastAt` over $1\le k\le n$, and the sum of `cs.count k` is `cs.length`. This lemma is needed, since `ErrorLawGoal` has $k=0$ and `BlockGoal` has not.

### 6. (small) `TailsGoal`: one clause follows from another

`∃ C, ∀ᶠ n, β i n - α i n ≤ C * a i n` follows from the limit for `g = 1`, because `total 1 = β - α`. I proved the last equation in Lean (`Frame`, $0\le\alpha\le\beta\le Y$, by `Prob.spread`). `ProfileGoal` needs it too, where $|J_n|$ cancels. So the clause can be deleted.

## The chain, link by link

**`chain_goal` to `NoTieGoal`.** The forms fit. With $x=e^{y/\lambda}$ the energies are minus the derivative in the right end and the derivative in the left end, and force zero is the condition in `Chain`. The list runs from right to left, which does not matter for "different". The countable set of ratios gives a null set of points for each pair $i<j$. The parts in Step 2 have four types of ends. `Pack` has them already: the part from $(x_i,K')$ to $(x_j,K'')$ is `Pack x K'' (x j) K' (x i)`. So no new definition is needed. Missing in Lean, inside of this proof: a best packing exists (Lemma 1), there are no gaps (Lemma 2), and the fact on kinks for rational $\beta\ne0$, from `null_of_shift`.

**`NoTieGoal` to `StableGoal`.** Finding 2. The rest is there: the vector of the points number $i,\dots,j$ has a density, so null sets carry over. `Close` can be composed, and `model lam` is `Close` to `model lam₀` on $(a,a+L]$ uniformly in $a$, with the constant $A$ taken at $a$. `Close` with $\kappa>0$ makes `S` strictly increasing on the stretch, so no cost has a zero denominator.

**To `ErrorLawGoal` and `ManyGoal`.** Findings 1 and 3. $E=4n^{2/3}$ and $h_1=12n^{2/3}$ fit `start`: $2h_1=24n^{2/3}\le\alpha_n$. The clause with $\frac1{K+1}$ is right: a list has at most $\frac{N_I}{K+1}$ entries that are at least $K+1$. $e_k\le1$ holds because the mean of $N_I$ is exactly $L$. The exceptional set need not be measurable.

**To `ProfileGoal`.**

* *Examples.* $f_s(x)=\frac{c_s}{x\log^sx}$ on $[e,\infty)$, $z=0$, $r_1=\infty$, $r_0$ at $\lambda_n=2\lambda_1$, $1<s<\frac32$. All fields of `Window` hold. $Y_n$, $\alpha_n$, $\beta_n-\alpha_n$ and $Y_n-\beta_n$ are constants times $n^{1/s}$. So `start` needs $s<\frac32$, `half` needs $s>1$, and `room` holds for every $C$. `slow`: $|\frac{d\lambda_n}{dy}|=\frac su\to0$.
* *$\eta$ in place of $L$.* Enough. `Window` is monotone: it stays true for smaller $\varepsilon$ and larger $M$ (checked in Lean). So one window serves $(\varepsilon,M,\eta)$ and $(\varepsilon',M',\eta')$ at once, with the same $r_0$, if $2(1+\kappa)\lambda_0\le\min(M,M')$. For $\eta+\eta'<1$ there is a common sample with a near fit (`ae_links`), and $\kappa\to0$ gives $|e_k(\lambda_0)-e'_k(\lambda_0)|\le\eta+\eta'$.
* *Independence of $\varepsilon$ and $M$.* Take $\varepsilon_j=\eta_j=\frac1j$, $M_j=j$. The bound above is uniform on compact sets, so there is one limit on $(0,\infty)$, and it is continuous. `law` for given $\varepsilon,M,\eta$ follows with a large $j$, since $\beta_n-\alpha_n$ is the integral of 1.
* *Sum over $k$.* The bound $\frac1{K+1}$ does not depend on $\eta$, so it passes to the limit, and with $\rho_k\ge0$ it gives `HasSum`.
* *`pos`* from `ManyGoal` ($\frac12$ and a probability that tends to one have a common sample), *`large`* from `few_goal`, *`small`* from `frame_goal` for $f_{21/20}$ with the regions $\{\lambda_n\le s\}$ and $\{\lambda_n\le(1-\kappa)s\}$, by `between_seg` and the null set of the end points. $k=0$ is the sum over $k$ in `frame_goal`.

**`ProfileGoal` to `LawsGoal`.** `cont`, `mem`, `pos`, `sum`, `large` and `small` are enough. `law` is not used. `small` is stated for each $\kappa$ with $s\downarrow0$, and this is the order in the proof of Lemma 16. The exponents are right: `s ^ (-(1 / p))` with $\frac1p<1$ near 0 and $\frac13+\frac1p>1$ near infinity. No power of a negative number occurs.

**`Shape`, `LogShape` to `TailsGoal`.** True with the constants of section 6. $z$ is 0 at infinite ends and the pole otherwise, with the sign of the reflection. $r_0=e^{va_n}$, $r_1=\infty$, or $r_0=z$, $r_1=z+e^{-va_n}$. $a$ does not depend on $v$, and `d` depends on $v$ only, as the statement asks. One $\varepsilon$ and one $M$ for all ends: finitely many. New in Lean: the upper bound of the index by $p_*$ (report B, finding 6) and (6.2).

**To `LowContentsLaw`.** `sparse_law` gives index 1, since `lawOf ρ 1 = sparse` and `(1 : ℝ≥0∞).toReal = 1`. The index is never below 1. For index above 1: `law` in each reflected window with $\eta$ chosen after $v$, the limits in `TailsGoal` with $g=\rho_k$, and `meet_markov`. Missing: finding 4, the substitution $s=w^{-p}$ in the integral over $[2v,\frac1v]$ with the limit $v\to0$, and the step from finitely many $k$ to the sum over all $k$ for two probability vectors.

## Other points that were checked

* *Binder types.* I printed all definitions with types. `lam`, `ε`, `M`, `η`, `κ`, `h`, `E`, `h₁`, `b`, `b'`, `v`, `p` are real, `n`, `N`, `K`, `k`, `G`, `c` are natural numbers. In `packCost` the count is cast before the subtraction. There is no subtraction and no division of natural numbers.
* *`OnlyBest`.* `P` need not be the cheapest packing of its list, only cheaper than all other lists by $g$. This is equivalent to $W_{\mathbf c}<W_{\mathbf c'}$ for all others, since there are finitely many lists. The list is unique (Lean).
* *$N=1$ and empty cases.* One bin is a packing for every $N\ge1$ (Lean), and for $N=1$ any $g$ will do. `x k` for $k>N$ is never used, because of the condition `K + c < N`.
* *`ncard` of infinite sets.* `marks` is finite, and the points of `gapLaw` are locally finite almost surely.
* *Integrals.* In `total` the function is continuous and bounded on the places between $\alpha$ and $\beta$, since $\lambda_n\in[\varepsilon,M]$ there. The interval integrals in `small` run from left to right for $s>0$.

## Exact replacements

1. `BlockGoal`: replace `∀ h, 0 ≤ h →` by `∀ h, 0 < h →`. **Necessary.** Optional: replace the last line by `∀ k, lastAt f r₀ r₁ (Ioc σ σ') X P k = cs.count k`.
2. `MeasGoal`: replace by `pad` and `LocalGoal`, or by `BestBy` and the new `MeasGoal` (finding 2). **Necessary for the link to `StableGoal`.** With `LocalGoal` keep the old `MeasGoal` as a corollary, for the $Z^k_I$.
3. New: `StretchGoal` (finding 3). With it `StableGoal` can have `a = 0`.
4. `TailsGoal`: delete the line `(∀ i, ∃ C : ℝ, ∀ᶠ n in atTop, β i n - α i n ≤ C * a i n) ∧`. Optional.
