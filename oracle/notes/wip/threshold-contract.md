# The threshold for the number of bins: contract

$f\in H^1[0,1]$ is a density that is not uniform. $L_*$ is the least loss over all histograms of the sample, and $L_K$ the least loss over histograms with at most $K$ bins.

**Theorem (target).** *(a)* If $K_n/n^{1/3}\to\infty$, however slowly, then $L_{K_n}/L_*\to1$ in probability. *(b)* For every $\lambda$ there is $\eta>0$ such that $L_K\ge(1+\eta)L_*$ for $K=\lfloor\lambda n^{1/3}\rfloor$, with probability tending to one. *(c)* Yet there is $c>0$ such that every histogram whose loss is close enough to $L_*$ has at least $cn^{2/3}$ occupied bins, with probability tending to one. (An exact minimizer over free knots often does not exist.)

So $L_{K_n}/L_*\to1$ if and only if $K_n/n^{1/3}\to\infty$.

* (a) is in Lean up to form (`binsNeeded_small` in `SharpRisk/FewBins.lean`).
* (c) is in Lean (`h1_lower_probability`, `optimal_and_sufficient`). The sharp constant is also in Lean (`oracle_sharp_count`).
* (b) is proved on paper for the linear density only ([tolerance.md](../tolerance.md), Theorem 1, with the order $\lambda^{-5}$ of the excess).

The statements below were elaborated with `sorry` as proof. They are targets, not results.

```lean
import SharpCount.SharpCountMain
import SharpRisk.FewBins
open MeasureTheory Set Filter OracleCount OracleCount.SharpRisk OracleCount.GeneralPilot
open OracleCount.SharpCount
variable {f : ℝ → ℝ}
/-- A fixed multiple of n^{1/3} bins is not enough. -/
theorem bins_not_enough (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (l : ℝ) :
    ∃ η : ℝ, 0 < η ∧ WHP f fun n X => ∀ C : Bins, FreePartition C →
      (C.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) → (1 + η) * oracleLoss f X ≤ histLoss f X C := sorry
/-- More than any multiple of n^{1/3} bins is enough. -/
theorem bins_enough (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    WHP f fun n X => ∃ C : Bins, FreePartition C ∧ C.card ≤ K n ∧
      histLoss f X C ≤ (1 + δ) * oracleLoss f X := sorry
```

`WHP` means: for each $\delta>0$ and all large $n$ there is a measurable event with probability at least $1-\delta$ on which the claim holds. The first version of this contract used the limit of an outer measure, which says less (problem 4 of the [audit](../../reviews/statement-audit.md)).
