module

public import Count.Poisson
public import Count.Exp

/-! Finite-mesh Bernstein inequalities for a predictable test of Poisson counts.
The quantity b bounds the coefficient of one jump, not the cell count. -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section

@[expose] public section
namespace OracleCount

variable {Ω : Type*} {r : ℕ → ℝ≥0} {X : ℕ → Ω → ℕ} {n k : ℕ}
  {a : Policy} {b v x t : ℝ}

def compensated (r : ℕ → ℝ≥0) (a : Policy) (X : ℕ → Ω → ℕ) (k : ℕ) (w : Ω) : ℝ :=
  ∑ i ∈ Finset.range k, a i (past X i w) * ((X i w : ℝ) - r i)

def varianceSum (r : ℕ → ℝ≥0) (a : Policy) (X : ℕ → Ω → ℕ) (k : ℕ) (w : Ω) : ℝ :=
  ∑ i ∈ Finset.range k, (r i : ℝ) * (a i (past X i w)) ^ 2

def tilt (s : ℝ) (a : Policy) : Policy := fun i u => s * a i u

lemma logWeight_lower {s : ℝ} (hs : 0 ≤ s) (ha : ∀ i < k, ∀ u, a i u ≤ b)
    (r : ℕ → ℝ≥0) (X : ℕ → Ω → ℕ) (w : Ω) :
    (1 - s * b / 3) * s * compensated r a X k w - s ^ 2 / 2 * varianceSum r a X k w ≤
      (1 - s * b / 3) * logWeight r (tilt s a) X k w := by
  unfold logWeight compensated varianceSum tilt
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := exp_bernstein_of_le (mul_le_mul_of_nonneg_left
    (ha i (Finset.mem_range.mp hi) (past X i w)) hs)
  linarith only [mul_le_mul_of_nonneg_left h (r i).coe_nonneg]

def boundary (b v x : ℝ) := √(2 * v * x) + 2 * b * x / 3

theorem boundary_sq (hb : 0 ≤ b) (hv : 0 < v) (hx : 0 < x) :
    2 * x * (v + b * boundary b v x / 3) ≤ boundary b v x ^ 2 := by
  unfold boundary
  nlinarith only [sq_sqrt (show 0 ≤ 2 * v * x by positivity),
    show 0 ≤ b * x * √(2 * v * x) by positivity]

lemma crossing_log {w : Ω} (hb : 0 ≤ b) (hv : 0 < v) (ht : 0 < t)
    (htx : 2 * x * (v + b * t / 3) ≤ t ^ 2)
    (ha : ∀ i < k, ∀ u, a i u ≤ b) (hm : t ≤ compensated r a X k w)
    (hV : varianceSum r a X k w ≤ v) :
    x ≤ logWeight r (tilt (t / (v + b * t / 3)) a) X k w := by
  let d := v + b * t / 3
  have hd : 0 < d := by unfold d; positivity
  let s := t / d
  have hs : 0 < s := by unfold s; positivity
  have he : 1 - s * b / 3 = v / d := by
    unfold s
    field_simp
    unfold d
    ring
  have hp : 0 < 1 - s * b / 3 := he.symm ▸ (div_pos hv hd)
  apply le_of_mul_le_mul_left _ hp
  refine le_trans ?_ (logWeight_lower hs.le ha r X w)
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hm (mul_pos hp hs).le)
    (mul_le_mul_of_nonneg_left hV (by positivity)))
  rw [he]
  unfold s
  change 2 * x * d ≤ t ^ 2 at htx
  field_simp
  linarith only [htx]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem poisson_max_upper (hx : ∀ i < n, Measurable (X i))
    (hlaw : ∀ i < n, P.map (X i) = poissonMeasure (r i))
    (hi : iIndepFun (fun j : Fin n => X j.val) P) (ha : ∀ i < n, ∀ u, a i u ≤ b)
    (hb : 0 ≤ b) (hv : 0 < v) (hp : 0 < x) :
    P.real {w | ∃ k ≤ n, boundary b v x ≤ compensated r a X k w ∧
      varianceSum r a X k w ≤ v} ≤ exp (-x) := by
  let t := boundary b v x
  have ht : 0 < t := by unfold t boundary; positivity
  refine le_trans (measureReal_mono ?_)
    (poisson_log_max (tilt (t / (v + b * t / 3)) a) hx hlaw hi x)
  rintro w ⟨k, hk, hm, hV⟩
  exact ⟨k, hk, crossing_log hb hv ht (boundary_sq hb hv hp)
    (fun i h => ha i (h.trans_le hk)) hm hV⟩

/-- Two-sided maximal Bernstein inequality. The variance budget is required
only at the crossing, and the number of cells may be zero. -/
theorem poisson_max_bernstein (hx : ∀ i < n, Measurable (X i))
    (hlaw : ∀ i < n, P.map (X i) = poissonMeasure (r i))
    (hi : iIndepFun (fun j : Fin n => X j.val) P) (ha : ∀ i < n, ∀ u, |a i u| ≤ b)
    (hb : 0 ≤ b) (hv : 0 < v) (hp : 0 < x) :
    P.real {w | ∃ k ≤ n, boundary b v x ≤ |compensated r a X k w| ∧
      varianceSum r a X k w ≤ v} ≤ 2 * exp (-x) := by
  let c : Policy := fun i u => -a i u
  have plus := poisson_max_upper hx hlaw hi
    (a := a) (fun i h u => le_trans (le_abs_self _) (ha i h u)) hb hv hp
  have minus := poisson_max_upper hx hlaw hi
    (a := c) (fun i h u => le_trans (neg_le_abs _) (ha i h u)) hb hv hp
  rw [two_mul]
  refine le_trans (measureReal_mono ?_)
    (le_trans (measureReal_union_le _ _) (add_le_add plus minus))
  rintro w ⟨k, hk, hm, hV⟩
  rw [le_abs] at hm
  rcases hm with h | h
  · exact Or.inl ⟨k, hk, h, hV⟩
  · refine Or.inr ⟨k, hk, ?_, ?_⟩
    · simpa [compensated, c, Finset.sum_neg_distrib] using h
    · simpa [varianceSum, c] using hV

theorem poisson_bernstein (hx : ∀ i < n, Measurable (X i))
    (hlaw : ∀ i < n, P.map (X i) = poissonMeasure (r i))
    (hi : iIndepFun (fun j : Fin n => X j.val) P) (ha : ∀ i < n, ∀ u, |a i u| ≤ b)
    (hb : 0 ≤ b) (hv : 0 < v) (hp : 0 < x) :
    P.real {w | boundary b v x ≤ |compensated r a X n w| ∧
      varianceSum r a X n w ≤ v} ≤ 2 * exp (-x) := by
  refine le_trans (measureReal_mono ?_) (poisson_max_bernstein hx hlaw hi ha hb hv hp)
  exact fun _ h => ⟨n, le_rfl, h⟩

end OracleCount
