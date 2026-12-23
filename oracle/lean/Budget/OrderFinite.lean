module

public import Budget.OrderGain
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Tactic

/-! # When Q is finite

Where f > 0 the integrand of Q is a constant times |(f^(3/4))'|^(2/3). So Q is finite if f^(3/4) has
bounded variation (`budgetQ_of_variation`), for example if f has finitely many monotone pieces
(`budgetQ_of_pieces`). It is also finite if f is bounded below (`budgetQ_of_pos`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ}

/-- An integrable majorant is enough. -/
theorem budgetQ_of_le (h : H1Density f) {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1)
    (hle : ∀ x ∈ Ioc (0:ℝ) 1, qDens f x ≤ u x) : budgetQ f ≠ ⊤ := by
  rw [budgetQ_eq h]
  refine ne_top_of_le_ne_top (Integrable.lintegral_lt_top hu.1).ne
    (setLIntegral_mono' measurableSet_Ioc fun x hx => ENNReal.ofReal_le_ofReal (hle x hx))

/-- **Q is finite if f is bounded below** by a positive number. -/
theorem budgetQ_of_pos (h : H1Density f) {κ : ℝ} (hκ : 0 < κ)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, κ ≤ f x) : budgetQ f ≠ ⊤ := by
  refine budgetQ_of_le h (u := fun x => (1 + deriv f x ^ 2) * κ^(-(1/6):ℝ))
    ((intervalIntegrable_const.add h.sq).mul_const _) fun x hx => ?_
  have h1 := GridGeneral.rpow_two_thirds_le (abs_nonneg (deriv f x))
  rw [sq_abs] at h1
  have h2 := Real.rpow_le_rpow_of_nonpos hκ (hf x (Ioc_subset_Icc_self hx))
    (show (-(1/6):ℝ) ≤ 0 by norm_num)
  have h3 := h.nonneg x (Ioc_subset_Icc_self hx)
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- The integrand of Q in terms of f^(3/4). -/
theorem qDens_le {x : ℝ} (hx : 0 ≤ f x) :
    qDens f x ≤ 4/3 * (1 + |deriv (fun y => f y^(3/4:ℝ)) x|) := by
  have hr : 0 ≤ 4/3 * (1 + |deriv (fun y => f y^(3/4:ℝ)) x|) := by positivity
  rcases hx.eq_or_lt with h0 | h0
  · rwa [qDens, ← h0, Real.zero_rpow (by norm_num), mul_zero]
  by_cases hd : deriv f x = 0
  · rwa [qDens, hd, abs_zero, Real.zero_rpow (by norm_num), zero_mul]
  have h1 := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.rpow_const (p := 3/4)
    (Or.inl h0.ne')
  rw [h1.deriv]
  set a := |deriv f x| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  have h2 : |deriv f x * (3/4) * f x^((3/4:ℝ)-1)| = 3/4 * (a * f x^(-(1/4):ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4),
      abs_of_nonneg (by positivity : 0 ≤ f x^((3/4:ℝ)-1)), ← ha,
      show (3/4:ℝ)-1 = -(1/4) by norm_num]
    ring
  rw [h2]
  set y := a * f x^(-(1/4):ℝ)
  have hy : 0 ≤ y := by positivity
  have h3 : qDens f x = y^(2/3:ℝ) := by
    rw [qDens, Real.mul_rpow ha0 (by positivity), ← Real.rpow_mul hx]; norm_num [ha]
  have h4 : y^(2/3:ℝ) ≤ 1 + y := by
    rcases le_total y 1 with h | h
    · exact (Real.rpow_le_one hy h (by norm_num)).trans (by linarith)
    · refine (Real.rpow_le_rpow_of_exponent_le h (show (2/3:ℝ) ≤ 1 by norm_num)).trans ?_
      rw [Real.rpow_one]; linarith
  rw [h3]
  linarith

/-- **Q is finite if f^(3/4) has bounded variation.** -/
theorem budgetQ_of_variation (h : H1Density f)
    (hv : BoundedVariationOn (fun x => f x^(3/4:ℝ)) (Icc 0 1)) : budgetQ f ≠ ⊤ := by
  have h1 : IntervalIntegrable (deriv fun x => f x^(3/4:ℝ)) volume 0 1 :=
    BoundedVariationOn.intervalIntegrable_deriv (by rwa [uIcc_of_le zero_le_one])
  exact budgetQ_of_le h ((intervalIntegrable_const.add h1.abs).const_mul (4/3))
    fun x hx => qDens_le (h.nonneg x (Ioc_subset_Icc_self hx))

theorem monotone_variation {v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : MonotoneOn v (Icc a b) ∨ AntitoneOn v (Icc a b)) : BoundedVariationOn v (Icc a b) := by
  have key {w : ℝ → ℝ} (hw : MonotoneOn w (Icc a b)) : BoundedVariationOn w (Icc a b) := by
    have h1 := hw.locallyBoundedVariationOn a b ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rwa [inter_self] at h1
  rcases h with h | h
  · exact key h
  · have h1 := LipschitzWith.id.neg.comp_boundedVariationOn (key h.neg)
    simpa [Function.comp_def] using h1

/-- **Q is finite if f has finitely many monotone pieces**, whatever its zeros. -/
theorem budgetQ_of_pieces (h : H1Density f) {m : ℕ} {a : ℕ → ℝ} (ha : Monotone a)
    (h0 : a 0 = 0) (h1 : a m = 1) (hp : ∀ i < m,
      MonotoneOn f (Icc (a i) (a (i+1))) ∨ AntitoneOn f (Icc (a i) (a (i+1)))) :
    budgetQ f ≠ ⊤ := by
  refine budgetQ_of_variation h ?_
  have key (j : ℕ) (hj : j ≤ m) :
      BoundedVariationOn (fun x => f x^(3/4:ℝ)) (Icc (a 0) (a j)) := by
    induction j with
    | zero => exact monotone_variation le_rfl (Or.inl (by simp))
    | succ j ih =>
      have hs := ha (Nat.le_succ j)
      have h2 : ∀ x ∈ Icc (a j) (a (j+1)), 0 ≤ f x := fun x hx => h.nonneg x
        ⟨h0 ▸ (ha (Nat.zero_le j)).trans hx.1, h1 ▸ hx.2.trans (ha hj)⟩
      have h3 : BoundedVariationOn (fun x => f x^(3/4:ℝ)) (Icc (a j) (a (j+1))) := by
        refine monotone_variation hs ((hp j hj).imp ?_ ?_)
        · exact fun hm x hx y hy hxy => Real.rpow_le_rpow (h2 x hx) (hm hx hy hxy) (by norm_num)
        · exact fun hm x hx y hy hxy => Real.rpow_le_rpow (h2 y hy) (hm hx hy hxy) (by norm_num)
      have h4 := eVariationOn.Icc_add_Icc (fun x => f x^(3/4:ℝ)) (s := univ)
        (ha (Nat.zero_le j)) hs (mem_univ _)
      simp only [univ_inter] at h4
      rw [BoundedVariationOn, ← h4]
      exact ENNReal.add_ne_top.mpr ⟨ih (Nat.le_of_succ_le hj), h3⟩
  simpa only [h0, h1] using key m le_rfl

end OracleCount.Budget
