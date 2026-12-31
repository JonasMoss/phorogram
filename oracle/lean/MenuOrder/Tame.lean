import MenuOrder.Redraw
import H1Counts.Density
import SharpRisk.MassVar

/-! # Moments of centred counts

A centred count S with mean count v satisfies E exp(sS) ≤ exp(v s²) for |s| ≤ 1 (`Tame`). This gives
all even moments (`Tame.pow_le`), also when v is small. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace OracleCount.MenuOrder

/-- Exponential bound for a centred count with mean count v. -/
structure Tame {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → ℝ) (v : ℝ) : Prop where
  meas : Measurable S
  bdd : ∃ C, ∀ ω, |S ω| ≤ C
  exp_le : ∀ s : ℝ, |s| ≤ 1 → ∫ ω, Real.exp (s * S ω) ∂P ≤ Real.exp (v * s^2)

theorem pow_le_cosh (x : ℝ) {p : ℕ} (hp : p ≠ 0) :
    x^(2*p) ≤ (2*p).factorial * (Real.cosh x - 1) := by
  have h := Real.hasSum_cosh x
  have h1 := sum_le_hasSum ({0, p} : Finset ℕ) (fun i _ => by
    have := (even_two_mul i).pow_nonneg x; positivity) h
  rw [Finset.sum_pair hp.symm] at h1
  simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
  have h2 : (0:ℝ) < (2*p).factorial := by exact_mod_cast Nat.factorial_pos _
  have h3 : x^(2*p)/(2*p).factorial ≤ Real.cosh x - 1 := by linarith
  rw [div_le_iff₀ h2] at h3; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ}
  {v s c x : ℝ}

theorem Tame.int (h : Tame P S v) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun ω => φ (S ω)) P := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hφ.continuousOn
  exact Integrable.of_bound (hφ.measurable.comp h.meas).aestronglyMeasurable K
    (ae_of_all _ fun ω => hK _ (abs_le.1 (hC ω)))

theorem Tame.pow_int (h : Tame P S v) (m : ℕ) : Integrable (fun ω => S ω ^ m) P :=
  h.int (continuous_pow m)

/-- **Even moments.** -/
theorem Tame.pow_le (h : Tame P S v) (hs : 0 < s) (hs1 : s ≤ 1) (hv : 0 ≤ v) (hc : v*s^2 ≤ c)
    {p : ℕ} (hp : p ≠ 0) :
    ∫ ω, S ω ^ (2*p) ∂P ≤ (2*p).factorial * (Real.exp c * (v*s^2)) / s^(2*p) := by
  have h1 := h.exp_le s (by rwa [abs_of_pos hs])
  have h2 := h.exp_le (-s) (by rwa [abs_neg, abs_of_pos hs])
  rw [neg_sq] at h2
  have i1 := h.int (φ := fun y => Real.exp (s*y)) (by fun_prop)
  have i2 := h.int (φ := fun y => Real.exp (-s*y)) (by fun_prop)
  have h3 : ∫ ω, Real.cosh (s * S ω) ∂P ≤ Real.exp (v*s^2) := by
    have e : ∀ ω, Real.cosh (s * S ω) = (Real.exp (s * S ω) + Real.exp (-s * S ω))/2 :=
      fun ω => by rw [Real.cosh_eq, neg_mul]
    simp only [e]
    rw [integral_div, integral_add i1 i2]; linarith
  have h4 : ∫ ω, (s * S ω)^(2*p) ∂P ≤ ∫ ω, ((2*p).factorial * (Real.cosh (s * S ω) - 1) : ℝ) ∂P :=
    integral_mono (h.int (φ := fun y => (s*y)^(2*p)) (by fun_prop))
      (h.int (φ := fun y => ((2*p).factorial * (Real.cosh (s*y) - 1) : ℝ))
        (by have := Real.continuous_cosh; fun_prop)) fun ω => pow_le_cosh _ hp
  have i3 := h.int (φ := fun y => Real.cosh (s*y)) (by have := Real.continuous_cosh; fun_prop)
  rw [integral_const_mul, integral_sub i3 (integrable_const _)] at h4
  simp only [mul_pow, integral_const_mul, integral_const, probReal_univ, one_smul] at h4
  have hu : 0 ≤ v*s^2 := by positivity
  have h5 : Real.exp (v*s^2) - 1 ≤ Real.exp c * (v*s^2) := by
    have h6 := Real.one_sub_le_exp_neg (v*s^2)
    have h7 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (v*s^2)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h7
    have h8 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hc) hu
    linarith
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h4.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- Markov's inequality for an even moment. -/
theorem Tame.tail (h : Tame P S v) (p : ℕ) (hx : 0 < x) {B : ℝ}
    (hB : ∫ ω, S ω ^ (2*p) ∂P ≤ B) : P.real {ω | x ≤ |S ω|} ≤ B / x^(2*p) := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ hB
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => (even_two_mul p).pow_nonneg (S ω)) (h.pow_int (2*p)) (x^(2*p)))
  refine mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_) (by positivity)
  have := pow_le_pow_left₀ hx.le (mem_ofPred.1 hω) (2*p)
  rwa [Even.pow_abs (even_two_mul p)] at this

/-! ### Counts -/

/-- **A centred count is tame.** -/
theorem count_tame {Θ : Type*} [MeasurableSpace Θ] (ρ : Measure Θ) [IsProbabilityMeasure ρ] {n : ℕ}
    (I : Finset (Fin n)) {E : Set Θ} (hE : MeasurableSet E) :
    Tame (Measure.pi fun _ : Fin n => ρ)
      (fun Y => ∑ i ∈ I, (E.indicator (fun _ => (1:ℝ)) (Y i) - ρ.real E)) (I.card * ρ.real E) := by
  classical
  set q := ρ.real E with hq
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := measureReal_le_one
  have m1 : Measurable (E.indicator fun _ => (1:ℝ)) := measurable_const.indicator hE
  have b1 (y : Θ) : |E.indicator (fun _ => (1:ℝ)) y - q| ≤ 1 := by
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy, abs_le]; constructor <;> linarith
    · rw [indicator_of_notMem hy, abs_le]; constructor <;> linarith
  refine ⟨Finset.measurable_sum _ fun i _ => (m1.comp (measurable_pi_apply i)).sub_const _,
    ⟨I.card, fun Y => ?_⟩, fun s hs => ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => b1 (Y i)).trans ?_)
    simp
  let φ (i : Fin n) (y : Θ) : ℝ :=
    if i ∈ I then Real.exp (s * (E.indicator (fun _ => (1:ℝ)) y - q)) else 1
  have e1 (Y : Fin n → Θ) : Real.exp (s * ∑ i ∈ I, (E.indicator (fun _ => (1:ℝ)) (Y i) - q)) =
      ∏ i, φ i (Y i) := by
    rw [Finset.mul_sum, Real.exp_sum]
    simp only [φ]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp only [e1]
  rw [integral_fintype_prod_eq_prod]
  have key : ∫ y, Real.exp (s * (E.indicator (fun _ => (1:ℝ)) y - q)) ∂ρ ≤ Real.exp (q*s^2) := by
    have e2 : ∀ y, Real.exp (s * (E.indicator (fun _ => (1:ℝ)) y - q)) =
        Real.exp (-(s*q)) * (1 + E.indicator (fun _ => Real.exp s - 1) y) := fun y => by
      by_cases hy : y ∈ E
      · rw [indicator_of_mem hy, indicator_of_mem hy, add_sub_cancel, ← Real.exp_add]
        congr 1; ring
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, add_zero, mul_one]
        congr 1; ring
    simp only [e2]
    rw [integral_const_mul, integral_add (integrable_const _) ((integrable_const _).indicator hE),
      integral_indicator_const _ hE, ← hq]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    have h1 := Real.abs_exp_sub_one_sub_id_le hs
    have h2 := (abs_le.1 h1).2
    have h3 := Real.add_one_le_exp (q * (Real.exp s - 1))
    have h4 : Real.exp (q * (Real.exp s - 1)) ≤ Real.exp (q*(s + s^2)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hq0)
    calc _ ≤ Real.exp (-(s*q)) * Real.exp (q*(s + s^2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc ∏ i, ∫ y, φ i y ∂ρ ≤ ∏ i, if i ∈ I then Real.exp (q*s^2) else 1 := by
        refine Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun y => ?_) fun i _ => ?_
        · simp only [φ]; split_ifs
          · exact (Real.exp_pos _).le
          · exact zero_le_one
        · simp only [φ]; split_ifs with h
          · exact key
          · simp
    _ = _ := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← Real.exp_natCast_mul]
        congr 1; ring

variable {f g : ℝ → ℝ} {n : ℕ} {l r : ℝ}

/-- The centred count of an interval. -/
def dev (f : ℝ → ℝ) (X : Fin n → ℝ) (l r : ℝ) : ℝ := n * massErr f X l r

theorem dev_eq (hn : 0 < n) (X : Fin n → ℝ) : dev f X l r =
    ∑ i, ((Ico l r).indicator (fun _ => (1:ℝ)) (X i) - (prim f r - prim f l)) := by
  classical
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [dev, massErr, sampleMass_card, Finset.sum_sub_distrib, mul_sub, mul_div_cancel₀ _ hn']
  simp [indicator, Finset.sum_boole]; ring

theorem dev_tame (hD : Dens f g) (hn : 0 < n) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    Tame (iidLaw (densLaw f) n) (fun X => dev f X l r) (n * (prim f r - prim f l)) := by
  have := hD.prob
  have h := count_tame (densLaw f) (n := n) Finset.univ (measurableSet_Ico (a := l) (b := r))
  rw [SharpRisk.densLaw_Ico hD hl hlr hr, Finset.card_univ, Fintype.card_fin] at h
  simp only [dev_eq hn]
  exact h

end OracleCount.MenuOrder
