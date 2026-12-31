import OneFraction.Couple
import PricedTree.GridLaw
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic

/-! # Convex increasing test functions

A test function is nondecreasing, convex and 1-Lipschitz. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace OracleCount.OneFraction
open TwoNormal PricedTree PricedTree.Grid

/-- A line below ψ that touches it at A. To the left of A its slope bounds the increase of ψ. -/
theorem support {ψ : ℝ → ℝ} (h : Grid.Convex ψ) (A : ℝ) : ∃ m : ℝ, 0 ≤ m ∧ (∀ x, ψ A + m*(x-A) ≤ ψ x) ∧
    (∀ x y, x ≤ y → y ≤ A → ψ y - ψ x ≤ m*(y-x)) ∧ ∀ x y, A ≤ x → x ≤ y → m*(y-x) ≤ ψ y - ψ x := by
  obtain ⟨h1, -, h3⟩ := h
  let m := derivWithin ψ (Ioi A) A
  have hint : A ∈ interior (univ : Set ℝ) := by simp
  have hs : ∀ x, ψ A + m*(x-A) ≤ ψ x := by
    intro x
    rcases lt_trichotomy x A with hx | rfl | hx
    · have a := h3.slope_le_leftDeriv_of_mem_interior (mem_univ x) hint hx
      have b := h3.leftDeriv_le_rightDeriv_of_mem_interior hint
      have c := a.trans b
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hx)] at c
      change ψ A - ψ x ≤ m*(A-x) at c
      linarith
    · simp
    · have a := h3.rightDeriv_le_slope_of_mem_interior hint (mem_univ x) hx
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hx)] at a
      change m*(x-A) ≤ ψ x - ψ A at a
      linarith
  refine ⟨m, ?_, hs, fun x y hxy hy => ?_, fun x y hx hxy => ?_⟩
  · have a := hs (A-1); have b := h1 (show A-1 ≤ A by linarith); linarith
  · rcases hxy.eq_or_lt with rfl | hxy
    · simp
    rcases hy.eq_or_lt with rfl | hy
    · have := hs x; linarith
    · have a := h3.slope_mono_adjacent (mem_univ x) (mem_univ A) hxy hy
      have b := hs y
      have c : (ψ A - ψ y)/(A-y) ≤ m := by rw [div_le_iff₀ (sub_pos.2 hy)]; linarith
      have d := a.trans c
      rwa [div_le_iff₀ (sub_pos.2 hxy)] at d
  · rcases hxy.eq_or_lt with rfl | hxy
    · simp
    rcases hx.eq_or_lt with rfl | hx
    · have := hs y; linarith
    · have a := h3.slope_mono_adjacent (mem_univ A) (mem_univ y) hx hxy
      have b := hs x
      have c : m ≤ (ψ x - ψ A)/(x-A) := by rw [le_div_iff₀ (sub_pos.2 hx)]; linarith
      have d := c.trans a
      rwa [le_div_iff₀ (sub_pos.2 hxy)] at d

theorem convex_meas {ψ : ℝ → ℝ} (h : Grid.Convex ψ) : Measurable ψ := h.1.measurable

/-- Stochastic order gives an order of means. -/
theorem dominated {X Y : ℝ → ℝ} (hX : Measurable X) (hY : Measurable Y) {A : ℝ}
    (h : ∀ s ≥ A, γ {z | s ≤ X z} ≤ γ {z | s < Y z}) {ρ : ℝ → ℝ} (h1 : Monotone ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hA : ∀ x ≤ A, ρ x = 0) (hi : Integrable (fun z => ρ (Y z)) γ) :
    ∫ z, ρ (X z) ∂γ ≤ ∫ z, ρ (Y z) ∂γ := by
  have m := h1.measurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => h0 _) (m.comp hX).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => h0 _) (m.comp hY).aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ ?_
  · have := hi.lintegral_lt_top; exact this.ne
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun z => h0 _) (m.comp hX).aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun z => h0 _) (m.comp hY).aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
  have hu0 : (0:ℝ) < u := hu
  let U : Set ℝ := {x | u < ρ x}
  rcases U.eq_empty_or_nonempty with e | e
  · have : {z | u < ρ (X z)} = ∅ := by
      ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hz => (e ▸ (show X z ∈ U from hz) : X z ∈ (∅ : Set ℝ))
    rw [this, measure_empty]; exact zero_le
  have hUA : ∀ x ∈ U, A ≤ x := fun x hx => by
    by_contra! hc
    have : u < ρ x := hx
    rw [hA x hc.le] at this; linarith
  have hb : BddBelow U := ⟨A, hUA⟩
  have s1 : {z | u < ρ (X z)} ⊆ {z | sInf U ≤ X z} := fun z hz => csInf_le hb hz
  have s2 : {z | sInf U < Y z} ⊆ {z | u < ρ (Y z)} := fun z hz => by
    obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt e hz
    exact lt_of_lt_of_le hx (h1 hxy.le)
  exact (measure_mono s1).trans ((h (sInf U) (le_csInf e hUA)).trans (measure_mono s2))
end OracleCount.OneFraction
