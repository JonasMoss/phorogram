module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! A single integrable comparison controls a countable family of excess losses.
The sample spaces may change with n. -/

open Filter MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.BudgetPilot

theorem mean_transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (O E : ∀ n, Ω n → ℝ) (D : ∀ n, ℕ → Ω n → ℝ) {L : ℝ}
    (ho : Tendsto (fun n => r n * ∫ x, O n x ∂μ n) atTop (𝓝 L))
    (he : Tendsto (fun n => r n * ∫ x, E n x ∂μ n) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, Integrable (O n) (μ n) ∧ Integrable (E n) (μ n) ∧
      (∀ j, Measurable (D n j)) ∧ ∀ x j, 0 ≤ D n j x ∧
        ∀ η : ℝ, 0 < η → D n j x ≤ η * O n x + (4 * (1 + 1/η)) * E n x) :
    (∀ᶠ n in atTop, Integrable (fun x => ⨆ j, D n j x) (μ n) ∧
      ∀ j, Integrable (D n j) (μ n)) ∧
    Tendsto (fun n => r n * ∫ x, ⨆ j, D n j x ∂μ n) atTop (𝓝 0) ∧
    Tendsto (fun n => r n * ∫ x, (D n 0 x + O n x) ∂μ n) atTop (𝓝 L) := by
  let W (n : ℕ) (x : Ω n) := ⨆ j, D n j x
  have hw : ∀ᶠ n in atTop, Integrable (W n) (μ n) ∧
      (∀ j, Integrable (D n j) (μ n)) ∧ (∀ x, 0 ≤ W n x) ∧
      (∀ j x, D n j x ≤ W n x) ∧
      ∀ η : ℝ, 0 < η → ∀ x, W n x ≤ η * O n x + (4 * (1 + 1/η)) * E n x := by
    filter_upwards [h] with n hn
    obtain ⟨hi,hj,hm,hb⟩ := hn
    have hu (η : ℝ) (hη : 0 < η) (x : Ω n) :
        W n x ≤ η * O n x + (4 * (1 + 1/η)) * E n x :=
      ciSup_le fun j => (hb x j).2 η hη
    have hd (j : ℕ) (x : Ω n) : D n j x ≤ W n x :=
      le_ciSup (f := fun k => D n k x)
        ⟨_, Set.forall_mem_range.2 fun k => (hb x k).2 1 one_pos⟩ j
    have hp (x : Ω n) := (hb x 0).1.trans (hd 0 x)
    have hwi : Integrable (W n) (μ n) := by
      refine ((hi.const_mul 1).add (hj.const_mul (4 * (1 + 1/(1:ℝ))))).mono'
        (Measurable.iSup hm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (hp x)]
      exact hu 1 one_pos x
    refine ⟨hwi, fun j => hwi.mono' (hm j).aestronglyMeasurable (ae_of_all _ fun x => ?_),
      hp, hd, hu⟩
    rw [Real.norm_of_nonneg (hb x j).1]
    exact hd j x
  have lim : Tendsto (fun n => r n * ∫ x, W n x ∂μ n) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => hw.mono fun n hn =>
      ha.trans_le (mul_nonneg (hr n) (integral_nonneg hn.2.2.1)), fun ε hε => ?_⟩
    let η := ε / (|L| + 1)
    have hη : 0 < η := by positivity
    have hlt : η * L + (4 * (1 + 1/η)) * 0 < ε := by
      rw [mul_zero, add_zero]
      calc
        _ < η * (|L| + 1) := mul_lt_mul_of_pos_left (by linarith [le_abs_self L]) hη
        _ = ε := div_mul_cancel₀ _ (by positivity)
    have he' := ((ho.const_mul η).add (he.const_mul (4 * (1 + 1/η)))).eventually
      (gt_mem_nhds hlt)
    filter_upwards [h, hw, he'] with n hn hn' ht
    have hi := integral_mono hn'.1
      ((hn.1.const_mul η).add (hn.2.1.const_mul (4 * (1 + 1/η)))) (hn'.2.2.2.2 η hη)
    simp only [Pi.add_apply] at hi
    rw [integral_add (hn.1.const_mul _) (hn.2.1.const_mul _),
      integral_const_mul, integral_const_mul] at hi
    exact (mul_le_mul_of_nonneg_left hi (hr n)).trans_lt (by linarith)
  refine ⟨hw.mono fun _ hn => ⟨hn.1,hn.2.1⟩, lim, ?_⟩
  have h0 : Tendsto (fun n => r n * ∫ x, D n 0 x ∂μ n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
    · exact h.mono fun n hn => mul_nonneg (hr n) (integral_nonneg fun x => (hn.2.2.2 x 0).1)
    · exact hw.mono fun n hn => mul_le_mul_of_nonneg_left
        (integral_mono (hn.2.1 0) hn.1 (hn.2.2.2.1 0)) (hr n)
  have hs := h0.add ho
  rw [zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [h,hw] with n hn hn'
  rw [integral_add (hn'.2.1 0) hn.1, mul_add]

end OracleCount.BudgetPilot
