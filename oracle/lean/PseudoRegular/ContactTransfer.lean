module

public import PseudoRegular.RunLaw
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

open PriceLimit Budget

/-- Normalized excess for either cell price. -/
def priceGap (F : ℝ → ℝ) (s : ℝ) := s^(-(5/6):ℝ) * (F s - sharpC)

/-- Compare F at s against a competitor priced by G at αs. Both
inequalities must use the same normalized contact statistic z. -/
def ContactTransfer (F G : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ z : ℝ,
      priceGap F s ≤ α^(5/6:ℝ) * priceGap G (α*s) + a*z + ε ∧
      b*z ≤ priceGap G (α*s) + ε

variable {F G : ℝ → ℝ} {a b c : ℝ}

theorem ContactTransfer.eliminate (h : ContactTransfer F G a b) (ha : 0 < a) (hb : 0 < b)
    {α : ℝ} (hα : 0 < α) (h1 : α < 1) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), priceGap F s ≤
      (α^(5/6:ℝ) + a/b) * priceGap G (α*s) + (1+a/b)*α := by
  filter_upwards [h α hα h1 α hα] with s hs
  obtain ⟨z,hz,hz'⟩ := hs
  have he := mul_le_mul_of_nonneg_left hz' (div_pos ha hb).le
  rw [← mul_assoc, div_mul_cancel₀ _ hb.ne'] at he
  linarith

private theorem scaleRight {α : ℝ} (ha : 0 < α) :
    Tendsto (fun s => α*s) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have hi : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.const_mul α, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos ha hs

/-- The competitors in opposite directions may be unrelated. -/
theorem ContactTransfer.limit (h : ContactTransfer F G a b) (k : ContactTransfer G F b a)
    (ha : 0 < a) (hb : 0 < b)
    (hc : Tendsto (priceGap G) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (priceGap F) (𝓝[>] 0) (𝓝 (a/b*c)) := by
  have small : ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α ∧ α < 1 :=
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos))
  have hi : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto (fun α : ℝ => α^(5/6:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (5/6:ℝ) ≠ 0)] using
      hi.rpow_const (p := (5/6:ℝ)) (Or.inr (by norm_num))
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have hy' : (0 + b/a)*y + (1+b/a)*0 < c := by
      have hh := mul_lt_mul_of_pos_left hy (div_pos hb ha)
      rw [← mul_assoc, show b/a*(a/b) = 1 by field_simp] at hh
      linarith
    obtain ⟨α,⟨hα,h1⟩,hey⟩ := (small.and
      ((((hp.add_const (b/a)).mul_const y).add (hi.const_mul (1+b/a))).eventually_lt_const hy')).exists
    have hs := scaleRight (inv_pos.mpr hα)
    filter_upwards [hs.eventually (k.eliminate hb ha hα h1),
      (hc.comp hs).eventually_const_lt hey] with s hs1 hs2
    simp only [Function.comp_apply, ← mul_assoc α α⁻¹ s, mul_inv_cancel₀ hα.ne', one_mul] at hs1 hs2
    exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_right (hs2.trans_le hs1)) (by positivity)
  · rw [show a/b*c = (0+a/b)*c + (1+a/b)*0 by ring] at hy
    obtain ⟨α,⟨hα,h1⟩,hey⟩ := (small.and
      ((((hp.add_const (a/b)).mul_const c).add (hi.const_mul (1+a/b))).eventually_lt_const hy)).exists
    filter_upwards [h.eliminate ha hb hα h1,
      (((hc.comp (scaleRight hα)).const_mul (α^(5/6:ℝ)+a/b)).add_const ((1+a/b)*α)).eventually_lt_const hey]
      with s hs1 hs2 using hs1.trans_lt hs2

end OracleCount.PseudoRegular
