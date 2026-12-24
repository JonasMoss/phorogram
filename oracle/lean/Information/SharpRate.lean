module

public import Information.SharpLow
public import Information.SharpUp
import Mathlib.Tactic

@[expose] public section

/-! # The sharp constant at small rates

`sharp_rate`: for every H¹ density f, both profiles satisfy
B - D(r) ~ √(8/9 · K · J₁ · r) as r → 0, with B = K J the classical constant and
J₁ the integral of f^(5/3) |f'|^(2/3). Finite menus attain the constant and no description
improves it. -/

open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
namespace OracleCount.Information

variable {f : ℝ → ℝ}

theorem J1_flat (h : ∀ x ∈ Icc (0:ℝ) 1, f x = 1) : J1 f = 0 := by
  unfold J1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_).trans (integral_zero _ _)
  have : deriv f x = 0 := by
    have e : f =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using h y (Ioo_subset_Icc_self hy)
    rw [e.deriv_eq, deriv_const]
  simp [this]

/-- **The sharp small-rate constant**, for arbitrary descriptions and for finite menus. -/
theorem sharp_rate (hf : H1Density f) :
    Tendsto (fun r => (baseline f - D f r)/√r) (𝓝[>] 0) (𝓝 √(8/9*classicalK*J1 f)) ∧
    Tendsto (fun r => (baseline f - Dmenu f r)/√r) (𝓝[>] 0) (𝓝 √(8/9*classicalK*J1 f)) := by
  set c := 8/9*classicalK*J1 f
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) classicalK_pos.le) (J1_nonneg hf)
  have hmem (r₀ : ℝ) (h : 0 < r₀) : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < r₀ :=
    Ioo_mem_nhdsGT h
  -- upper side of the gain
  have up : ∀ a, √c < a → ∀ᶠ r : ℝ in 𝓝[>] 0, (baseline f - D f r)/√r < a := by
    intro a ha
    have hcont : Tendsto (fun ε : ℝ => √(c+ε)) (𝓝[>] 0) (𝓝 √(c+0)) :=
      ((by fun_prop : Continuous fun ε : ℝ => √(c+ε)).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [add_zero] at hcont
    obtain ⟨ε,hεa,hε⟩ := ((hcont.eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    obtain ⟨r₀,hr₀,h⟩ := sharp_lower hf (ε := ε) hε
    filter_upwards [hmem r₀ hr₀] with r ⟨hr,hr'⟩
    have hs := Real.sqrt_pos.mpr hr
    refine lt_of_le_of_lt ?_ hεa
    rw [div_le_iff₀ hs, ← Real.sqrt_mul (add_nonneg hc (le_of_lt hε))]
    linarith [h r hr hr']
  -- lower side
  have lo : ∀ a, a < √c → ∀ᶠ r : ℝ in 𝓝[>] 0, a < (baseline f - Dmenu f r)/√r := by
    intro a ha
    by_cases hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1
    · have hcont : Tendsto (fun ε : ℝ => (1-ε)*√c) (𝓝[>] 0) (𝓝 ((1-0)*√c)) :=
        ((by fun_prop : Continuous fun ε : ℝ => (1-ε)*√c).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [sub_zero, one_mul] at hcont
      obtain ⟨ε,hεa,hε⟩ := ((hcont.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
      obtain ⟨r₀,hr₀,h⟩ := sharp_upper hf hne (ε := ε) hε
      filter_upwards [hmem r₀ hr₀] with r ⟨hr,hr'⟩
      have hs := Real.sqrt_pos.mpr hr
      refine lt_of_lt_of_le hεa ?_
      have h1 := h r hr hr'
      rw [Real.sqrt_mul hc] at h1
      rw [le_div_iff₀ hs]
      linarith
    · push Not at hne
      have hc0 : c = 0 := by unfold c; rw [J1_flat hne, mul_zero]
      rw [hc0, Real.sqrt_zero] at ha
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : 0 < r := hr
      exact lt_of_lt_of_le ha (div_nonneg (sub_nonneg.mpr (sandwich hf hr'.le).2.2)
        (Real.sqrt_nonneg _))
  have cmp : ∀ᶠ r : ℝ in 𝓝[>] 0, (baseline f - Dmenu f r)/√r ≤ (baseline f - D f r)/√r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    exact div_le_div_of_nonneg_right (sub_le_sub_left (sandwich hf hr'.le).2.1 _) (Real.sqrt_nonneg _)
  refine ⟨tendsto_order.mpr ⟨fun a ha => ?_, up⟩, tendsto_order.mpr ⟨lo, fun a ha => ?_⟩⟩
  · filter_upwards [lo a ha, cmp] with r h1 h2 using h1.trans_le h2
  · filter_upwards [up a ha, cmp] with r h1 h2 using h2.trans_lt h1

end OracleCount.Information
