module
public import Penalised.ClockTime
import Mathlib.Tactic

/-! Uniform smallness of the bridge correction at positive reference heights. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem bridgeCorrection_uniform_height {a d : ℝ} {f : ℝ → ℝ} (hf : H1Density f)
    (J : ℕ) (ha : 0 < a) (hd : 0 < d) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ x : ℝ, 0 ≤ x → x+w*J ≤ 1 → ∀ F : ℝ, a ≤ F →
      ∀ t ∈ Icc (0:ℝ) J, |(prim (ext f) (x+w*t) - prim (ext f) x)/√(w*F)| ≤ d := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.dens.cont.continuousOn (s := Icc (0:ℝ) 1))
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl,zero_le_one⟩)
  have hl : Tendsto (fun w : ℝ => √w*M*J) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun w : ℝ => √w*M*J) by fun_prop).continuousWithinAt
      (s := Ioi (0:ℝ)) (x := 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin, hl.eventually (gt_mem_nhds
    (by positivity : 0 < d * √a))] with w hw hb
  change 0 < w at hw
  change √w*M*J < d * √a at hb
  intro x hx hr F hF t ht
  have ht₀ := ht.1
  have ht₁ : x+w*t ≤ x+w*J := by have := ht.2; gcongr
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := x+w*t) (f := ext f) (C := M) (by
      intro y hy
      rw [uIoc_of_le (le_add_of_nonneg_right (by positivity))] at hy
      exact hM _ ⟨hx.trans hy.1.le,hy.2.trans (ht₁.trans hr)⟩)
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity : 0 ≤ w*t),Real.norm_eq_abs] at hi
  have hF₀ := ha.trans_le hF
  rw [prim_sub hf.dens.cont,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (by positivity),Real.sqrt_mul hw.le]
  calc
    _ ≤ M * (w*t) := hi
    _ ≤ M * (w*J) := by have := ht.2; gcongr
    _ = √w * (√w*M*J) := by rw [← mul_assoc,← mul_assoc,← mul_assoc,Real.mul_self_sqrt hw.le]; ring
    _ ≤ √w * (d * √a) := by gcongr
    _ ≤ √w * (d * √F) := by gcongr
    _ = _ := by ring

theorem bridgeCorrection_uniform {a d : ℝ} {f : ℝ → ℝ} (hf : H1Density f)
    (J : ℕ) (ha : 0 < a) (hd : 0 < d) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ x : ℝ, 0 ≤ x → x+w*J ≤ 1 → a ≤ f x →
      ∀ t ∈ Icc (0:ℝ) J, |(prim (ext f) (x+w*t) - prim (ext f) x)/√(w*f x)| ≤ d := by
  filter_upwards [bridgeCorrection_uniform_height hf J ha hd] with w hw
  exact fun x hx hr hF => hw x hx hr (f x) hF

end OracleCount.Penalised.Local
