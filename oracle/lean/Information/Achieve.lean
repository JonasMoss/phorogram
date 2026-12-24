module

public import Information.Mix
public import Information.Floor
public import Information.Consequences

@[expose] public section

/-! Construct finite menus with a strict gain at every positive information rate. -/
open MeasureTheory Filter
open scoped Topology
namespace OracleCount.Information
open GeneralPilot SharpRisk
noncomputable section
variable {f : ℝ → ℝ}

def J (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)
def baseline (f : ℝ → ℝ) := classicalK * J f

def detLimit (f : ℝ → ℝ) (T : ℕ) :=
  ∫ x, modelFixed ((Set.Ioc (0:ℝ) 1).indicator (deriv f) x) (ext f x) T ∂unitVol

theorem detLimit_tendsto (hf : H1Density f) :
    Tendsto (detLimit f) atTop (𝓝 (baseline f)) := by
  have h := modelFixed_integral hf.dens
  unfold baseline J
  rw [← ext_integral f,intervalIntegral.integral_of_le zero_le_one]
  exact h

/-- One deterministic partition suffices, for each fixed positive tolerance. -/
theorem deterministic_upper (hf : H1Density f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, menuBound f n 0 (baseline f + ε) := by
  obtain ⟨T,hT,h⟩ := ((eventually_gt_atTop 0).and
    ((detLimit_tendsto hf).eventually_lt_const (lt_add_of_pos_right _ he))).exists
  filter_upwards [eventually_gt_atTop 0,(deterministic_limit hf.dens hT).eventually_lt_const h]
    with n hn h'
  exact unextend hf (singleton_menu hf.dens hT hn) h'.le

theorem tendsto_mix {α : Type} {l : Filter α} {A B : α → ℝ} {a b : ℝ}
    (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b)) (d : ℕ) :
    Tendsto (fun i => mix d (A i) (B i)) l (𝓝 (mix d a b)) :=
  ((ha.sub hb).div_const _).add hb

/-- Use grid search on one residue class of blocks, with fixed subdivisions elsewhere.
All choices of where to allow grid search are made before sampling. -/
theorem positive_rate_menu (hf : H1Density f) (hj : 0 < J f) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, menuBound f n (widthScale n*r) (baseline f - ε) := by
  have hlt : sharpC * J f < baseline f := mul_lt_mul_of_pos_right constant_gap hj
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    (((critical_tendsto hf).comp tendsto_natCast_atTop_atTop).eventually_lt_const hlt)).exists
  change criticalRisk f k < baseline f at hk'
  obtain ⟨d,hd,hd'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_natCast_atTop_atTop.const_div_atTop ((k:ℝ)+1)).eventually_lt_const hr)).exists
  have hmix : mix d (criticalRisk f k) (baseline f) < baseline f :=
    add_lt_of_neg_left _ (div_neg_of_neg_of_pos (sub_neg.mpr hk') (by positivity))
  obtain ⟨T,hT,hT'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_mix (adaptive_model_limit hf hk) (detLimit_tendsto hf) d).eventually_lt_const
      hmix)).exists
  obtain ⟨v,hv,hv'⟩ := exists_between hT'
  refine ⟨baseline f-v, sub_pos.mpr hv', ?_⟩
  filter_upwards [mix_menu hf.dens hT hk hd hd',
    (tendsto_mix (adaptive_limit hf.dens hT hk) (deterministic_limit hf.dens hT) d).eventually_lt_const hv]
    with n hm hn
  rw [sub_sub_cancel]
  exact unextend hf hm hn.le

end
end OracleCount.Information
