module
public import GridCounts.TieRate
public import GridCounts.CostLimitsBase
public import GridCounts.CostAbsorb
public import GridCounts.ConeSampleExample
import Mathlib.Tactic

/-! # Choosing the cutoffs for the mean count comparison

For oracle/notes/ratio-one-general.md, §5, Step 3a(d,e). Fix the long-bin
threshold and the count cutoff before choosing the error allowed in the
local comparison. The scaled cost rate then handles the Gaussian ties.
-/

open Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Λ ω : ℕ → ℝ} {R m C H B J ε : ℝ}

private theorem grid_limit (hΛ : Tendsto Λ atTop atTop)
    (hu : Tendsto (fun n : ℕ => Λ n ^ ((17:ℝ)/5) * (log (n:ℝ)/cubeTime n)) atTop (𝓝 0)) :
    Tendsto (fun n => Λ n/cubeTime n) atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hΛ.eventually_ge_atTop 1] with n hl
    exact div_nonneg (zero_le_one.trans hl) (by unfold cubeTime; positivity)
  filter_upwards [hΛ.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with n hl hlog
  change 1 ≤ log (n:ℝ) at hlog
  have hpow : Λ n ≤ Λ n ^ ((17:ℝ)/5) := Real.self_le_rpow_of_one_le hl (by norm_num)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (hpow.trans (le_mul_of_one_le_right (zero_le_one.trans (hl.trans hpow)) hlog))
    (by unfold cubeTime; positivity)

private theorem coupling_limit (hR : 0 < R) (hC : 0 < C) (hΛ : Tendsto Λ atTop atTop)
    (hl : Tendsto (fun n => Λ n/cubeTime n) atTop (𝓝 0)) :
    Tendsto (fun n => (2*R*Λ n+1)*(C/cubeTime n+8/(n:ℝ))) atTop (𝓝 0) := by
  have h := hl.const_mul ((2*R+1)*(C+8))
  rw [mul_zero] at h
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hΛ.eventually_gt_atTop 0] with n hn
    unfold cubeTime
    positivity
  filter_upwards [hΛ.eventually_ge_atTop 1,hn] with n hL hn'
  have ht : 0 < cubeTime n := by
    have := zero_lt_one.trans_le hn'
    unfold cubeTime
    positivity
  have hm : cubeTime n ≤ (n:ℝ) := rpow_le_self_of_one_le hn' (by norm_num)
  have hp := zero_lt_one.trans_le hL
  calc
    _ ≤ (2*R+1)*Λ n*(C/cubeTime n+8/cubeTime n) := by
      gcongr
      linarith only [hL]
    _ = _ := by ring

private theorem cell_eventually {A : ℝ} (hA : 1 ≤ A) (hm : 0 < m)
    (hΛ : Tendsto Λ atTop atTop) (hl : Tendsto (fun n => Λ n/cubeTime n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ (n:ℝ)*(m*(A*(Λ n)^(-(2:ℝ)/5))/cubeTime n) := by
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (2/m),hΛ.eventually_ge_atTop 1,
    hl.eventually (gt_mem_nhds zero_lt_one)] with n ht' hL hs
  have ht₀ := (by positivity : 0 < 2/m).trans_le ht'
  have hp := zero_lt_one.trans_le hL
  have hs' : Λ n ≤ cubeTime n := ((div_lt_one ht₀).mp hs).le
  have hd : (cubeTime n)⁻¹ ≤ A*(Λ n)^(-(2:ℝ)/5) := by
    calc
      _ ≤ (Λ n)⁻¹ := inv_anti₀ hp hs'
      _ ≤ (Λ n)^(-(2:ℝ)/5) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hA
  calc
    2 ≤ cubeTime n*m := (div_le_iff₀ hm).mp ht'
    _ = (n:ℝ)*(m*(cubeTime n)⁻¹/cubeTime n) := by
      rw [← cubeTime_cube n]
      field_simp
    _ ≤ _ := by gcongr

theorem tie_limit (hR : 0 < R) (hm : 0 < m) (hC : 0 < C) (hH : 0 < H)
    (_hB : 0 ≤ B) (_hJ : 0 ≤ J) (hε : 0 < ε) (hΛ : Tendsto Λ atTop atTop)
    (hω : ∀ᶠ n in atTop, 0 ≤ ω n)
    (hu : Tendsto (fun n : ℕ => Λ n ^ ((17:ℝ)/5) * (log (n:ℝ)/cubeTime n)) atTop (𝓝 0))
    (ho : Tendsto (fun n => Λ n ^ ((17:ℝ)/5) * ω n) atTop (𝓝 0)) :
    ∃ A ≥ (1:ℝ), ∃ K > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ n in atTop,
      let s := (Λ n)^(-(1:ℝ)/5)
      let w := A*(Λ n)^(-(2:ℝ)/5)
      let e := H*K*stepRate (Λ n) 0 (log (n:ℝ)/cubeTime n) (ω n)
      0 < w ∧ w ≤ R ∧ 2 ≤ (n:ℝ)*(m*w/cubeTime n) ∧ 0 ≤ e ∧ 2*e ≤ 1 ∧
      (2*R*Λ n+1)*(C/cubeTime n+8/(n:ℝ)) + 6*B/K + s*tieMeanBound (Λ n) R m w e +
        6*K*δ + 4*√(J/A) + 6*K*δ ≤ ε := by
  have hcut : 0 < ε/5 := by positivity
  have hA₀ := ((tendsto_id (α := ℝ) (x := atTop)).const_div_atTop J).sqrt.const_mul 4
  rw [sqrt_zero,mul_zero] at hA₀
  obtain ⟨A,hA,hA'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hA₀.eventually (gt_mem_nhds hcut))).exists
  have hK₀ := (tendsto_id (α := ℝ) (x := atTop)).const_div_atTop (6*B)
  obtain ⟨K,hK,hK'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hK₀.eventually (gt_mem_nhds hcut))).exists
  let δ := ε/(60*K)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : 6*K*δ = ε/10 := by unfold δ; field_simp; norm_num
  refine ⟨A,hA,K,hK,δ,hδ,?_⟩
  have hA₁ := zero_lt_one.trans_le hA
  have hl := grid_limit hΛ hu
  have hw : Tendsto (fun n => A*(Λ n)^(-(2:ℝ)/5)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/5)).comp hΛ).const_mul A
  have hlog : ∀ᶠ n : ℕ in atTop, 0 ≤ log (n:ℝ)/cubeTime n :=
    .of_forall fun n => div_nonneg (log_natCast_nonneg n) (by unfold cubeTime; positivity)
  let e := fun n => H*K*stepRate (Λ n) 0 (log (n:ℝ)/cubeTime n) (ω n)
  have he₀ : ∀ᶠ n in atTop, 0 ≤ e n := by
    filter_upwards [hΛ.eventually_ge_atTop 1,hlog,hω] with n hn hn' hn''
    exact mul_nonneg (by positivity) (stepRate_nonneg hn hn' hn'')
  have he : Tendsto (fun n => (Λ n)^((17:ℝ)/5)*e n) atTop (𝓝 0) := by
    simpa only [e,mul_zero,mul_left_comm (H*K)] using
      (stepRate_one_limit (hΛ.eventually_ge_atTop 1) hlog hu ho).const_mul (H*K)
  have htie := tieMeanBound_tendsto hA₁ hm hR hΛ he₀ he
  filter_upwards [hΛ.eventually_ge_atTop 1,hw.eventually (gt_mem_nhds hR),
    cell_eventually hA hm hΛ hl,he₀,he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (coupling_limit hR hC hΛ hl).eventually (gt_mem_nhds hcut),
    htie.eventually (gt_mem_nhds hcut)] with n hn hnw hc hen he' hf ht
  have := zero_lt_one.trans_le hn
  refine ⟨by positivity,hnw.le,hc,hen,?_,?_⟩
  · have hle := le_mul_of_one_le_left hen (one_le_rpow hn (by norm_num : (0:ℝ) ≤ 17/5))
    linarith only [hle,he']
  · change 4*√(J/A) < ε/5 at hA'
    change 6*B/K < ε/5 at hK'
    linarith only [hA',hK',hδ',hf,ht]

end OracleCount.GridCone
