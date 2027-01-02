module
public import Penalised.FastSlopeSumOptimal
public import Penalised.FastExample
import Mathlib.Tactic

/-! Nonvacuous instance of the sharp price theorem. See oracle/notes/critical-optimum.md, Which deterministic price minimises expected loss? -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumPriceExample
open Real Set Filter Topology MeasureTheory MarkedPieces AttainedFamily AttainedPrice
open scoped Classical

def line (x : ℝ) := 1/2 + x
def width (n : ℕ) := (n:ℝ)^(-(1/2:ℝ))

theorem pieces : H1Density line ∧ Conditions line {(0,1)} {(0,1)} (1/2) (3/2) := by
  have hs : ContDiff ℝ 1 line := by unfold line; fun_prop
  have hf : H1Density line := by
    refine ⟨hs.contDiffOn.absolutelyContinuousOnInterval,
      ((hs.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _,
      fun x hx => by unfold line; linarith [hx.1], ?_⟩
    unfold line
    rw [intervalIntegral.integral_add (by simp) (by simp)]
    norm_num
  have hlo (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 1/2 ≤ ext line x := by
    rw [ext_eq hx,line]; linarith [hx.1]
  have hhi (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ext line x ≤ 3/2 := by
    rw [ext_eq hx,line]; linarith [hx.2]
  refine ⟨hf,one_bin,Finset.Subset.refl _,by norm_num,hlo,hhi,?_,fun e he h => (h he).elim⟩
  intro e he
  obtain rfl := Finset.mem_singleton.mp he
  refine ⟨fun _ => 1,1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num,
    le_rfl,le_rfl,?_,hf.dens.cont,continuousOn_const,?_,hlo,hhi,zero_le_one,
    by simp,by simp,le_rfl,?_⟩
  · intro x hx y hy
    rw [ext_eq hx,ext_eq hy,line,line,add_sub_add_left_eq_sub,one_mul]
  · intro x _
    exact (hasDerivAt_id' x).const_add (1/2:ℝ)
  intro x _ y _
  simp

theorem regime : ScanSampleRate.Regime atTop id (gap width)
    (fun n => (countScale (gap width) n)⁻¹) width := by
  apply ScanSampleRate.Regime.of_gap tendsto_id dense_half.gap_top dense_half.positive
  have hh : Tendsto (fun n : ℕ => (log (n:ℝ))^3 / (n:ℝ)^(1/2:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hh,?_⟩)).congr' ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have := log_pos hn'
    simp only [mem_Ioi]
    positivity
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Pi.inv_apply,inv_div,id_eq]
  congr 1
  nth_rw 2 [← rpow_one (n:ℝ)]
  rw [← rpow_add hn']
  norm_num

/-- All fixed fitting and evaluation powers, including least squares at α = γ = 1. -/
theorem linear {α γ : ℝ} (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    let V := gap width
    let W := fun n => (countScale V n)⁻¹
    ∃ E, Family id V W width line α E ∧
      ∀ Z : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ Z n) →
        (Tendsto (scaledGap γ line W V E Z) atTop (𝓝 0) ↔
          Tendsto (LocatePrice.correction Z V) atTop (𝓝 (star γ line {(0,1)}))) := by
  obtain ⟨E,r⟩ := exists_family regime ha line
  exact ⟨E,r,fun _ hz => SlopeSumOptimal.optimal r pieces.1 pieces.2
    (Finset.singleton_nonempty _) hg hz⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumPriceExample
