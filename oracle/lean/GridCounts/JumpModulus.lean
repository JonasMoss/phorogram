module
public import GridCounts.JumpRate
public import GridCounts.JumpMomentBound
import Mathlib.Tactic

/-! # A modulus at prices smaller than the lattice parameter

For oracle/notes/ratio-one-general.md §1, hypothesis (J).
This controls the joint limit h/θ → 0. In (J) the inner limit
holds h fixed, where the right side below need not be small.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

/-- A quantitative estimate on every sufficiently fine lattice. -/
theorem jump_modulus :
    ∃ C > (0:ℝ), ∀ᶠ θ in 𝓝[>] (0:ℝ), ∀ h ∈ Icc (0:ℝ) 1,
      θ^(-(4:ℝ)/15)*(latticePsi θ (-h) - latticePsi θ h) ∈
        Icc 0 (C*(h/θ)^((1:ℝ)/7)) := by
  have hr : Tendsto (fun θ : ℝ => θ^((1:ℝ)/3)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (by norm_num)
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact rpow_pos_of_pos hθ _
  obtain ⟨C,hC,hc⟩ := jump_rate_cube
  obtain ⟨D,hD,hd⟩ := latticePsi_bounded
  refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
  filter_upwards [hr.eventually hc,hd,latticePsi_regular,self_mem_nhdsWithin]
    with θ hrate hbd hreg hθ h hh
  change 0 < θ at hθ
  obtain ⟨hh0,hh1⟩ := hh
  have ha := hreg.1 (show -h ∈ Icc (-1) 1 by constructor <;> linarith)
    (show h ∈ Icc (-1) 1 by constructor <;> linarith) (neg_le_self hh0)
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr ha),?_⟩
  rcases hh0.eq_or_lt with rfl|hp
  · simp only [neg_zero,sub_self,mul_zero]; positivity
  rcases le_total θ h with hlarge|hsmall
  · rw [mul_sub]
    have hn : 0 ≤ latticePsi θ h := measureReal_nonneg
    refine (sub_le_self _ (mul_nonneg (rpow_pos_of_pos hθ _).le hn)).trans ?_
    have h1 := one_le_rpow ((one_le_div hθ).mpr hlarge) (by norm_num : 0 ≤ (1:ℝ)/7)
    exact (hbd (-h) (by rwa [abs_neg,abs_of_pos hp])).trans
      ((le_max_right C D).trans (le_mul_of_one_le_right (by positivity) h1))
  · let R := (θ/h)^((1:ℝ)/7)
    have hR : 1 ≤ R := one_le_rpow ((one_le_div hp).mpr hsmall) (by norm_num)
    have he : R^7 = θ/h := by
      unfold R
      rw [← rpow_mul_natCast (by positivity)]
      norm_num
    have heq : (θ^((1:ℝ)/3))^3 = θ := by rw [← rpow_mul_natCast hθ.le]; norm_num
    rw [heq] at hrate
    refine (hrate R hR h hp.le (by rw [he,mul_div_cancel₀ _ hp.ne'])).trans ?_
    rw [div_eq_mul_inv,show R⁻¹ = (h/θ)^((1:ℝ)/7) by
      unfold R; rw [← inv_rpow (by positivity),inv_div]]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- The normalized difference tends to zero on every joint approach with
nonnegative tilt and h/θ → 0. -/
theorem jump_relative {ι : Type*} {l : Filter ι} {θ h : ι → ℝ}
    (ht : Tendsto θ l (𝓝[>] 0)) (hh : ∀ᶠ i in l, 0 ≤ h i)
    (hr : Tendsto (fun i => h i / θ i) l (𝓝 0)) :
    Tendsto (fun i => (θ i)^(-(4:ℝ)/15)*(latticePsi (θ i) (-h i) - latticePsi (θ i) (h i)))
      l (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := jump_modulus
  have hz := (hr.rpow_const_nhds_zero (by norm_num : 0 < (1:ℝ)/7)).const_mul C
  rw [mul_zero] at hz
  have hb : ∀ᶠ i in l, h i ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hh,ht.eventually (Ioo_mem_nhdsGT one_pos),hr.eventually (gt_mem_nhds one_pos)]
      with i hi hθ hi'
    exact ⟨hi,((div_lt_one hθ.1).mp hi').le.trans hθ.2.le⟩
  have he := ((ht.eventually hc).and hb).mono fun i hi => hi.1 _ hi.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

end OracleCount.GridCone
