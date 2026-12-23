import Greedy.Clipped
import Greedy.SampleLaw

/-! # A full-support envelope controls the fitted slope

We may charge a sample to the exception only if the clipped slope
is below half the true slope, up to a null set.
-/

open Filter MeasureTheory OracleCount OracleCount.GeneralPilot GreedyLimits
  GreedyAffine GreedyCoverage GreedyDisplacement
open scoped Topology
noncomputable section
namespace GreedyEmpirical

variable {n : ℕ} {b W : ℝ} {F : Forest (Fin n → ℝ)}

theorem full_window {f : ℝ → ℝ} (hf : H1Density f) (hn : 2 ≤ n) (hw : Bound f 1 W) :
    ∃ S : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ S X) ∧
      Integrable (fun X => S X ^ 32) (sampleLaw f n) ∧
      (∫ X, S X ^ 32 ∂sampleLaw f n) ≤ W * (scale n)^16 ∧
      ∀ᵐ X ∂sampleLaw f n, (∀ i, X i ∈ Set.Ioo (0:ℝ) 1) ∧ Counts f X 0 1 (S X) := by
  have ht : 1 ≤ scale n := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hpos := zero_lt_one.trans_le ht
  have h : Window f n 1 (scale n) 0 1 := by
    refine ⟨le_rfl,zero_le_one,le_rfl,?_⟩
    rw [hf.dens.prim_one,prim_zero,sub_zero,one_mul,div_self hpos.ne']
  obtain ⟨S,hs,hi,hm,hc⟩ := hw n hn _ _ _ hpos
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) ht) h
  have hr := hf.dens.reg n
  rw [hf.law_ext] at hr
  exact ⟨S,hs,hi,hm,(hr.and hc).mono fun _ h => ⟨h.1.mem,h.2⟩⟩

theorem rare_slope (hb : 0 < b) (hb' : b ≤ 2) (hn : 2 ≤ n)
    {S : (Fin n → ℝ) → ℝ} (hs : ∀ X, 0 ≤ S X)
    (hi : Integrable (fun X => S X ^ 32) (sampleLaw (line b) n))
    (hm : (∫ X, S X ^ 32 ∂sampleLaw (line b) n) ≤ W * (scale n)^16)
    (hbnd : ∀ᵐ X ∂sampleLaw (line b) n, scale n ^ 2 * |b - clippedSlope X| ≤ 12 * S X)
    (hbad : ∀ᵐ X ∂sampleLaw (line b) n, X ∈ F.bad → clippedSlope X ≤ b/2) :
    (sampleLaw (line b) n).real F.bad ≤ (W / (b/24)^32) / (scale n)^8 := by
  let μ := sampleLaw (line b) n
  let r := (b/24)*(scale n)^2
  have hp := (GreedyAffine.density hb.le hb').prob
  have ht : 1 ≤ scale n := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have ht' := zero_lt_one.trans_le ht
  have he : F.bad ≤ᵐ[μ] {X | r^32 ≤ S X^32} := by
    filter_upwards [hbnd,hbad] with X hx hh hx'
    apply pow_le_pow_left₀ (by unfold r; positivity)
    have hl : b/2 ≤ |b - clippedSlope X| := by
      linarith only [hh hx',le_abs_self (b - clippedSlope X)]
    unfold r
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (scale n)),hx]
  have hle : μ.real F.bad ≤ μ.real {X | r^32 ≤ S X^32} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)
  have h1 := (mul_le_mul_of_nonneg_left hle (pow_nonneg (by unfold r; positivity) 32)).trans
    ((mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun X => pow_nonneg (hs X) 32) hi (r^32)).trans hm)
  unfold r at h1
  rw [mul_pow,← pow_mul] at h1
  apply (le_div_iff₀ (by positivity)).mpr
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < scale n ^ 16)).mp
  refine le_trans ?_ h1
  calc
    _ = (b/24)^32 * scale n ^ 24 * μ.real F.bad := by unfold μ; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht (by decide : 24 ≤ 2*32)) (by positivity)) measureReal_nonneg

end GreedyEmpirical
