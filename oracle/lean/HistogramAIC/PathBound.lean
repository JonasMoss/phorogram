module
public import Penalised.Fourth
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! A quadratic upper bound with integrable intercept on both halves of Brownian motion. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised.Local

def fee (i : ℕ) (W : Path) := 1000000 * stepOsc W i ^ 4 / ((i:ℝ)+1)^3
def env (W : Path) := ∑' i, ENNReal.ofReal (fee i W)

private theorem env_int :
    Integrable (fun W => (env W).toReal) wiener ∧ ∀ᵐ W ∂wiener, env W ≠ ∞ := by
  have hi (i : ℕ) : Integrable (fee i) wiener :=
    (((stationary_shift i).integrable_comp_of_integrable fourth_int).const_mul _).div_const _
  have hn (i : ℕ) (W : Path) : 0 ≤ fee i W := by unfold fee; positivity
  have hm (i : ℕ) := (hi i).aemeasurable.ennreal_ofReal
  have hs : Summable fun i => ∫ W, fee i W ∂wiener := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3))
    convert h.mul_left (1000000 * ∫ W, osc W ^ 4 ∂wiener) using 1
    funext i
    unfold fee stepOsc
    rw [integral_div, integral_const_mul, integral_shift i fourth_int]
    simp [div_eq_mul_inv]
  have hfin : ∫⁻ W, env W ∂wiener < ∞ := by
    unfold env
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (.of_forall (hn _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hn i)) hs]
    exact ENNReal.ofReal_lt_top
  have hmeas : AEMeasurable env wiener := AEMeasurable.tsum hm
  exact ⟨integrable_toReal_of_lintegral_ne_top hmeas hfin.ne,
    (ae_lt_top' hmeas hfin.ne).mono (fun _ h => h.ne)⟩

private theorem half_bound {W : Path} (hw : env W ≠ ∞) (x : ℝ) (hx : 0 ≤ x) :
    |W x - W 0| ≤ (env W).toReal + (x^2+1)/50 := by
  have h := level_le W le_rfl hx le_rfl
  simp only [Nat.floor_zero,Nat.cast_zero,amount,cells,← Finset.range_eq_Ico] at h
  let m := ⌊x⌋₊ + 1
  have h₁ (i : ℕ) (hi : i ∈ Finset.range m) : stepOsc W i ≤ fee i W + (m:ℝ)/100 := by
    have hu : (i:ℝ)+1 ≤ m := by exact_mod_cast (Finset.mem_range.mp hi : i+1 ≤ m)
    rcases le_total (stepOsc W i) (((i:ℝ)+1)/100) with ht|ht
    · have hh : 0 ≤ fee i W := by unfold fee; positivity
      linarith
    have h₀ : 0 ≤ stepOsc W i := step_nonneg W i
    have hh : stepOsc W i ≤ fee i W := by
      unfold fee
      rw [le_div_iff₀ (by positivity)]
      have hc := pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+1)
        (show (i:ℝ)+1 ≤ 100 * stepOsc W i by linarith) 3
      linarith [mul_le_mul_of_nonneg_left hc h₀]
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  have h₂ : (∑ i ∈ Finset.range m, fee i W) ≤ (env W).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hw,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => by unfold fee; positivity)]
    exact sum_le_tsum _
  refine h.trans ((Finset.sum_le_sum h₁).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hm : (m:ℝ) ≤ x+1 := by simp [m,Nat.floor_le hx]
  nlinarith [sq_nonneg (x-1),pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2]

abbrev Pair := Path × Path
abbrev law := wiener.prod wiener
def W (p : Pair) (x : ℝ) := p.1 (max x 0) + p.2 (max (-x) 0)
def bound (p : Pair) := (env p.1).toReal + (env p.2).toReal + 1

theorem bound_int : Integrable bound law :=
  ((env_int.1.comp_fst wiener).add (env_int.1.comp_snd wiener)).add (integrable_const _)

theorem W_cont (p : Pair) : Continuous (W p) := by unfold W; fun_prop

theorem W_bound : ∀ᵐ p ∂law, ∀ x, |W p x - W p 0| ≤ bound p + x^2/50 := by
  filter_upwards [(measurePreserving_fst (μ := wiener) (ν := wiener)).quasiMeasurePreserving.ae env_int.2,
    (measurePreserving_snd (μ := wiener) (ν := wiener)).quasiMeasurePreserving.ae env_int.2]
    with p h₁ h₂
  intro x
  have a := half_bound h₁ _ (le_max_right x 0)
  have b := half_bound h₂ _ (le_max_right (-x) 0)
  unfold W bound
  rw [neg_zero,max_self,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add a b).trans ?_)
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; linarith
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; linarith

end OracleCount.HistogramAIC.Linear
