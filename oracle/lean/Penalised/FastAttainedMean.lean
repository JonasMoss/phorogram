module
public import Penalised.FastAttainedProbability
import Mathlib.Tactic

/-! Uniform integrability of the scaled long-bin loss, including the prescribed mixture at power zero. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedMean
open Real MeasureTheory Set Filter Topology MarkedBase ScanSampleRate AttainedProbability
open scoped Classical

variable {f g : ℝ → ℝ} {b U T γ α M : ℝ} {w p : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

theorem light (hw : Dense w) (γ : ℝ) : LightMix w (mix γ) := by
  change LightMix w (fun i => mix γ i)
  by_cases h : γ = 0
  · simpa [mix,h] using hw.uniform_mix
  simpa [mix,h] using LightMix.raw w

theorem bounds {n : ℕ} {D : Bins} {v : ℝ} (H : MarkedCell.Model f g b U T)
    (hg : 0 ≤ γ) (hn : 2 ≤ n) (hd : Valid v D) (X : Fin n → ℝ) (d : ℝ) :
    0 ≤ powerLoss γ (mix γ n) f X (longs D d) ∧
    powerLoss γ (mix γ n) f X (longs D d) ≤ powerLoss γ (mix γ n) f X D ∧
    powerLoss γ (mix γ n) f X D = loss γ f X D 1 univ := by
  have hm (e) (he : e ∈ D) := MarkedCrude.nonneg (X := X) H.positive hg hn (e := e)
    (hd.1.proper _ he)
  refine ⟨Finset.sum_nonneg fun e he => hm e (Finset.mem_filter.mp he).1,
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e he _ => hm e he,?_⟩
  have eq : bins D 1 univ = D := by
    ext e
    rw [MarkedBase.mem_bins]
    refine ⟨And.left,fun h => ?_⟩
    obtain ⟨hl,_,hr⟩ := hd.1.proper e h
    exact ⟨h,by linarith,trivial⟩
  rw [loss,eq]
  rfl

variable (H : MarkedCell.Model f g b U T) (m : Model f g α M) (hg : 0 ≤ γ)
    (hw : Dense w) (reg : Regime atTop id (Fast.gap w) (fun i => (countScale (Fast.gap w) i)⁻¹) w)
    (hp : Tendsto p atTop (𝓝 1)) (he : PriceRows f α w p E)
include H m hg hw reg hp he

theorem mean_abs
    (hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (longLoss γ f E w n) (μ n)) :
    (∀ᶠ n in atTop, Integrable (longLoss γ f E w n) (μ n)) ∧
    Tendsto (fun n => ∫ X, |(δ n)^2 * longLoss γ f E w n X - allocation f g γ/2| ∂μ n)
      atTop (𝓝 0) := by
  have := m.dens.prob
  have band : PriceBand p := ⟨1/16,by norm_num,by norm_num,
    hp.eventually (Icc_mem_nhds (by norm_num) (by norm_num))⟩
  obtain ⟨J,hJ,k,hall⟩ := MarkedCrude.polynomial reg H.dens H.positive hg
  obtain ⟨W,C,hW,hC,hbnd⟩ := m.band_integrable_envelope hw band he
  obtain ⟨c,B,_,hB,hrel⟩ := hw.relative_poly k m.dens m.means m.a_pos m.A_pos
  obtain ⟨a,V,ha,h1,ha',hv,hf⟩ := power_range m.dens.cont m.regular.pos m.a_pos m.A
  obtain ⟨K,hK,hk⟩ := curvature_cap ha (h1.1.trans h1.2) γ
  have hmix := light hw γ
  apply mean_abs_poly k m.dens hw hmeas (AttainedProbability.limit H m hg hw reg hp he)
    hJ (show 0 < K*W+1 by positivity) hB (show 0 < K*C by positivity)
  · filter_upwards [hall,he,eventually_ge_atTop 2] with n hn hfit h₂
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    filter_upwards [hfit] with X hx
    obtain ⟨h₁,h₃,h₄⟩ := bounds H hg h₂ hx.valid X (splitAt (δ n) (Λ n))
    refine ⟨h₁,h₃.trans ?_⟩
    rw [h₄]
    exact (le_abs_self _).trans ((hn X _ 1 univ hx.valid).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn' (Nat.le_succ _)) hJ.le))
  have hr : Tendsto (fun n => c*relativeRate w n) atTop (𝓝 0) := by
    simpa using hw.relative_zero.const_mul c
  have hs := hmix.small.const_mul (2*K*V*V)
  rw [mul_zero] at hs
  filter_upwards [hbnd,hrel,he,hmix.valid,hr.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ)<1/2)),hs.eventually (ge_mem_nhds zero_lt_one),eventually_ge_atTop 2]
    with n hbd hrel hfit hε hr' hs' hn
  obtain ⟨R,hR,hi,hmean,hgood⟩ := hbd
  refine ⟨fun X => K*R X,{X | ¬ Relative f X (w n) (c*relativeRate w n)},
    fun X => mul_nonneg hK.le (hR X),hi.const_mul _,?_,hrel,?_⟩
  · rw [integral_const_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hmean hK.le
  filter_upwards [hgood,hfit] with X hx hD hz
  obtain ⟨hdev,hraw⟩ := power_loss_good m.dens.cont m.means m.a_pos hg ha h1 ha' hv hf
    hK hk hr' (not_not.mp hz) hD.valid hε
  have hu := (bounds H hg hn hD.valid X (splitAt (δ n) (Λ n))).2.1
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg (δ n))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hdev).2 (sq_nonneg (δ n)),
    mul_le_mul_of_nonneg_left hraw (sq_nonneg (δ n)),hs',mul_le_mul_of_nonneg_left hx hK.le]

end OracleCount.Penalised.Extreme.Fast.AttainedMean
