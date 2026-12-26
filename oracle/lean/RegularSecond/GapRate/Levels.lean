module

public import RegularSecond.Formula.Lower
public import RegularSecond.Select.Likely
public import RegularSecond.Noise.WinCov

/-! # The hindsight loss and exceptional lists on the unit interval

The inner window has almost the full exponent 3/4. Its best noise
improves the loss by at least 99% of the gain scale. The maximum gain
on a list of exponent 13/20 is below 96% of that scale.
The probabilities of both exceptions decay polynomially in n. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Gap
open Formula

variable {f f' : ℝ → ℝ}

/-- Every shrinking window eventually lies inside any fixed relative window. -/
private theorem window_sub (hf : UnitH1 f f') {T : ℕ} (hT : 2 ≤ T) {η : ℝ} (hη : η < 1/4) :
    ∀ᶠ n : ℕ in atTop, window f' η n ⊆ Formula.win f' T n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  filter_upwards [(tendsto_bestCount_rpow hA (show 0 < 1/4-η by linarith)).eventually_ge_atTop
    (T:ℝ),eventually_gt_atTop 0] with n h hn m hm
  have hb := bestCount_pos hA hn
  apply (mem_win (by omega) hb).mpr
  calc (T:ℝ) * |(m:ℝ) - bestCount f' n| ≤
        bestCount f' n ^ (1/4-η) * bestCount f' n ^ (3/4+η) := by
          gcongr;exact mem_window.mp hm
    _ = _ := by rw [← rpow_add hb,show 1/4-η+(3/4+η) = 1 by ring,rpow_one]

/-- There is a count attaining the required loss, except with polynomially small probability. -/
theorem low_rate (hf : UnitDensity f f') : ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ¬ ∃ m : ℕ, 0 < m ∧
      lossAt f m X ≤ floorRisk f' n - (1 - 1/100) * unitScale f f' n} ≤
        ENNReal.ofReal ((n:ℝ)^(-α)) := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  let η : ℝ := 1/1000
  have hη : 0 < η := by unfold η;norm_num
  have hη' : η < 1/4 := by unfold η;norm_num
  have hε : (0:ℝ) < 1/400 := by norm_num
  obtain ⟨C,hC,hR⟩ := hf.risk_expansion
  obtain ⟨B,_,hE⟩ := near_error hA hC
  obtain ⟨T,hT,α,hα,h⟩ := unit_noise_lower_rate hf.toUnitH1 hε
    (show 0 < 3/4 + -η by linarith)
  refine ⟨α,hα,?_⟩
  have hw := Noise.window_card hf.toUnitH1 (show -η < 1/4 by linarith)
    (show -(3/4) < -η by linarith)
  filter_upwards [h,hE,hw,window_sub hf.toUnitH1 hT (show -η < 1/4 by linarith),
    window_near hA hη', inner_window hA hη hη', small_scale hf.toUnitH1 (B+4) hε,
    scale_facts hf.toUnitH1 1] with n h hE hw hs hn hi he ⟨hn0,hb,_,hl,hγ,_⟩
  let S := window f' (-η) n
  have hlev : 399/400 ≤ lev (bestCount f' n) S.card := by
    have h1 := log_le_log (show 0 < bestCount f' n ^ (3/4 + -η)
      from rpow_pos_of_pos (by linarith) _) hw.1
    rw [log_rpow (by linarith)] at h1
    refine le_sqrt_of_sq_le ?_
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    unfold S
    unfold η at h1 ⊢
    linarith
  refine le_trans (measure_mono_ae ?_) (h S hs hw.1)
  filter_upwards [hf.toUnitH1.ae_mem n] with X hX hbad m hm
  obtain ⟨hm',hg⟩ := hi m hm
  have hcl := hn m hm'
  have hm0 := hcl.pos hA hn0
  have bad := lt_of_not_ge (fun hle => hbad ⟨m,hm0,hle⟩)
  rw [lossAt_eq_noise hf.toUnitH1 hm0 hn0 hX] at bad
  unfold gap at hg
  have hbnd := (abs_le.mp (hR n m hn0 hm0)).2
  have hp : 0 ≤ (n:ℝ)^(-(7/8):ℝ) := by positivity
  linarith only [hE m hcl,hg,hbnd,hp,bad,he,hγ,mul_le_mul_of_nonneg_right hlev hγ.le]

/-- Uniform over deterministic lists, including the empty list. -/
theorem list_rate (hf : UnitDensity f f') : ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ,
    S ⊆ window f' (1 / 20) n → (S.card : ℝ) ≤ bestCount f' n ^ (13/20 : ℝ) →
    sampleLaw f n {X | ¬ ∀ m ∈ S, -quadPart 0 lossWeights f m X ≤ 96 / 100 * unitScale f f' n} ≤
      ENNReal.ofReal ((n:ℝ)^(-α)) := by
  obtain ⟨T,hT,α,hα,h⟩ := unit_noise_upper_rate hf.toUnitH1
    (show (0:ℝ) < 1/100 by norm_num)
  refine ⟨α,hα,?_⟩
  filter_upwards [h,window_sub hf.toUnitH1 hT (show (1/20:ℝ) < 1/4 by norm_num),
    scale_facts hf.toUnitH1 1] with n h hw ⟨_,hb,_,hl,hγ,_⟩ S hS hc
  have hlev : lev (bestCount f' n) S.card ≤ 95/100 := by
    refine lev_le (by linarith) (by norm_num) ?_
    have hu : log (S.card : ℝ) ≤ 13 / 20 * log (bestCount f' n) := by
      rcases Nat.eq_zero_or_pos S.card with h0 | h0
      · rw [h0, Nat.cast_zero, log_zero];linarith
      · rw [← log_rpow (by linarith)]
        exact log_le_log (by exact_mod_cast h0) hc
    linarith
  refine (measure_mono fun X hX => ?_).trans (h S (hS.trans hw))
  simp only [mem_ofPred_eq, not_forall, not_le] at hX
  obtain ⟨m,hm,hm'⟩ := hX
  refine ⟨m,hm,?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hγ.le) hm'

end OracleCount.RegularSecond.Gap
