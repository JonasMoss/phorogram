module

public import RoughRisk.Slope.Main

/-! # The slope exists under condition (A)

On an interval of length at most η the sums of b(I)^(2/3) are at most 1. So the results for one
interval give `SlopeExists` with finitely many equal bins. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk

variable {f : ℝ → ℝ} {M c e V : ℝ} {S : Finset (ℝ × ℝ)}

/-- A family in [c,e] has total length at most e - c. -/
theorem Family.len_le (hS : Family S) (h : ∀ I ∈ S, c ≤ I.1 ∧ I.2 ≤ e) (hce : c ≤ e) :
    len S ≤ e - c := by
  have h1 := measure_biUnion_finset (μ := volume) hS.disj fun _ _ => measurableSet_Ioc
  have h2 : volume (⋃ I ∈ S, Ioc I.1 I.2) ≤ volume (Ioc c e) :=
    measure_mono (iUnion₂_subset fun I hI => Ioc_subset_Ioc (h I hI).1 (h I hI).2)
  simp only [Real.volume_Ioc] at h1 h2
  rw [h1, ← ENNReal.ofReal_sum_of_nonneg fun I hI => (sub_pos.mpr (hS.sub I hI).2.1).le] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hce)).mp h2

theorem Family.len_le_one (hS : Family S) : len S ≤ 1 := by
  simpa using hS.len_le (fun I hI => ⟨(hS.sub I hI).1, (hS.sub I hI).2.2⟩) zero_le_one

/-- The unit interval is a finite union of intervals with small roughness. -/
theorem NoGather.cells (hA : NoGather f) :
    ∃ N : ℕ, 0 < N ∧ ∀ i < N, RoughOn f ((i:ℝ)/N) (((i:ℝ)+1)/N) 1 := by
  obtain ⟨η, hη, h⟩ := hA 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1/η)
  have hN' : (0:ℝ) < N := (by positivity : 0 < 1/η).trans hN
  refine ⟨N, by exact_mod_cast hN', fun i _ S hS hI => h S hS ?_⟩
  refine (hS.len_le hI (by gcongr; linarith)).trans ?_
  rw [← sub_div, add_sub_cancel_left]
  exact (one_div_lt hη hN').mp hN |>.le

theorem slope_rpow (d : ℝ) : |d| ^ (2/3:ℝ) = 12 ^ (1/3:ℝ) * (d^2/12) ^ (1/3:ℝ) := by
  rw [← Real.mul_rpow (by norm_num) (by positivity), mul_div_cancel₀ _ (by norm_num), ← sq_abs,
    ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg d)]
  norm_num

/-- (f |slope|)^(2/3) is integrable on an interval with finite roughness. -/
theorem rate_integrable (h : BDens f M) (hc : 0 ≤ c) (hce : c < e) (he : e ≤ 1)
    (hV : RoughOn f c e V) : IntegrableOn (roughRate f) (Ioc c e) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hm : AEStronglyMeasurable (slope f) (volume.restrict (Ioo c e)) :=
    slope_meas h ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_slope h hc he hV))
  have h1 : Integrable (fun x => (slope f x ^ 2 / 12) ^ (1/3:ℝ)) (volume.restrict (Ioo c e)) := by
    refine ⟨((hm.aemeasurable.pow_const 2).div_const 12).pow_const _ |>.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)]
    exact (slope_bound h hc hce he hV).trans_lt ENNReal.ofReal_lt_top
  refine (h1.const_mul (M ^ (2/3:ℝ) * 12 ^ (1/3:ℝ))).mono'
    ((h.meas.aemeasurable.mul (continuous_abs.measurable.comp_aemeasurable hm.aemeasurable)).pow_const _).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h0 := h.nonneg x
  rw [roughRate, Real.norm_of_nonneg (by positivity), Real.mul_rpow h0 (abs_nonneg _), slope_rpow,
    mul_assoc]
  gcongr
  exact h.le x

/-- **The bound for J.** If the sums of b(I)^(2/3) are at most V, then
∫ (f |slope|)^(2/3) ≤ 12^(1/3) M^(2/3) V. -/
theorem rate_le (h : BDens f M) (hV0 : 0 ≤ V) (hV : ∀ S, Family S → rough f S ≤ V) :
    ∫ x in (0:ℝ)..1, roughRate f x ≤ 12 ^ (1/3:ℝ) * M ^ (2/3:ℝ) * V := by
  have hM := h.M_nonneg
  have h1 := slope_bound h le_rfl zero_lt_one le_rfl fun S hS _ => hV S hS
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have h2 (x : ℝ) : ENNReal.ofReal ‖roughRate f x‖ ≤ ENNReal.ofReal (12 ^ (1/3:ℝ) * M ^ (2/3:ℝ)) *
      ENNReal.ofReal ((slope f x ^ 2 / 12) ^ (1/3:ℝ)) := by
    have h0 := h.nonneg x
    rw [← ENNReal.ofReal_mul (by positivity), roughRate, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow h0 (abs_nonneg _), slope_rpow]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ M ^ (2/3:ℝ) * (12 ^ (1/3:ℝ) * (slope f x ^ 2 / 12) ^ (1/3:ℝ)) := by
          gcongr
          exact h.le x
      _ = _ := by ring
  refine (Real.le_norm_self _).trans ((norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_))
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (q := V) (by positivity)]
  gcongr

/-- **Lemma 1.** A bounded density with condition (A) has a mean square slope almost everywhere,
and (f |slope|)^(2/3) is integrable. -/
theorem slopeExists : SlopeExists := by
  intro f M h hA
  obtain ⟨N, hN, hV⟩ := hA.cells
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h0 (i : ℕ) : 0 ≤ (i:ℝ)/N := by positivity
  have h1 (i : ℕ) (hi : i < N) : ((i:ℝ)+1)/N ≤ 1 := by
    rw [div_le_one hN']; exact_mod_cast hi
  have hcov {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : ∃ i < N, x ∈ Ioc ((i:ℝ)/N) (((i:ℝ)+1)/N) := by
    obtain ⟨i, hi⟩ : ∃ i : ℕ, ⌈x*N⌉₊ = i+1 :=
      Nat.exists_eq_add_one.mpr (Nat.ceil_pos.mpr (mul_pos hx.1 hN'))
    have h2 : x*N ≤ i+1 := by
      have := Nat.le_ceil (x*N); rw [hi] at this; exact_mod_cast this
    have h3 : (i:ℝ) < x*N := Nat.lt_ceil.mp (by omega)
    refine ⟨i, ?_, (div_lt_iff₀ hN').mpr h3, (le_div_iff₀ hN').mpr h2⟩
    have : (i:ℝ) < N := h3.trans_le (by nlinarith [hx.2])
    exact_mod_cast this
  have hae : ∀ᵐ x ∂unitVol, SlopeAt f x (slope f x) := by
    have h2 : ∀ᵐ x, ∀ i : ℕ, i < N → x ∈ Ioo ((i:ℝ)/N) (((i:ℝ)+1)/N) → SlopeAt f x (slope f x) :=
      ae_all_iff.mpr fun i => by
        by_cases hi : i < N
        · exact (ae_slope h (h0 i) (h1 i hi) (hV i hi)).mono fun x hx _ => hx
        · exact ae_of_all _ fun x hx => absurd hx hi
    have h3 : ∀ᵐ x : ℝ, ∀ i : ℕ, x ≠ ((i:ℝ)+1)/N := ae_all_iff.mpr fun i => Measure.ae_ne volume _
    rw [unitVol, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h2, h3] with x h2 h3 hx
    obtain ⟨i, hi, hxi⟩ := hcov hx
    exact h2 i hi ⟨hxi.1, hxi.2.lt_of_ne (h3 i)⟩
  refine ⟨hae, slope_meas h hae, ?_⟩
  have h4 : IntegrableOn (roughRate f) (⋃ i ∈ Finset.range N, Ioc ((i:ℝ)/N) (((i:ℝ)+1)/N)) := by
    refine integrableOn_finset_iUnion.mpr fun i hi => ?_
    exact rate_integrable h (h0 i) (by gcongr; linarith) (h1 i (Finset.mem_range.mp hi))
      (hV i (Finset.mem_range.mp hi))
  refine h4.mono_set fun x hx => ?_
  obtain ⟨i, hi, hxi⟩ := hcov hx
  exact mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hi)) hxi

end OracleCount.RoughRisk
