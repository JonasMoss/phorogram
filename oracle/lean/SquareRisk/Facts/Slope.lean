module

public import SquareRisk.Facts.Root

/-! # The slope: `squareSlope`

`ae_slopeAt` is Lemma 1 of `RoughRisk` for a function with a locally integrable square. Applied to
f² and with `slope_root`, `slope_zero` it gives the statement for f. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

namespace Facts
variable {f g : ℝ → ℝ} {c e V : ℝ}

theorem slope_int (h : Loc g) (hc : 0 ≤ c) (hce : c < e) (he : e ≤ 1) (hV : RoughOn g c e V) :
    IntegrableOn (fun x => |RoughRisk.slope g x| ^ (2/3:ℝ)) (Ioc c e) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hm : AEStronglyMeasurable (RoughRisk.slope g) (volume.restrict (Ioo c e)) :=
    slope_meas h ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_slope h hc he hV))
  have h1 : Integrable (fun x => (RoughRisk.slope g x ^ 2 / 12) ^ (1/3:ℝ))
      (volume.restrict (Ioo c e)) := by
    refine ⟨((hm.aemeasurable.pow_const 2).div_const 12).pow_const _ |>.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)]
    exact (slope_bound h hc hce he hV).trans_lt ENNReal.ofReal_lt_top
  exact (h1.const_mul (12 ^ (1/3:ℝ))).congr (ae_of_all _ fun x => (slope_rpow _).symm)

/-- **Lemma 1 without a bound.** -/
theorem ae_slopeAt (h : Loc g) (hA : NoGather g) :
    (∀ᵐ x ∂unitVol, SlopeAt g x (RoughRisk.slope g x)) ∧
      Integrable (fun x => |RoughRisk.slope g x| ^ (2/3:ℝ)) unitVol := by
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
  constructor
  · have h2 : ∀ᵐ x, ∀ i : ℕ, i < N → x ∈ Ioo ((i:ℝ)/N) (((i:ℝ)+1)/N) →
        SlopeAt g x (RoughRisk.slope g x) :=
      ae_all_iff.mpr fun i => by
        by_cases hi : i < N
        · exact (ae_slope h (h0 i) (h1 i hi) (hV i hi)).mono fun x hx _ => hx
        · exact ae_of_all _ fun x hx => absurd hx hi
    have h3 : ∀ᵐ x : ℝ, ∀ i : ℕ, x ≠ ((i:ℝ)+1)/N := ae_all_iff.mpr fun i => Measure.ae_ne volume _
    rw [unitVol, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h2, h3] with x h2 h3 hx
    obtain ⟨i, hi, hxi⟩ := hcov hx
    exact h2 i hi ⟨hxi.1, hxi.2.lt_of_ne (h3 i)⟩
  · have h4 : IntegrableOn (fun x => |RoughRisk.slope g x| ^ (2/3:ℝ))
        (⋃ i ∈ Finset.range N, Ioc ((i:ℝ)/N) (((i:ℝ)+1)/N)) := by
      refine integrableOn_finset_iUnion.mpr fun i hi => ?_
      exact slope_int h (h0 i) (by gcongr; linarith) (h1 i (Finset.mem_range.mp hi))
        (hV i (Finset.mem_range.mp hi))
    refine h4.mono_set fun x hx => ?_
    obtain ⟨i, hi, hxi⟩ := hcov hx
    exact mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hi)) hxi

end Facts
open Facts

/-- **The slope of f and of f², almost everywhere.** -/
theorem squareSlope : SquareSlope := by
  intro f hf hA
  have hn := nice_cut hf
  have he := cut_eqOn f
  obtain ⟨hD, hi⟩ := ae_slopeAt hn.two (noGather_congr (sq_eqOn he) hA)
  set D := RoughRisk.slope (sq (cut f))
  -- the slope of f at almost every point
  have h1 : ∀ᵐ x ∂unitVol, (0 < f x → SlopeAt f x (RoughRisk.slope f x)) ∧
      (f x = 0 → SlopeAt (sq f) x 0) ∧ RoughRisk.slope f x = D x/(2*f x) := by
    filter_upwards [hD, ae_Ioo] with x hx hx1
    have e : cut f x = f x := he ⟨hx1.1, hx1.2.le⟩
    rcases (hf.nonneg x).eq_or_lt with h0 | h0
    · have hd : D x = 0 := slope_zero hn.two (sq_nonneg' _) (by rw [sq, e, ← h0]; norm_num) hx
      rw [hd] at hx
      refine ⟨fun h => absurd h0 h.ne, fun _ =>
        slopeAt_congr (sq_eqOn he.symm) hx1 hx, ?_⟩
      rw [← h0, mul_zero, div_zero, RoughRisk.slope]
      split_ifs with h
      · exact slope_zero hn.one hn.nonneg (e.trans h0.symm)
          (slopeAt_congr he hx1 h.choose_spec)
      · rfl
    · have h2 := slope_root hn (by rwa [e]) hx
      rw [e] at h2
      have h3 := slopeAt_congr he.symm hx1 h2
      exact ⟨fun _ => h3.slopeAt, fun h => absurd h h0.ne',
        unique (slopeAt_congr he hx1 h3.slopeAt) h2 hn.one⟩
  have hm : AEStronglyMeasurable (RoughRisk.slope f) unitVol :=
    (((slope_meas hn.two hD).aemeasurable.div (hf.meas.aemeasurable.const_mul 2)).congr
      (h1.mono fun x hx => hx.2.2.symm)).aestronglyMeasurable
  refine ⟨⟨h1.mono fun x hx => hx.1, hm, ?_⟩, h1.mono fun x hx => hx.2.1⟩
  refine hi.mono' ((hf.meas.aemeasurable.mul
    (continuous_abs.measurable.comp_aemeasurable hm.aemeasurable)).pow_const _).aestronglyMeasurable
    (h1.mono fun x hx => ?_)
  have h0 := hf.nonneg x
  rw [roughRate, Real.norm_of_nonneg (by positivity), hx.2.2]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; positivity
  · rw [abs_div, abs_of_pos (by linarith : 0 < 2*f x)]
    have : f x * (|D x| / (2*f x)) = |D x|/2 := by field_simp
    rw [this]; linarith [abs_nonneg (D x)]

end OracleCount.SquareRisk
