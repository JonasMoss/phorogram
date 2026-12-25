module

public import TameBins.GapWinMin
public import TameBins.GapInside
public import TameBins.NormalWindow
public import Rigid.HardRow
public import Rigid.SharedInput
public import Rigid.SharedSmall

/-!
# Cuts in a window are likely

`cuts_likely`: in a compact window of a piece with `f' ≠ 0`, with a probability that tends to one
there is a cut in any given subinterval. The window is the first half of a density on `[0,1]` with
smooth pieces (`Normal.exists_unit`), and for this density `Rigid.exists_row` gives the cut.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Gap
open OracleCount OracleCount.CLT OracleCount.AlmostSure OracleCount.GeneralPilot
open OracleCount.LineCount (LWHP)
open TameBins.Normal (Scaled Moved exists_unit)
open Rigid (LocalCut)

variable {f g : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {t s a b lo hi p₀ q₀ : ℝ} {μ ν : Measure ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **The coupling**, as in `Rigid.zoom_couple`. -/
theorem moved_couple (h : Moved μ ν t s a b) (n : ℕ) :
    HasCounts ((poissonSample μ n).prod (poissonSample ν n))
      (fun ω => mix (Ico (t+s*a) (t+s*b)) (zoom t s ω.1, ω.2)) ν n := by
  set A := Ico (t+s*a) (t+s*b)
  have hA : MeasurableSet A := measurableSet_Ico
  have hz : Measurable fun ω : Batch × Batch => (zoom t s ω.1, ω.2) :=
    ((zoom_meas t s).comp measurable_fst).prodMk measurable_snd
  have hm := (measurable_mix hA (Ico (0:ℝ) 1)).comp hz
  have h1 : SameOn A ν ν := fun _ _ _ => rfl
  have h2 := h1.couple hA n
  refine ⟨hm, fun E hE => ?_⟩
  rw [← h2.2 E hE]
  have e1 : MeasurableSet ((fun ω : Batch × Batch => mix A (zoom t s ω.1, ω.2)) ⁻¹' E) := hm hE
  have e2 : MeasurableSet (mix A ⁻¹' E) := h2.1 hE
  rw [Measure.prod_apply_symm e1, Measure.prod_apply_symm e2]
  refine lintegral_congr fun v => ?_
  have h3 : MeasurableSet[countField A] ((fun w => mix A (w, v)) ⁻¹' E) :=
    measurable_mix_left hA _ v hE
  have h4 := h.law (n := n) (Φ := fun w => w ∈ (fun w => mix A (w, v)) ⁻¹' E)
    ((@measurable_mem _ _ (countField A)).mpr h3)
  have h5 := congrArg (fun m => m {True}) h4
  have h6 : Measurable fun w => w ∈ (fun w => mix A (w, v)) ⁻¹' E :=
    (measurable_mem.mpr (countField_le _ _ h3))
  rw [Measure.map_apply (h6.comp (zoom_meas t s)) (measurableSet_singleton _),
    Measure.map_apply h6 (measurableSet_singleton _)] at h5
  convert h5 using 2 <;> · ext w; simp

/-- A cut depends only on the data in its range. -/
theorem localCut_same {w w' : Batch} {lo' hi' p q τ : ℝ} (h : LocalCut g n w' lo hi p q τ)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi)
    (hw : ∀ S, MeasurableSet S → S ⊆ Ico lo' hi' → countIn S w' = countIn S w) :
    LocalCut g n w lo' hi' p q τ :=
  ⟨h.1, fun a b ha hap hqb hb σ P hP => h.2 a b (h1.trans ha) hap hqb (hb.trans h2) σ P
    (hP.same fun S hS hs => hw S hS (hs.trans (Ico_subset_Ico ha hb)))⟩

/-- **Cuts are likely.** -/
theorem cuts_likely (hf : Density f) (hw : IsWindow f lo hi) (hp : lo ≤ p₀) (hpq : p₀ < q₀)
    (hq : q₀ ≤ hi) (hD : Icc lo hi ⊆ D) :
    LWHP f fun _ X => ∃ τ, Cuts f D X lo hi p₀ q₀ τ := by
  have := hf.prob
  obtain ⟨g, t, s, hg, hgp, e0, e1, hsc, hmv⟩ := exists_unit hf hw
  have hk := hgp.kinked
  have hd := hk.h1
  have := hd.prob
  have hs := hsc.pos
  obtain ⟨κ, Λ, hκ, hΛ, hK⟩ := hk.exists_at
  obtain ⟨S, -, hS⟩ := hk.lip
  obtain ⟨l, r, Λ', hB⟩ := exists_bounds hg hk.pos ⟨S, hS⟩
  have hr : 0 < r := hB.lo_pos.trans_le ((hB.low 0 (by simp)).trans (hB.high 0 (by simp)))
  obtain ⟨b, C, c, hb, hC, hc, hrow⟩ := Rigid.exists_row (S := Λ') hB.lo_pos hr hκ hΛ
  obtain ⟨A, hA, htr⟩ := Rigid.outer_transfer (law f)
  have hm {x y : ℝ} (h : x ≤ y) : t + s * x ≤ t + s * y := by gcongr
  have hL : 0 < s * (q₀ - p₀) := mul_pos hs (sub_pos.2 hpq)
  set ρ := √(s * (q₀ - p₀)) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 hL
  obtain ⟨φ, ⟨C', c', hc', hφ⟩, hφ'⟩ := Rigid.small_sqrt (A * C) (mul_pos hc hρ0)
  have hT := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (b / (s * (q₀ - p₀)))
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C' * Real.exp (-(c' * (n : ℝ) ^ (1/6 : ℝ)))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => c' * (n : ℝ) ^ (1/6 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/6)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hc'
    have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C')
    rw [mul_zero] at h2
    simpa using ENNReal.tendsto_ofReal h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ =>
    bot_le) ?_
  filter_upwards [hrow, hφ', hT, eventually_gt_atTop 0] with n hrow h1 h2 hn
  simp only [Function.comp] at h2
  rw [div_le_iff₀ hL] at h2
  have e : t + s * q₀ - (t + s * p₀) = s * (q₀ - p₀) := by ring
  have h3 := hrow g univ hB hg hd (hK _) _ _ (moved_couple hmv n) (t + s * p₀) (t + s * q₀)
    (e0 ▸ hm hp) ((hm hq).trans (by rw [e1]; norm_num)) (subset_univ _) (by rwa [e])
  rw [e] at h3
  -- the bad event for the sample
  set F : Set Batch := {w | ¬ ∃ τ, LocalCut g n (zoom t s w) (t + s * lo) (t + s * hi)
    (t + s * p₀) (t + s * q₀) τ} with hF
  have h4 : (poissonSample (law f) n).real F = ((poissonSample (law f) n).prod
      (poissonSample (densLaw g) n)).real (Prod.fst ⁻¹' F) := by
    simp only [Measure.real]
    rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]
  have h5 : (poissonSample (law f) n).real F ≤
      C * Real.exp (-(c * √((n : ℝ) ^ (1/3 : ℝ) * (s * (q₀ - p₀))))) := by
    rw [h4]
    refine le_trans (measureReal_mono fun ω hω => ?_) h3
    rintro ⟨τ, hτ⟩
    refine hω ⟨τ, localCut_same hτ e0.ge (by rw [e1]; norm_num) fun S _ hS => ?_⟩
    rw [countIn_mix, inter_eq_left.mpr hS,
      disjoint_iff_inter_eq_empty.mp (disjoint_compl_right_iff_subset.mpr hS)]
    simp [countIn]
  have h6 : (iidLaw (law f) n).real (draw n ⁻¹' F) ≤
      C' * Real.exp (-(c' * (n : ℝ) ^ (1/6 : ℝ))) := by
    refine (htr n hn F).trans (le_trans ?_ (hφ n))
    refine le_trans ?_ h1
    have e3 : √((n : ℝ) ^ (1/3 : ℝ) * (s * (q₀ - p₀))) = ρ * (n : ℝ) ^ (1/6 : ℝ) := by
      have : (n : ℝ) ^ (1/6 : ℝ) = √((n : ℝ) ^ (1/3 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul n.cast_nonneg]; norm_num
      rw [this, hρ, Real.sqrt_mul (by positivity), mul_comm]
    rw [e3, ← mul_assoc] at h5
    calc _ ≤ A * √n * (C * Real.exp (-(c * ρ * (n : ℝ) ^ (1/6 : ℝ)))) := by gcongr
      _ = _ := by ring
  have h7 : iidLaw (law f) n (draw n ⁻¹' F) ≤
      ENNReal.ofReal (C' * Real.exp (-(c' * (n : ℝ) ^ (1/6 : ℝ)))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (iidLaw (law f) n) (draw n ⁻¹' F))]
    exact ENNReal.ofReal_le_ofReal h6
  refine le_trans (measure_mono_ae ?_) h7
  filter_upwards [ae_injective f n] with X hX hbad
  rintro ⟨τ, hτ⟩
  refine hbad ⟨(τ - t) / s, cuts_of_local hsc hg hX hD ?_⟩
  have : t + s * ((τ - t) / s) = τ := by field_simp; ring
  rw [this]; exact hτ

end TameBins.Gap
