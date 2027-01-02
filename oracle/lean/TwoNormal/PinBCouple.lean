module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Convergence in law as convergence almost everywhere

`quant_law`, `quant_tendsto`: if the distribution functions of `ν' i` converge to that of `ν`, which
is continuous and strictly increasing, there are maps that send `ν` to `ν' i` and converge to the
identity everywhere. So the limit of a mean is a matter of limits of values. `mean_limit`: means
converge if the functions do so almost everywhere and the second moments are bounded.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TwoNormal

/-- The quantile of `ν'` at the level of `x` for `ν`. -/
def quant (ν ν' : Measure ℝ) (x : ℝ) : ℝ := sInf {y | cdf ν x ≤ cdf ν' y}

variable {ν ν' : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

omit [IsProbabilityMeasure ν] in
theorem cdf_inside (hs : StrictMono (cdf ν)) (x : ℝ) : 0 < cdf ν x ∧ cdf ν x < 1 :=
  ⟨(cdf_nonneg ν (x - 1)).trans_lt (hs (by linarith)),
    (hs (by linarith : x < x + 1)).trans_le (cdf_le_one ν _)⟩

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] in
theorem quant_le (hs : StrictMono (cdf ν)) (x y : ℝ) :
    quant ν ν' x ≤ y ↔ cdf ν x ≤ cdf ν' y := by
  obtain ⟨h0, h1⟩ := cdf_inside hs x
  set S := {y | cdf ν x ≤ cdf ν' y}
  have hne : S.Nonempty :=
    ((tendsto_cdf_atTop ν').eventually (lt_mem_nhds h1)).exists.imp fun _ h => h.le
  have hb : BddBelow S := by
    obtain ⟨z, hz⟩ := ((tendsto_cdf_atBot ν').eventually (gt_mem_nhds h0)).exists
    exact ⟨z, fun y hy => le_of_lt <| lt_of_not_ge fun h =>
      (hz.trans_le (hy.trans (monotone_cdf ν' h))).false⟩
  refine ⟨fun h => ?_, fun h => csInf_le hb h⟩
  have hr : Tendsto (cdf ν') (𝓝[>] (sInf S)) (𝓝 (cdf ν' (sInf S))) :=
    ((cdf ν').right_continuous (sInf S)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h2 : cdf ν x ≤ cdf ν' (sInf S) := by
    refine ge_of_tendsto hr (eventually_mem_nhdsWithin.mono fun z hz => ?_)
    obtain ⟨w, hw, hwz⟩ := exists_lt_of_csInf_lt hne hz
    exact hw.trans (monotone_cdf ν' hwz.le)
  exact h2.trans (monotone_cdf ν' h)

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] in
theorem quant_meas (hs : StrictMono (cdf ν)) : Measurable (quant ν ν') := by
  refine measurable_of_Iic fun y => ?_
  have e : quant ν ν' ⁻¹' Iic y = {x | cdf ν x ≤ cdf ν' y} := by ext x; exact quant_le hs x y
  rw [e]
  exact measurableSet_le (monotone_cdf ν).measurable measurable_const

/-- **The quantile map has the law `ν'`.** -/
theorem quant_law (hs : StrictMono (cdf ν)) (hc : Continuous (cdf ν)) :
    ν.map (quant ν ν') = ν' := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν)
    (quant_meas (ν' := ν') hs).aemeasurable).2 inferInstance
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun y => ?_)
  rw [cdf_eq_real, map_measureReal_apply (quant_meas hs) measurableSet_Iic]
  have e : quant ν ν' ⁻¹' Iic y = {x | cdf ν x ≤ cdf ν' y} := by ext x; exact quant_le hs x y
  rw [e]
  rcases (cdf_nonneg ν' y).eq_or_lt with h0 | h0
  · rw [← h0]
    have : {x | cdf ν x ≤ 0} = ∅ := by
      ext x; simpa using (cdf_inside hs x).1
    rw [this, measureReal_empty]
  rcases (cdf_le_one ν' y).eq_or_lt with h1 | h1
  · rw [h1]
    have : {x | cdf ν x ≤ 1} = univ := by ext x; simpa using cdf_le_one ν x
    rw [this, probReal_univ]
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds h1)).exists
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨a, ha.le⟩ ⟨b, hb.le⟩
  have : {x | cdf ν x ≤ cdf ν' y} = Iic z := by
    ext x; rw [mem_ofPred_eq, ← hz, hs.le_iff_le]; rfl
  rw [this, ← cdf_eq_real, hz]

omit [IsProbabilityMeasure ν] in
/-- **The coupling.** -/
theorem quant_tendsto {ν' : ℕ → Measure ℝ}
    (hs : StrictMono (cdf ν)) (h : ∀ x, Tendsto (fun i => cdf (ν' i) x) atTop (𝓝 (cdf ν x)))
    (x : ℝ) : Tendsto (fun i => quant ν (ν' i) x) atTop (𝓝 x) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [(h a).eventually (gt_mem_nhds (hs ha))] with i hi
    exact lt_of_not_ge fun h2 => ((quant_le hs x a).1 h2).not_gt hi
  · obtain ⟨b, hb, hba⟩ := exists_between ha
    filter_upwards [(h b).eventually (lt_mem_nhds (hs hb))] with i hi
    exact ((quant_le hs x b).2 hi.le).trans_lt hba

/-- **Limits of means** if the second moments are bounded. -/
theorem mean_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℝ} {ψ : Ω → ℝ} {K : ℝ} (hf : ∀ i, MemLp (f i) 2 P)
    (hK : ∀ i, ∫ x, f i x ^ 2 ∂P ≤ K) (h : ∀ᵐ x ∂P, Tendsto (fun i => f i x) atTop (𝓝 (ψ x))) :
    MemLp ψ 2 P ∧ Tendsto (fun i => ∫ x, f i x ∂P) atTop (𝓝 (∫ x, ψ x ∂P)) := by
  have mψ : AEStronglyMeasurable ψ P := 
    aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hf i).aestronglyMeasurable) h
  have hψ : MemLp ψ 2 P := by
    rw [MemLp, inhmgELpNorm_eq_eLpNorm (by norm_num)]
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (fun i => (hf i).aestronglyMeasurable) ψ mψ
      h).trans_lt ?_
    refine lt_of_le_of_lt (b := ENNReal.ofReal √K) ?_ ENNReal.ofReal_lt_top
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨i, hi⟩ := hb.exists
    refine hi.trans ?_
    rw [(hf i).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∫ x, ‖f i x‖ ^ (2 : ℝ≥0∞).toReal ∂P = ∫ x, f i x ^ 2 ∂P := by simp
    rw [e, Real.sqrt_eq_rpow]
    simpa using Real.rpow_le_rpow (integral_nonneg fun x => sq_nonneg _) (hK i)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine ⟨hψ, ?_⟩
  have i1 (i : ℕ) : Integrable (f i) P := (hf i).integrable (by norm_num)
  have i2 : Integrable ψ P := hψ.integrable (by norm_num)
  have hg (i : ℕ) : MemLp (fun x => f i x - ψ x) 2 P := (hf i).sub hψ
  set K' := 2 * K + 2 * ∫ x, ψ x ^ 2 ∂P
  have hK' (i : ℕ) : ∫ x, (f i x - ψ x) ^ 2 ∂P ≤ K' := by
    calc _ ≤ ∫ x, (2 * f i x ^ 2 + 2 * ψ x ^ 2) ∂P :=
          integral_mono (hg i).integrable_sq
            (((hf i).integrable_sq.const_mul 2).add (hψ.integrable_sq.const_mul 2)) fun x => by
              nlinarith [sq_nonneg (f i x + ψ x)]
      _ = 2 * ∫ x, f i x ^ 2 ∂P + 2 * ∫ x, ψ x ^ 2 ∂P := by
          rw [integral_add ((hf i).integrable_sq.const_mul 2) (hψ.integrable_sq.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ K' := by linarith [hK i]
  have h0 : 0 ≤ K' := (integral_nonneg fun x => sq_nonneg _).trans (hK' 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (norm_nonneg _),
    fun ε hε => ?_⟩
  set M := 2 * (K' + 1) / ε
  have hM : 0 < M := by positivity
  have hm (i : ℕ) : AEStronglyMeasurable (fun x => min |f i x - ψ x| M) P :=
    ((hg i).aestronglyMeasurable.norm.aemeasurable.min aemeasurable_const).aestronglyMeasurable
  have hb (i : ℕ) (x : Ω) : ‖min |f i x - ψ x| M‖ ≤ M := by
    rw [Real.norm_of_nonneg (le_min (abs_nonneg _) hM.le)]; exact min_le_right _ _
  have h1 : Tendsto (fun i => ∫ x, min |f i x - ψ x| M ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (F := fun i x => min |f i x - ψ x| M)
      (f := fun _ => (0 : ℝ)) (fun _ => M) hm (integrable_const _) (fun i => .of_forall (hb i))
      (h.mono fun x hx => by
        have := ((hx.sub_const (ψ x)).abs).min (tendsto_const_nhds (x := M))
        simpa [hM.le] using this)
    simpa using this
  filter_upwards [h1.eventually (gt_mem_nhds (half_pos hε))] with i hi
  rw [← integral_sub (i1 i) i2]
  have j1 : Integrable (fun x => min |f i x - ψ x| M) P :=
    Integrable.of_bound (hm i) M (.of_forall (hb i))
  have j2 := (hg i).integrable_sq.div_const M
  calc _ ≤ ∫ x, ‖f i x - ψ x‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (min |f i x - ψ x| M + (f i x - ψ x) ^ 2 / M) ∂P := by
        refine integral_mono ((i1 i).sub i2).norm (j1.add j2) fun x => ?_
        simp only [Real.norm_eq_abs]
        rcases le_total |f i x - ψ x| M with h2 | h2
        · rw [min_eq_left h2]; exact le_add_of_nonneg_right (by positivity)
        · refine le_add_of_nonneg_of_le (le_min (abs_nonneg _) hM.le) ?_
          rw [le_div_iff₀ hM, ← sq_abs, sq]
          exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = ∫ x, min |f i x - ψ x| M ∂P + (∫ x, (f i x - ψ x) ^ 2 ∂P) / M := by
        rw [integral_add j1 j2, integral_div]
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add hi ?_
        rw [div_lt_iff₀ hM]
        have : ε / 2 * M = K' + 1 := by simp only [M]; field_simp
        rw [this]; linarith [hK' i]
    _ = ε := add_halves ε

end TwoNormal
