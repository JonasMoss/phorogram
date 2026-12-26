module
public import Penalised.Short
import Mathlib.Tactic

/-! Brownian survival below zero after a short initial delay. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def below (δ : ℝ) : Set Short :=
  {b | ∀ x : Icc (0:ℝ) 1, δ ≤ (x:ℝ) → b x < 0}

theorem below_measurable (δ : ℝ) : MeasurableSet (below δ) :=
  (ContinuousMap.isOpen_setOfPred_mapsTo
    (isClosed_le (continuous_const (y := δ))
      (continuous_subtypeVal : Continuous (Subtype.val : Icc (0:ℝ) 1 → ℝ))).isCompact
    (isOpen_Iio (a := (0:ℝ)))).measurableSet

private theorem normal_lower : ∃ m : ℝ, 0 < m ∧ ∀ a b : ℝ, -2 ≤ a → a ≤ b → b ≤ 1 →
    (b - a) * m ≤ (gaussianReal 0 1).real (Ioo a b) := by
  have hc : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-2:ℝ) ≤ 1)) hc.continuousOn
  let m := gaussianPDFReal 0 1 x
  have hm : 0 < m := gaussianPDFReal_pos _ _ _ one_ne_zero
  refine ⟨m, hm, ?_⟩
  intro a b ha hab hb
  have h : (b - a) * m ≤ ∫ y in Ioo a b, gaussianPDFReal 0 1 y := by
    have he : ∫ _ in Ioo a b, m = (b - a) * m := by
      rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]
    rw [← he]
    refine setIntegral_mono_on (integrableOn_const (measure_Ioo_lt_top.ne))
      (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioo ?_
    exact fun y hy => hx ⟨ha.trans hy.1.le, hy.2.le.trans hb⟩
  rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal ((mul_nonneg (sub_nonneg.mpr hab) hm.le).trans h)]
  exact h

private def inc (d t : ℝ≥0) (W : Path) : ℝ := W (d+t : ℝ≥0) - W d

private theorem inc_cont (d : ℝ≥0) (W : Path) :
    Continuous (fun t => inc d t W) := by unfold inc; fun_prop

private theorem max_meas {m : MeasurableSpace Path} (d : ℝ≥0)
    (h : ∀ t, Measurable[m] (inc d t)) : Measurable[m] (processRunningMax (inc d) 1) := by
  let X : Path → C(ℝ≥0, ℝ) := fun W => ⟨_, inc_cont d W⟩
  have hm : Measurable[m] X := ContinuousMap.measurable_iff_eval.mpr h
  have mm : Measurable (fun b : C(ℝ≥0, ℝ) => ⨆ t : Icc (0:ℝ≥0) 1, b t) := by
    apply LowerSemicontinuous.measurable
    refine lowerSemicontinuous_ciSup ?_ fun t => (continuous_eval_const t.val).lowerSemicontinuous
    intro b
    exact (isCompact_range (b.continuous.comp continuous_subtypeVal)).bddAbove
  have e : processRunningMax (inc d) 1 =
      (fun b : C(ℝ≥0, ℝ) => ⨆ t : Icc (0:ℝ≥0) 1, b t) ∘ X := by
    funext W
    change sSup ((X W) '' Icc 0 1) = sSup (range (fun t : Icc (0:ℝ≥0) 1 => X W t))
    rw [← range_domRestrict]; rfl
  rw [e]
  exact mm.comp hm

private theorem max_law (d : ℝ≥0) (u : ℝ) (hu : 0 ≤ u) :
    wiener.real {W | processRunningMax (inc d) 1 W < u} =
      (gaussianReal 0 1).real {x | |x| < u} := by
  have mb (t) : Measurable (inc d t) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have h : IsBrownianReal (inc d) wiener := wiener_brownian.shift d
  have he : wiener.real {W | u ≤ processRunningMax (inc d) 1 W} =
      (gaussianReal 0 1).real {x | u ≤ |x|} := by
    rw [measureReal_def,
      (h.isFilteredPreBrownianReal_natural fun t => (mb t).stronglyMeasurable
        ).measure_le_processRunningMax_eq_abs (inc_cont d) (fun W => by simp [inc])
          zero_lt_one hu, ← measureReal_def]
    exact (h.hasLaw_eval 1).measureReal_eq (p := fun x => u ≤ |x|)
      (measurableSet_le measurable_const (show Measurable (fun x : ℝ => |x|) by fun_prop))
  have hc := measureReal_compl (μ := wiener) (measurableSet_le
    (measurable_const (a := u)) (max_meas d mb))
  have hc' := measureReal_compl (μ := gaussianReal 0 1) (measurableSet_le
    (measurable_const (a := u)) (show Measurable (fun x : ℝ => |x|) by fun_prop))
  rw [he] at hc
  simp [Set.compl_ofPred, Measure.real] at hc hc'
  exact hc.trans hc'.symm

private theorem start_law (d : ℝ≥0) (u : ℝ) (hu : 0 < u) (hd : u^2 = d) :
    wiener.real {W : Path | W d < -u} =
      (gaussianReal 0 1).real (Iio (-1)) := by
  have he : (gaussianReal 0 1).map (fun x => u * x) = gaussianReal 0 d := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq hd
  have hpre : (fun x => u * x) ⁻¹' Iio (-u) = Iio (-1) := by
    ext x
    simp only [mem_preimage, mem_Iio]
    simpa using (show u*x < u*(-1) ↔ x < -1 from mul_lt_mul_iff_right₀ hu)
  rw [(wiener_brownian.hasLaw_eval d).measureReal_eq (p := fun x => x < -u) measurableSet_Iio,
    ← he, Measure.real]
  change (((gaussianReal 0 1).map (fun x => u*x)) (Iio (-u))).toReal = _
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio, hpre]
  rfl

private theorem split_prob (d : ℝ≥0) (u : ℝ) :
    wiener.real ({W | processRunningMax (inc d) 1 W < u} ∩ {W : Path | W d < -u}) =
      wiener.real {W | processRunningMax (inc d) 1 W < u} *
      wiener.real {W : Path | W d < -u} := by
  let F := fun W t => inc d t W
  let G := fun W : Path => fun t : Iic d => W t.val
  have hind : IndepFun F G wiener := wiener_brownian.toIsPreBrownianReal.indepFun_shift d
  have mf : Measurable[MeasurableSpace.comap F inferInstance] F :=
    measurable_iff_comap_le.mpr le_rfl
  have mg : Measurable[MeasurableSpace.comap G inferInstance] G :=
    measurable_iff_comap_le.mpr le_rfl
  simp only [Measure.real, ← ENNReal.toReal_mul]
  congr 1
  refine (Indep_iff _ _ _).mp ((IndepFun_iff_Indep _ _ _).mp hind) _ _ ?_ ?_
  · exact measurableSet_lt (max_meas d (fun t => (measurable_pi_apply t).comp mf)) measurable_const
  · exact measurableSet_lt ((measurable_pi_apply (⟨d,le_rfl⟩ : Iic d)).comp mg) measurable_const

/-- The event that a Brownian path stays negative throughout [δ,1]
has probability at least a universal positive multiple of √δ. -/
theorem survival : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    c * δ ≤ (wiener.real (short ⁻¹' below δ))^2 := by
  obtain ⟨m, hm, hlow⟩ := normal_lower
  refine ⟨m^4, by positivity, ?_⟩
  intro δ hδ hδ'
  let d : ℝ≥0 := ⟨δ, hδ.le⟩
  let u := Real.sqrt δ
  have hu : 0 < u := Real.sqrt_pos.mpr hδ
  have hsq : u ^ 2 = δ := Real.sq_sqrt hδ.le
  have hu' : u ≤ 1 := by nlinarith
  have hsub : {W | processRunningMax (inc d) 1 W < u} ∩ {W : Path | W d < -u} ⊆
      short ⁻¹' below δ := by
    intro W hW x hx
    let t : ℝ≥0 := ⟨(x:ℝ) - δ, sub_nonneg.mpr hx⟩
    have ht : t ≤ 1 := by
      change x.val - δ ≤ ((1 : ℝ≥0):ℝ)
      rw [NNReal.coe_one]
      linarith [x.2.2]
    have hmax : inc d t W < u :=
      (le_processRunningMax_of_mem_Icc (X := inc d) (ω := W) (inc_cont d W)
        ⟨bot_le, ht⟩).trans_lt hW.1
    have e : ((d+t:ℝ≥0):ℝ) = x.val := by
      rw [NNReal.coe_add]
      change δ + (x.val - δ) = _
      ring
    unfold inc at hmax
    rw [e] at hmax
    change W x < 0
    linarith [show W d < -u from hW.2]
  have hprob := measureReal_mono (μ := wiener) hsub
  rw [split_prob, max_law d u hu.le, start_law d u hu hsq] at hprob
  have h1 : u * m ≤ (gaussianReal 0 1).real {x | |x| < u} := by
    have h := hlow 0 u (by norm_num) hu.le hu'
    rw [sub_zero] at h
    exact h.trans (measureReal_mono fun x hx => by
      change |x| < u
      rw [abs_of_pos hx.1]
      exact hx.2)
  have h2 : m ≤ (gaussianReal 0 1).real (Iio (-1)) := by
    have h := hlow (-2) (-1) le_rfl (by norm_num) (by norm_num)
    norm_num at h
    exact h.trans (measureReal_mono fun _ hx => hx.2)
  have h := (mul_le_mul h1 h2 hm.le measureReal_nonneg).trans hprob
  calc m^4 * δ = (u * m * m)^2 := by rw [← hsq]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h _

end OracleCount.Penalised.Local
