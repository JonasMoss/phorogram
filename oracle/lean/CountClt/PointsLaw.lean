module

public import CountClt.Ballot
public import CountClt.Field
public import CountClt.PoissonWindow
public import Count.Region
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Tactic

/-! # A window of a Poisson sample as a mixture of uniform points

The data of a Poisson sample in a window have the law of another Poisson sample, moved to the window
by a map φ, if the mean counts agree (`move_law`). A Poisson sample of uniform points is a mixture
of the laws `points k`. So the ballot lemmas apply in a window (`points_law`). -/

open MeasureTheory ProbabilityTheory Set Complex WithLp
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-- Two families of counts have the same law if all finite sums have the same characteristic
function. -/
theorem map_counts_eq {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : ι → Ω → ℕ}
    {Y : ι → Ω' → ℕ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (h : ∀ (s : Finset ι) (t : ↥s → ℝ),
      (∫ w, cexp (↑(∑ i : ↥s, (X i w:ℝ) * t i) * I) ∂P) =
        ∫ w, cexp (↑(∑ i : ↥s, (Y i w:ℝ) * t i) * I) ∂P') :
    P.map (fun w i => X i w) = P'.map fun w i => Y i w := by
  have mX : Measurable fun w i => X i w := Measurable.of_eval hX
  have mY : Measurable fun w i => Y i w := Measurable.of_eval hY
  refine IsProjectiveLimit.unique (P := fun s => (P.map fun w i => X i w).map s.restrict)
    (fun s => rfl) fun s => ?_
  have hr : Measurable (s.restrict (π := fun _ : ι => ℕ)) := s.measurable_restrict
  have hcast : Measurable (fun n : ℕ => (n:ℝ)) := measurable_of_countable _
  let e (v : ↥s → ℕ) : EuclideanSpace ℝ ↥s := toLp 2 fun i => (v i:ℝ)
  have he : Measurable e := (MeasurableEquiv.toLp 2 (↥s → ℝ)).measurable.comp
    (Measurable.of_eval fun i => hcast.comp (measurable_pi_apply i))
  let f (v : EuclideanSpace ℝ ↥s) : ↥s → ℕ := fun i => ⌊v i⌋₊
  have hf : Measurable f := Measurable.of_eval fun i => ((measurable_pi_apply i).comp
    (MeasurableEquiv.toLp 2 (↥s → ℝ)).symm.measurable).nat_floor
  have hfe : f ∘ e = id := by funext v i; simp [f, e]
  have key : ((P'.map fun w i => Y i w).map s.restrict).map e =
      ((P.map fun w i => X i w).map s.restrict).map e := by
    rw [Measure.map_map hr mY, Measure.map_map hr mX, Measure.map_map he (hr.comp mY),
      Measure.map_map he (hr.comp mX)]
    have : IsProbabilityMeasure (P'.map (e ∘ s.restrict ∘ fun w i => Y i w)) := inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply, charFun_apply,
      integral_map (he.comp (hr.comp mY)).aemeasurable (by fun_prop),
      integral_map (he.comp (hr.comp mX)).aemeasurable (by fun_prop)]
    simp only [PiLp.inner_apply, Real.inner_apply]
    exact (h s t.ofLp).symm
  have := congrArg (Measure.map f) key
  rwa [Measure.map_map hf he, Measure.map_map hf he, hfe, Measure.map_id, Measure.map_id] at this

/-- **The data in A** of a Poisson sample are those of another Poisson sample, moved by φ, if the
mean counts agree. -/
theorem move_law (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r q : ℝ≥0)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {A : Set ℝ} (hA : MeasurableSet A)
    (hm : ∀ S, MeasurableSet S → S ⊆ A → r * μ.real S = q * ν.real (φ ⁻¹' S))
    {E : Set Batch} (hE : MeasurableSet[countField A] E) :
    poissonSample μ r E = poissonSample ν q (mapBatch φ ⁻¹' E) := by
  classical
  let κ := {S : Set ℝ // MeasurableSet S ∧ S ⊆ A}
  have hc (S : Set ℝ) (w : Batch) : countIn S (mapBatch φ w) = countIn (φ ⁻¹' S) w := rfl
  have h1 : (poissonSample μ r).map (fun w (S : κ) => countIn S.1 w) =
      (poissonSample ν q).map fun w (S : κ) => countIn (φ ⁻¹' S.1) w := by
    refine map_counts_eq (fun S => measurable_countIn S.2.1)
      (fun S => measurable_countIn (hφ S.2.1)) fun s t => ?_
    let f := countTest (fun S : ↥s => S.1.1) t
    let g := countTest (fun S : ↥s => φ ⁻¹' S.1.1) t
    have hfg : g = f ∘ φ := rfl
    have hf : Measurable f := measurable_countTest (fun S => S.1.2.1) t
    have hg : Measurable g := hf.comp hφ
    simp_rw [countTest_sum (fun S : ↥s => S.1.1) t, countTest_sum (fun S : ↥s => φ ⁻¹' S.1.1) t]
    rw [poissonSample_char μ r hf, poissonSample_char ν q hg]
    congr 1
    -- both sides are integrals over A
    have h0 (x : ℝ) (hx : x ∉ A) : phase f x = 0 := by
      have : f x = 0 :=
        Finset.sum_eq_zero fun S _ => indicator_of_notMem (fun h => hx (S.1.2.2 h)) _
      simp [phase, this]
    have hpm : Measurable (phase f) := by unfold phase; fun_prop
    have h2 : r • μ.restrict A = q • (ν.map φ).restrict A := by
      ext S hS
      rw [smul_apply, smul_apply, Measure.restrict_apply hS,
        Measure.restrict_apply hS, Measure.map_apply hφ (hS.inter hA)]
      have h3 := hm (S ∩ A) (hS.inter hA) inter_subset_right
      change (r:ℝ≥0∞) * _ = (q:ℝ≥0∞) * _
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_mul,
        ENNReal.toReal_mul]
      exact h3
    have h4 : (r:ℂ) * ∫ x, phase f x ∂μ = ∫ x, phase f x ∂(r • μ.restrict A) := by
      rw [integral_smul_nnreal_measure, setIntegral_eq_integral_of_forall_compl_eq_zero h0]
      rfl
    have h5 : (q:ℂ) * ∫ x, phase g x ∂ν = ∫ x, phase f x ∂(q • (ν.map φ).restrict A) := by
      rw [integral_smul_nnreal_measure, setIntegral_eq_integral_of_forall_compl_eq_zero h0,
        integral_map hφ.aemeasurable hpm.aestronglyMeasurable]
      rfl
    rw [h4, h5, h2]
  obtain ⟨D, hD, rfl⟩ := hE
  have m1 : Measurable fun w (S : κ) => countIn S.1 w :=
    Measurable.of_eval fun S => measurable_countIn S.2.1
  have m2 : Measurable fun w (S : κ) => countIn (φ ⁻¹' S.1) w :=
    Measurable.of_eval fun S => measurable_countIn (hφ S.2.1)
  have h6 := congrArg (fun m => m D) h1
  rwa [Measure.map_apply m1 hD, Measure.map_apply m2 hD] at h6

instance : IsProbabilityMeasure (volume.restrict (Ico (0:ℝ) 1)) := ⟨by simp⟩

theorem countField_le_region {A : Set ℝ} (hA : MeasurableSet A) : countField A ≤ regionField A := by
  refine measurable_iff_comap_le.mp ?_
  let _ : MeasurableSpace Batch := regionField A
  exact Measurable.of_eval fun S => region_count hA S.2.1 S.2.2

/-- **The bridge to the ballot lemmas.** The sample is Poisson with mean size r on (0,1], the window
is A, and φ maps the uniform law to the uniform law on A, with q expected points. -/
theorem points_law (r q : ℝ≥0) {φ : ℝ → ℝ} (hφ : Measurable φ) {A : Set ℝ} (hA : MeasurableSet A)
    (hm : ∀ S, MeasurableSet S → S ⊆ A →
      r * uniformTime.real S = q * (volume.restrict (Ico (0:ℝ) 1)).real (φ ⁻¹' S))
    {E : Set Batch} (hE : MeasurableSet[countField A] E) :
    HasSum (fun k => (poissonMeasure q).real {k} *
        (points k).real {x | (⟨k, fun i => φ (x i)⟩ : Batch) ∈ E})
      ((poissonSample uniformTime r).real E) := by
  have hE' : MeasurableSet (mapBatch φ ⁻¹' E) := measurable_mapBatch hφ (countField_le A _ hE)
  have h : poissonSample uniformTime r E = ∑' k, poissonMeasure q {k} *
      (points k) {x | (⟨k, fun i => φ (x i)⟩ : Batch) ∈ E} := by
    rw [move_law uniformTime _ r q hφ hA hm hE, poissonSample, Measure.sum_apply _ hE']
    refine tsum_congr fun k => ?_
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_draw k) hE']
    rfl
  have h1 := ENNReal.summable_toReal (h ▸ measure_ne_top (poissonSample uniformTime r) E)
  have h2 := h1.hasSum
  rw [← ENNReal.tsum_toReal_eq fun k => by finiteness, ← h] at h2
  simp only [ENNReal.toReal_mul] at h2
  exact h2

end OracleCount.CLT
