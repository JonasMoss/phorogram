module

public import RegularSecond.Noise.Bridge

/-! # The Gaussian version of the counts, for any law on ℝ and any finite set of cut points

The atoms are the sets of points with the same cut points to their right. No order of the cut points
is needed. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula

variable (ν : Measure ℝ) (P : Finset ℝ)

/-- The cut points to the right of x. -/
def atom (x : ℝ) : Finset P := Finset.univ.filter fun s => x ≤ s

/-- The mass of an atom. -/
def aw (k : Finset P) : ℝ := ν.real (atom P ⁻¹' {k})

/-- The distribution function. -/
def cd (s : ℝ) : ℝ := ν.real (Iic s)

theorem measurableSet_atom (k : Finset P) : MeasurableSet (atom P ⁻¹' {k}) := by
  have : atom P ⁻¹' {k} = ⋂ s : P, {x : ℝ | x ≤ s ↔ s ∈ k} := by
    ext x; simp [atom, Finset.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun s => ?_
  by_cases h : s ∈ k
  · simp only [h, iff_true]; exact measurableSet_Iic
  · simp only [h, iff_false, not_le]; exact measurableSet_Ioi

theorem aw_nonneg (k : Finset P) : 0 ≤ aw ν P k := measureReal_nonneg

variable [IsProbabilityMeasure ν]

/-- Sums over atoms are measures of unions of atoms. -/
theorem atom_sum (T : Finset P → Prop) [DecidablePred T] {S : Set ℝ} (hS : ∀ x, x ∈ S ↔ T (atom P x)) :
    ∑ k, aw ν P k * (if T k then 1 else 0) = ν.real S := by
  have e : S = ⋃ k ∈ Finset.univ.filter T, atom P ⁻¹' {k} := by
    ext x; simp [hS]
  rw [e, measureReal_biUnion_finset (fun i _ j _ hij => ?_) fun k _ => measurableSet_atom P k]
  · simp only [mul_ite, mul_one, mul_zero, Finset.sum_filter, aw]
  · refine Set.disjoint_left.mpr fun x h1 h2 => hij ?_
    rw [← mem_singleton_iff.mp h1, ← mem_singleton_iff.mp h2]

theorem aw_sum : ∑ k, aw ν P k = 1 := by
  have := atom_sum ν P (fun _ => True) (S := univ) (by simp)
  simpa using this

theorem mem_atom {x : ℝ} {s : P} : s ∈ atom P x ↔ x ≤ s := by simp [atom]

theorem cd_sum (s : P) : ∑ k, aw ν P k * (if s ∈ k then 1 else 0) = cd ν s :=
  atom_sum ν P (fun k => s ∈ k) fun x => by rw [mem_atom]; rfl

theorem cd_mono {s t : ℝ} (h : s ≤ t) : cd ν s ≤ cd ν t := measureReal_mono (Iic_subset_Iic.mpr h)

theorem cd_mem (s : ℝ) : cd ν s ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

/-- The Gaussian version of the centred number of observations up to s. -/
def gcd' (n : ℕ) (w : Finset P → ℝ) (s : P) : ℝ :=
  ∑ k, (√n * √(aw ν P k) * ((if s ∈ k then 1 else 0) - cd ν s)) * w k

theorem gcd_cov (n : ℕ) (s t : P) :
    ∑ k, (√n * √(aw ν P k) * ((if s ∈ k then 1 else 0) - cd ν s)) *
      (√n * √(aw ν P k) * ((if t ∈ k then 1 else 0) - cd ν t)) =
    n * (min (cd ν s) (cd ν t) - cd ν s * cd ν t) := by
  have hn : √(n:ℝ) * √n = n := mul_self_sqrt n.cast_nonneg
  have e : ∀ k : Finset P, (√n * √(aw ν P k) * ((if s ∈ k then 1 else 0) - cd ν s)) *
      (√n * √(aw ν P k) * ((if t ∈ k then 1 else 0) - cd ν t)) =
      n * (aw ν P k * (if s ∈ k ∧ t ∈ k then 1 else 0) - cd ν s * (aw ν P k * (if t ∈ k then 1 else 0)) -
        cd ν t * (aw ν P k * (if s ∈ k then 1 else 0)) + cd ν s * cd ν t * aw ν P k) := by
    intro k
    have h2 : √(aw ν P k) * √(aw ν P k) = aw ν P k := mul_self_sqrt (aw_nonneg ν P k)
    have h3 : (if s ∈ k ∧ t ∈ k then (1:ℝ) else 0) =
        (if s ∈ k then 1 else 0) * (if t ∈ k then 1 else 0) := by
      by_cases h4 : s ∈ k <;> by_cases h5 : t ∈ k <;> simp [h4, h5]
    rw [h3]
    linear_combination (((if s ∈ k then (1:ℝ) else 0) - cd ν s) *
      ((if t ∈ k then 1 else 0) - cd ν t)) * (√(aw ν P k) * √(aw ν P k) * hn + n * h2)
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, cd_sum, cd_sum, aw_sum,
    atom_sum ν P (fun k => s ∈ k ∧ t ∈ k) (S := Iic (min (s:ℝ) t)) fun x => by
      rw [mem_atom, mem_atom, mem_Iic, le_min_iff]]
  have h6 : ν.real (Iic (min (s:ℝ) t)) = min (cd ν s) (cd ν t) := by
    rcases le_total (s:ℝ) t with h | h
    · rw [min_eq_left h, min_eq_left (cd_mono ν h)]; rfl
    · rw [min_eq_right h, min_eq_right (cd_mono ν h)]; rfl
  rw [h6]; ring

theorem gcd_law (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ → Ω → ℝ}
    (hB : HaarRisk.StandardBridge μ B) :
    μ.map (fun ω (s : P) => √n * B (cd ν s) ω) = (normalLaw (Finset P)).map (gcd' ν P n) := by
  obtain ⟨g1, g2, g3, g4⟩ := Noise.linear_process (κ := Finset P) fun (s : P) (k : Finset P) =>
    √n * √(aw ν P k) * ((if s ∈ k then 1 else 0) - cd ν s)
  let k : P → P → ℝ := fun s t => n * (min (cd ν s) (cd ν t) - cd ν s * cd ν t)
  have hk (J : Finset P) : (Matrix.of fun s t : J => k s.val t.val).PosSemidef := by
    have he : (Matrix.of fun s t : J => k s.val t.val) = Matrix.gram ℝ fun s : J =>
        WithLp.toLp 2 fun i : Finset P => √n * √(aw ν P i) *
          ((if s.val ∈ i then 1 else 0) - cd ν s.val) := by
      ext s t
      rw [Matrix.gram_apply, PiLp.inner_apply]
      simp only [Matrix.of_apply, k]
      rw [← gcd_cov]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    rw [he]; exact Matrix.posSemidef_gram ℝ _
  have hB1 : IsGaussianProcess (fun (s : P) ω => √n * B (cd ν s) ω) μ :=
    (hB.gaussian.comp_right fun s : P => cd ν s).smul fun _ => √n
  refine (HaarRisk.gaussianLaw_unique (k := k) hk hB1 (fun s => (hB.measurable _).const_mul _)
    (fun s => ?_) fun s t => ?_).trans
    (HaarRisk.gaussianLaw_unique hk g1 g2 g3 fun s t => ?_).symm
  · rw [integral_const_mul, hB.centered _ (cd_mem ν s), mul_zero]
  · rw [covariance_const_mul_left, covariance_const_mul_right, hB.cov _ (cd_mem ν s) _ (cd_mem ν t),
      ← mul_assoc, mul_self_sqrt n.cast_nonneg]
  · rw [g4, gcd_cov]

/-! ## The probability integral transform -/

variable [NullSingletonClass ν]

omit [NullSingletonClass ν] in
theorem cd_eq : cd ν = fun x => ProbabilityTheory.cdf ν x := by
  ext x; rw [ProbabilityTheory.cdf_eq_real]; rfl

theorem cd_continuous : Continuous (cd ν) := by
  rw [cd_eq, continuous_iff_continuousAt]
  intro x
  have h1 := (ProbabilityTheory.cdf ν).measure_singleton x
  rw [ProbabilityTheory.measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at h1
  have hm := (ProbabilityTheory.cdf ν).mono
  have h2 : Function.leftLim (ProbabilityTheory.cdf ν) x = ProbabilityTheory.cdf ν x :=
    le_antisymm (hm.leftLim_le le_rfl) (by linarith)
  refine continuousAt_iff_continuous_left'_right'.mpr
    ⟨hm.continuousWithinAt_Iio_iff_leftLim_eq.mpr h2,
      ((ProbabilityTheory.cdf ν).right_continuous x).mono Ioi_subset_Ici_self⟩

theorem cd_level {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ν {x | cd ν x ≤ t} = ENNReal.ofReal t := by
  have hc := cd_continuous ν
  have hbot : Tendsto (cd ν) atBot (𝓝 0) := by
    rw [cd_eq]; exact ProbabilityTheory.tendsto_cdf_atBot ν
  have htop : Tendsto (cd ν) atTop (𝓝 1) := by
    rw [cd_eq]; exact ProbabilityTheory.tendsto_cdf_atTop ν
  obtain ⟨p, hp⟩ := (hbot.eventually (gt_mem_nhds h0)).exists
  obtain ⟨q, hq⟩ := (htop.eventually (lt_mem_nhds h1)).exists
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨p, hp.le⟩ ⟨q, hq.le⟩
  set S := {x | cd ν x ≤ t}
  have hb : BddAbove S := ⟨q, fun x hx => by
    by_contra h
    have := cd_mono ν (not_le.mp h).le
    have : cd ν x ≤ t := hx
    linarith⟩
  have hcl : IsClosed S := isClosed_le hc continuous_const
  have hm : sSup S ∈ S := hcl.csSup_mem ⟨s, hs.le⟩ hb
  have e : S = Iic (sSup S) := by
    ext x
    exact ⟨fun hx => le_csSup hb hx, fun hx => (cd_mono ν hx).trans hm⟩
  have h2 : cd ν (sSup S) = t := by
    refine le_antisymm hm ?_
    rw [← hs]
    exact cd_mono ν (le_csSup hb hs.le)
  rw [e, ← h2, cd, ofReal_measureReal]

theorem cd_law : MeasurePreserving (cd ν) ν uniformTime := by
  have hc := (cd_continuous ν).measurable
  refine ⟨hc, ?_⟩
  have : IsProbabilityMeasure (ν.map (cd ν)) := 
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hc measurableSet_Iic, uniformTime, Measure.restrict_apply measurableSet_Iic]
  have key (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
      ν (cd ν ⁻¹' Iic t) = volume (Iic t ∩ Ioc 0 1) := by
    have : Iic t ∩ Ioc (0:ℝ) 1 = Ioc 0 t := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, b.trans h1.le⟩
    rw [this, Real.volume_Ioc, sub_zero]
    exact cd_level ν h0 h1
  rcases le_or_gt t 0 with h0 | h0
  · have h2 : Iic t ∩ Ioc (0:ℝ) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨a, b, _⟩; linarith
    rw [h2, measure_empty]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have hε' : (0:ℝ) < min ε (1 / 2) := by positivity
    calc ν (cd ν ⁻¹' Iic t) ≤ ν {x | cd ν x ≤ min ε (1 / 2)} :=
          measure_mono fun x hx => le_trans hx (h0.trans hε'.le)
      _ = ENNReal.ofReal (min ε (1 / 2)) :=
          cd_level ν hε' ((min_le_right _ _).trans_lt (by norm_num))
      _ ≤ 0 + ε := by
          rw [zero_add]
          exact ENNReal.ofReal_le_of_le_toReal (by simp)
  rcases lt_or_ge t 1 with h1 | h1
  · exact key t h0 h1
  · have h2 : cd ν ⁻¹' Iic t = univ := eq_univ_of_forall fun x => (cd_mem ν x).2.trans h1
    have h3 : Iic t ∩ Ioc (0:ℝ) 1 = Ioc 0 1 :=
      inter_eq_self_of_subset_right fun x hx => hx.2.trans h1
    rw [h2, h3, measure_univ, Real.volume_Ioc]; simp

end OracleCount.RegularSecond.LineFormula
