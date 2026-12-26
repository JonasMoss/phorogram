module

public import RegularSecond.Select.Interface

/-! # Shifts of the slope

All that (S) is used for: with $v=f'$, the integral of $(v(x+s)-v(x))^2$ over pairs (x, s) with
$0\le s\le T$ inside [0,1] is at most $CT^2$, and $\int_Iv^2\le C\sqrt{|I|}$ for every bin I. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- A measurable slope with energy A. -/
structure SlopeL2 (v : ℝ → ℝ) (A : ℝ) : Prop where
  meas : Measurable v
  sq : MemLp v 2 volume
  energy : ∫ x in Ioc (0:ℝ) 1, v x ^ 2 = A

/-- A measurable slope with energy A whose modulus is at most $(Ct)^{1/2}$. -/
structure Slope (v : ℝ → ℝ) (A C : ℝ) : Prop extends SlopeL2 v A where
  pos : 0 ≤ C
  shift : ∀ t ∈ Ioc (0:ℝ) 1, ∫ x in Ioc 0 (1 - t), (v (x + t) - v x) ^ 2 ≤ C * t

/-- The slope has a measurable version on [0,1], with the same integrals. -/
theorem UnitH1.version {f f' : ℝ → ℝ} (hf : UnitH1 f f') : ∃ v : ℝ → ℝ,
    SlopeL2 v (slopeEnergy f') ∧ ∀ᵐ x, x ∈ Icc (0:ℝ) 1 → v x = f' x := by
  have hm := hf.slope.aestronglyMeasurable
  have h0 : ∀ᵐ x, x ∈ Icc (0:ℝ) 1 → (Icc (0:ℝ) 1).indicator (hm.mk f') x = f' x := by
    have := (ae_restrict_iff' measurableSet_Icc).mp hm.ae_eq_mk
    filter_upwards [this] with x hx h1
    rw [indicator_of_mem h1, hx h1]
  refine ⟨(Icc (0:ℝ) 1).indicator (hm.mk f'), ⟨?_, ?_, ?_⟩, h0⟩
  · exact hm.stronglyMeasurable_mk.measurable.indicator measurableSet_Icc
  · rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    exact (memLp_congr_ae hm.ae_eq_mk).mp hf.slope
  · rw [slopeEnergy, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [h0] with x a1 hx
    rw [a1 (Ioc_subset_Icc_self hx)]

/-- Under (S) the measurable version has the same modulus. -/
theorem UnitDensity.version {f f' : ℝ → ℝ} (hf : UnitDensity f f') : ∃ (v : ℝ → ℝ) (C : ℝ),
    Slope v (slopeEnergy f') C ∧ ∀ᵐ x, x ∈ Icc (0:ℝ) 1 → v x = f' x := by
  obtain ⟨C, hC⟩ := hf.modulus
  obtain ⟨v, hv, h0⟩ := hf.toUnitH1.version
  refine ⟨v, max C 0, ⟨hv, le_max_right _ _, fun t ht => ?_⟩, h0⟩
  have h1 : ∀ᵐ x, x + t ∈ Icc (0:ℝ) 1 → v (x + t) = f' (x + t) :=
    (measurePreserving_add_right volume t).quasiMeasurePreserving.ae h0
  calc _ = ∫ x in Ioc 0 (1 - t), (f' (x + t) - f' x) ^ 2 := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [h0, h1] with x a1 a2 hx
        rw [a1 ⟨hx.1.le, by linarith [hx.2, ht.1]⟩, a2 ⟨by linarith [hx.1, ht.1],
          by linarith [hx.2]⟩]
    _ = ∫ x in (0:ℝ)..(1 - t), (f' (x + t) - f' x) ^ 2 :=
        (intervalIntegral.integral_of_le (by linarith [ht.2])).symm
    _ ≤ C * t := hC t ht
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1.le

variable {v : ℝ → ℝ} {A C : ℝ}

/-- The square of a shift difference at the pair (x, s). -/
def pairSq (v : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (v (p.1 + p.2) - v p.1) ^ 2

/-- Pairs with shift at most T inside [0,1]. -/
def pairs (T : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ T ∧ 0 < p.1 ∧ p.1 + p.2 ≤ 1}

theorem measurableSet_pairs (T : ℝ) : MeasurableSet (pairs T) := by
  unfold pairs
  exact (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_le measurable_snd measurable_const).inter
    ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)))

theorem Slope.memLp_pair (h : Slope v A C) (T : ℝ) :
    MemLp (fun p : ℝ × ℝ => v (p.1 + p.2) - v p.1) 2
      ((volume : Measure ℝ).prod (volume.restrict (Icc 0 T))) := by
  have h1 : MemLp (fun p : ℝ × ℝ => v p.1) 2 (volume.prod (volume.restrict (Icc 0 T))) :=
    h.sq.comp_fst _
  have h2 : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + p.2, p.2))
      ((volume : Measure ℝ).prod (volume.restrict (Icc 0 T)))
      ((volume : Measure ℝ).prod (volume.restrict (Icc 0 T))) := by
    have := (Measure.measurePreserving_swap (μ := (volume.restrict (Icc 0 T))) (ν := (volume : Measure ℝ))).comp
      ((measurePreserving_prod_add (volume.restrict (Icc 0 T)) (volume : Measure ℝ)).comp
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume.restrict (Icc 0 T))))
    convert this using 1
    ext p <;> simp [add_comm]
  exact (h1.comp_measurePreserving h2).sub h1

theorem Slope.integrable_pair (h : Slope v A C) (T : ℝ) :
    IntegrableOn (pairSq v) (univ ×ˢ Icc 0 T) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact (h.memLp_pair T).integrable_sq

theorem pairs_subset (T : ℝ) : pairs T ⊆ univ ×ˢ Icc 0 T := fun _ hp => ⟨trivial, hp.1, hp.2.1⟩

/-- **The basic estimate.** -/
theorem Slope.pairs_le (h : Slope v A C) {T : ℝ} (hT : 0 ≤ T) :
    ∫ p in pairs T, pairSq v p ≤ C * T ^ 2 := by
  have h1 : ∫ p in pairs T, pairSq v p = ∫ p, (pairs T).indicator (pairSq v) p
      ∂((volume : Measure ℝ).prod (volume.restrict (Icc 0 T))) := by
    rw [integral_indicator (measurableSet_pairs T), ← Measure.restrict_univ (μ := (volume : Measure ℝ)),
      Measure.prod_restrict, Measure.restrict_restrict (measurableSet_pairs T),
      inter_eq_left.mpr (pairs_subset T), Measure.restrict_univ, ← Measure.volume_eq_prod]
  have h2 : Integrable ((pairs T).indicator (pairSq v))
      ((volume : Measure ℝ).prod (volume.restrict (Icc 0 T))) :=
    (h.memLp_pair T).integrable_sq.indicator (measurableSet_pairs T)
  rw [h1, integral_prod_symm _ h2]
  have h3 (s : ℝ) (hs : s ∈ Icc 0 T) : ∫ x, (pairs T).indicator (pairSq v) (x, s) ≤ C * T := by
    have e : (fun x => (pairs T).indicator (pairSq v) (x, s)) =
        (Ioc 0 (1 - s)).indicator fun x => (v (x + s) - v x) ^ 2 := by
      ext x
      by_cases hx : x ∈ Ioc 0 (1 - s)
      · rw [indicator_of_mem hx, indicator_of_mem (show (x, s) ∈ pairs T from
          ⟨hs.1, hs.2, hx.1, by have := hx.2; change x + s ≤ 1; linarith⟩)]; rfl
      · rw [indicator_of_notMem hx, indicator_of_notMem]
        exact fun hp => hx ⟨hp.2.2.1, by have : x + s ≤ 1 := hp.2.2.2; linarith⟩
    rw [e, integral_indicator measurableSet_Ioc]
    rcases hs.1.eq_or_lt with rfl | h0
    · simpa using mul_nonneg h.pos hT
    rcases le_or_gt s 1 with h4 | h4
    · exact (h.shift s ⟨h0, h4⟩).trans (mul_le_mul_of_nonneg_left hs.2 h.pos)
    · rw [Ioc_eq_empty (by linarith)]; simpa using mul_nonneg h.pos hT
  calc _ ≤ ∫ _ in Icc 0 T, C * T :=
        setIntegral_mono_on h2.integral_prod_right (integrableOn_const (by simp))
          measurableSet_Icc h3
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc_of_le hT, smul_eq_mul]; ring

theorem pairSq_nonneg (v : ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ pairSq v p := sq_nonneg _

/-- The basic estimate for disjoint pieces. -/
theorem Slope.sum_pairs_le (h : Slope v A C) {T : ℝ} (hT : 0 ≤ T) {ι : Type*} (I : Finset ι)
    {S : ι → Set (ℝ × ℝ)} (hm : ∀ i ∈ I, MeasurableSet (S i)) (hs : ∀ i ∈ I, S i ⊆ pairs T)
    (hd : (I : Set ι).Pairwise (Function.onFun Disjoint S)) :
    ∑ i ∈ I, ∫ p in S i, pairSq v p ≤ C * T ^ 2 := by
  have hi := (h.integrable_pair T).mono_set (pairs_subset T)
  rw [← integral_biUnion_finset I hm hd fun i hi' => hi.mono_set (hs i hi')]
  exact (setIntegral_mono_set hi (.of_forall fun p => pairSq_nonneg v p)
    (iUnion₂_subset hs).eventuallySubset).trans (h.pairs_le hT)

/-- Cauchy-Schwarz for a set of finite measure. -/
theorem sq_setIntegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    (hS : μ S ≠ ⊤) {g : α → ℝ} (hg : MemLp g 2 (μ.restrict S)) :
    (∫ x in S, g x ∂μ) ^ 2 ≤ μ.real S * ∫ x in S, g x ^ 2 ∂μ := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hS.lt_top⟩
  have i1 := hg.integrable one_le_two
  have i2 := hg.integrable_sq
  set c := ∫ x in S, g x ∂μ
  have key (t : ℝ) : 0 ≤ (∫ x in S, g x ^ 2 ∂μ) - 2 * t * c + μ.real S * t ^ 2 := by
    calc 0 ≤ ∫ x in S, (g x - t) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      _ = ∫ x in S, (g x ^ 2 - 2 * t * g x + t ^ 2) ∂μ := by congr 1; ext; ring
      _ = _ := by
        have i3 := i2.sub (i1.const_mul (2 * t))
        simp only [Pi.sub_def] at i3
        rw [integral_add i3 (integrable_const _),
          integral_sub i2 (i1.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul]
  have h0 : 0 ≤ μ.real S := measureReal_nonneg
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1]
    have hz : c = 0 := by
      have : μ S = 0 := by
        rw [measureReal_def, eq_comm, ENNReal.toReal_eq_zero_iff] at h1
        exact h1.resolve_right hS
      simp only [c]; rw [Measure.restrict_eq_zero.mpr this, integral_zero_measure]
    rw [hz]; simp
  · have := key (c / μ.real S)
    have e : (∫ x in S, g x ^ 2 ∂μ) - 2 * (c / μ.real S) * c + μ.real S * (c / μ.real S) ^ 2 =
        (∫ x in S, g x ^ 2 ∂μ) - c ^ 2 / μ.real S := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ h1] at this
    linarith

end OracleCount.RegularSecond
