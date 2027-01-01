module

public import WeakTrend.Bridge
import Mathlib.Tactic

/-! # The joint law of the two zeros around a point -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

open Penalised.Local (Path wiener)

variable {W : Path} {s t x y : ℝ}

/-! ### Laws on quadrants -/

/-- The points to the left of s and above t. -/
def quad (s t : ℝ) : Set (ℝ × ℝ) := Iio s ×ˢ Ioi t

theorem quad_meas (s t : ℝ) : MeasurableSet (quad s t) := measurableSet_Iio.prod measurableSet_Ioi

/-- Places that increase to s and decrease to t. -/
def near (s t : ℝ) (k : ℕ) : ℝ × ℝ := (s - s/((k:ℝ)+2), t + (1-t)/((k:ℝ)+2))

theorem near_mem (hs : 0 < s) (ht : t < 1) (k : ℕ) :
    0 < (near s t k).1 ∧ (near s t k).1 < s ∧ t < (near s t k).2 ∧ (near s t k).2 < 1 := by
  have hk : (0:ℝ) < (k:ℝ)+2 := by positivity
  have a1 : s/((k:ℝ)+2) < s := div_lt_self hs (by linarith [k.cast_nonneg (α := ℝ)])
  have a2 : (1-t)/((k:ℝ)+2) < 1-t := div_lt_self (by linarith) (by linarith [k.cast_nonneg (α := ℝ)])
  have a3 : 0 < s/((k:ℝ)+2) := by positivity
  have a4 : 0 < (1-t)/((k:ℝ)+2) := div_pos (by linarith) hk
  exact ⟨by simp only [near]; linarith, by simp only [near]; linarith, by simp only [near]; linarith,
    by simp only [near]; linarith⟩

theorem near_lim (s t : ℝ) : Tendsto (fun k => (near s t k).1) atTop (𝓝 s) ∧
    Tendsto (fun k => (near s t k).2) atTop (𝓝 t) := by
  have h (c : ℝ) : Tendsto (fun k : ℕ => c/((k:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨by simpa [near] using (h s).const_sub s, by simpa [near] using (h (1-t)).const_add t⟩

theorem quad_lim (μ : Measure (ℝ × ℝ)) (hs : 0 < s) (ht : t < 1) :
    Tendsto (fun k => μ (quad (near s t k).1 (near s t k).2)) atTop (𝓝 (μ (quad s t))) := by
  have hm : Monotone fun k => quad (near s t k).1 (near s t k).2 := by
    intro j k hjk p hp
    have hj : (0:ℝ) < (j:ℝ)+2 := by positivity
    have hjk' : (j:ℝ)+2 ≤ (k:ℝ)+2 := by have : (j:ℝ) ≤ k := by exact_mod_cast hjk
                                        linarith
    have h1 : s/((k:ℝ)+2) ≤ s/((j:ℝ)+2) := div_le_div_of_nonneg_left hs.le hj hjk'
    have h2 : (1-t)/((k:ℝ)+2) ≤ (1-t)/((j:ℝ)+2) := div_le_div_of_nonneg_left (by linarith) hj hjk'
    have a1 : p.1 < s - s/((j:ℝ)+2) := hp.1
    have a2 : t + (1-t)/((j:ℝ)+2) < p.2 := hp.2
    exact ⟨show p.1 < s - s/((k:ℝ)+2) by linarith, show t + (1-t)/((k:ℝ)+2) < p.2 by linarith⟩
  have hU : ⋃ k, quad (near s t k).1 (near s t k).2 = quad s t := by
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, h1, h2⟩
      have m := near_mem hs ht k
      exact ⟨lt_trans h1 m.2.1, lt_trans m.2.2.1 h2⟩
    · rintro ⟨h1, h2⟩
      have h3 := ((near_lim s t).1.eventually_const_lt h1).and
        ((near_lim s t).2.eventually_lt_const h2)
      obtain ⟨k, h4, h5⟩ := h3.exists
      exact ⟨k, h4, h5⟩
  rw [← hU]
  exact tendsto_measure_iUnion_atTop hm

/-- The value of both laws on quadrants. -/
def boxVal (s t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (2*Real.arcsin √(s*(1-t)/(t*(1-s)))/Real.pi)

theorem quad_one {μ : Measure (ℝ × ℝ)} (hx : x ∈ Ioo (0:ℝ) 1)
    (h : ∀ s ∈ Ioo 0 x, ∀ t ∈ Ioo x 1, μ (quad s t) = boxVal s t) : μ (quad x x) = 1 := by
  refine tendsto_nhds_unique (quad_lim μ hx.1 hx.2) ?_
  have e (k : ℕ) : μ (quad (near x x k).1 (near x x k).2) = boxVal (near x x k).1 (near x x k).2 := by
    have m := near_mem hx.1 hx.2 k
    exact h _ ⟨m.1, m.2.1⟩ _ ⟨m.2.2.1, m.2.2.2⟩
  simp only [e, boxVal]
  obtain ⟨l1, l2⟩ := near_lim x x
  have hx1 : x*(1-x) ≠ 0 := (mul_pos hx.1 (by linarith [hx.2])).ne'
  have h1 := ((l1.mul (l2.const_sub 1)).div (l2.mul (l1.const_sub 1)) hx1)
  rw [div_self hx1] at h1
  have h2 := ENNReal.tendsto_ofReal ((((Real.continuous_arcsin.comp Real.continuous_sqrt).tendsto
    1).comp h1).const_mul 2 |>.div_const Real.pi)
  simp only [Function.comp, Real.sqrt_one, Real.arcsin_one] at h2
  rw [show 2*(Real.pi/2)/Real.pi = 1 by field_simp, ENNReal.ofReal_one] at h2
  exact h2

/-- Two laws with these values on quadrants agree. -/
theorem quad_ext {μ ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hx : x ∈ Ioo (0:ℝ) 1)
    (h : ∀ s ∈ Ioo 0 x, ∀ t ∈ Ioo x 1, μ (quad s t) = boxVal s t)
    (h' : ∀ s ∈ Ioo 0 x, ∀ t ∈ Ioo x 1, ν (quad s t) = boxVal s t)
    (h0 : ∀ᵐ p ∂μ, 0 ≤ p.1 ∧ p.2 ≤ 1) (h0' : ∀ᵐ p ∂ν, 0 ≤ p.1 ∧ p.2 ≤ 1) : μ = ν := by
  -- the mass of any quadrant is fixed by the hypotheses
  have key (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
      (h : ∀ s ∈ Ioo 0 x, ∀ t ∈ Ioo x 1, μ (quad s t) = boxVal s t)
      (h0 : ∀ᵐ p ∂μ, 0 ≤ p.1 ∧ p.2 ≤ 1) (s t : ℝ) :
      (s ≤ 0 ∨ 1 ≤ t → μ (quad s t) = 0) ∧ (0 < s → t < 1 →
        Tendsto (fun k => boxVal (near (min s x) (max t x) k).1 (near (min s x) (max t x) k).2) atTop
          (𝓝 (μ (quad s t)))) := by
    have h1 : ∀ᵐ p ∂μ, p ∈ quad x x := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff (quad_meas x x)).mpr (quad_one hx h)
    constructor
    · intro hst
      refine measure_mono_null (t := {p | ¬ (0 ≤ p.1 ∧ p.2 ≤ 1)}) (fun p hp => ?_) (ae_iff.mp h0)
      rintro ⟨h2, h3⟩
      have a1 : p.1 < s := hp.1
      have a2 : t < p.2 := hp.2
      rcases hst with h4 | h4 <;> linarith
    · intro hs ht
      have a1 : 0 < min s x := lt_min hs hx.1
      have a2 : max t x < 1 := max_lt ht hx.2
      have e : μ (quad s t) = μ (quad (min s x) (max t x)) := by
        refine measure_congr ?_
        filter_upwards [h1] with p hp
        have b1 : p.1 < x := hp.1
        have b2 : x < p.2 := hp.2
        have b3 : p ∈ quad s t ↔ p ∈ quad (min s x) (max t x) := by
          simp only [quad, mem_prod, mem_Iio, mem_Ioi, lt_min_iff, max_lt_iff, b1, b2, and_true]
        exact b3
      rw [e]
      refine (quad_lim μ a1 a2).congr fun k => ?_
      have m := near_mem a1 a2 k
      exact h _ ⟨m.1, m.2.1.trans_le (min_le_right _ _)⟩ _
        ⟨(le_max_right _ _).trans_lt m.2.2.1, m.2.2.2⟩
  have hC : (inferInstance : MeasurableSpace (ℝ × ℝ)) =
      MeasurableSpace.generateFrom (image2 (· ×ˢ ·) (range Iio) (range (Ioi (α := ℝ)))) := by
    refine (generateFrom_eq_prod (α := ℝ) (β := ℝ) ?_ ?_ ?_ ?_).symm
    · rw [← borel_eq_generateFrom_Iio]; exact (BorelSpace.measurable_eq (α := ℝ)).symm
    · rw [← borel_eq_generateFrom_Ioi]; exact (BorelSpace.measurable_eq (α := ℝ)).symm
    · refine ⟨fun n : ℕ => Iio (n:ℝ), fun n => ⟨_, rfl⟩, ?_⟩
      exact eq_univ_of_forall fun y => mem_iUnion.mpr (exists_nat_gt y)
    · refine ⟨fun n : ℕ => Ioi (-(n:ℝ)), fun n => ⟨_, rfl⟩, ?_⟩
      refine eq_univ_of_forall fun y => mem_iUnion.mpr ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (-y)
      exact ⟨n, by simp only [mem_Ioi]; linarith⟩
  refine ext_of_generate_finite _ hC (isPiSystem_Iio.prod isPiSystem_Ioi) ?_ (by simp)
  rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
  change μ (quad s t) = ν (quad s t)
  by_cases hst : s ≤ 0 ∨ 1 ≤ t
  · rw [(key μ h h0 s t).1 hst, (key ν h' h0' s t).1 hst]
  · push Not at hst
    exact tendsto_nhds_unique ((key μ h h0 s t).2 hst.1 hst.2) ((key ν h' h0' s t).2 hst.1 hst.2)

/-! ### Measurability in the path and the point -/

theorem lastZero_meas : Measurable fun p : Path × ℝ =>
    if p.2 ∈ Ioo (0:ℝ) 1 then lastZero p.1 p.2 else 0 := by
  have hD : MeasurableSet {p : Path × ℝ | p.2 ∈ Ioo (0:ℝ) 1} := measurable_snd measurableSet_Ioo
  refine measurable_of_Iio fun s => ?_
  rcases le_or_gt s 0 with hs | hs
  · have : (fun p : Path × ℝ => if p.2 ∈ Ioo (0:ℝ) 1 then lastZero p.1 p.2 else 0) ⁻¹' Iio s = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      simp only [mem_preimage, mem_Iio] at hp
      split_ifs at hp with h
      · linarith [(lastZero_mem (W := p.1) h.1.le).1]
      · linarith
    rw [this]; exact MeasurableSet.empty
  have e : (fun p : Path × ℝ => if p.2 ∈ Ioo (0:ℝ) 1 then lastZero p.1 p.2 else 0) ⁻¹' Iio s =
      {p | p.2 ∈ Ioo (0:ℝ) 1}ᶜ ∪ {p | p.2 < s} ∪
        ⋃ q : {q : ℚ // (q:ℝ) < 1}, {W | Free s q W} ×ˢ Icc s (q:ℝ) := by
    ext p
    simp only [mem_preimage, mem_Iio, mem_union, mem_compl_iff, mem_iUnion]
    constructor
    · intro h
      by_cases hp : p.2 ∈ Ioo (0:ℝ) 1
      · rw [ite_eq_left hp] at h
        rcases lt_or_ge p.2 s with h1 | h1
        · exact .inl (.inr h1)
        · have hf := (lastZero_lt hs h1 hp.2).mp h
          obtain ⟨ε, hε, h2⟩ := free_near hp.2 (hf p.2 ⟨h1, le_rfl⟩)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show p.2 < min 1 (p.2+ε) from
            lt_min hp.2 (by linarith))
          have hq3 := lt_min_iff.mp hq2
          refine .inr ⟨⟨q, hq3.1⟩, fun u hu => ?_, h1, hq1.le⟩
          rcases le_total u p.2 with h4 | h4
          · exact hf u ⟨hu.1, h4⟩
          · have := hu.2
            exact h2 u (abs_lt.mpr ⟨by linarith, by linarith⟩)
      · exact .inl (.inl hp)
    · intro h
      split_ifs with hp
      · rcases h with (h | h) | ⟨q, h1, h2⟩
        · exact absurd hp h
        · exact (lastZero_mem hp.1.le).2.trans_lt h
        · exact (lastZero_lt hs h2.1 hp.2).mpr fun u hu => h1 u ⟨hu.1, hu.2.trans h2.2⟩
      · exact hs
  rw [e]
  exact (hD.compl.union (measurable_snd measurableSet_Iio)).union
    (MeasurableSet.iUnion fun q => (free_meas hs.le q.2).prod measurableSet_Icc)

theorem nextZero_meas : Measurable fun p : Path × ℝ =>
    if p.2 ∈ Ioo (0:ℝ) 1 then nextZero p.1 p.2 else 1 := by
  have hD : MeasurableSet {p : Path × ℝ | p.2 ∈ Ioo (0:ℝ) 1} := measurable_snd measurableSet_Ioo
  refine measurable_of_Ioi fun t => ?_
  rcases le_or_gt 1 t with ht | ht
  · have : (fun p : Path × ℝ => if p.2 ∈ Ioo (0:ℝ) 1 then nextZero p.1 p.2 else 1) ⁻¹' Ioi t = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      simp only [mem_preimage, mem_Ioi] at hp
      split_ifs at hp with h
      · linarith [(nextZero_mem (W := p.1) h.2.le).2]
      · linarith
    rw [this]; exact MeasurableSet.empty
  have e : (fun p : Path × ℝ => if p.2 ∈ Ioo (0:ℝ) 1 then nextZero p.1 p.2 else 1) ⁻¹' Ioi t =
      {p | p.2 ∈ Ioo (0:ℝ) 1}ᶜ ∪ {p | t < p.2} ∪
        ⋃ q : {q : ℚ // 0 ≤ (q:ℝ)}, {W | Free q t W} ×ˢ Icc (q:ℝ) t := by
    ext p
    simp only [mem_preimage, mem_Ioi, mem_union, mem_compl_iff, mem_iUnion]
    constructor
    · intro h
      by_cases hp : p.2 ∈ Ioo (0:ℝ) 1
      · rw [ite_eq_left hp] at h
        rcases lt_or_ge t p.2 with h1 | h1
        · exact .inl (.inr h1)
        · have hf := (lt_nextZero h1 ht).mp h
          obtain ⟨ε, hε, h2⟩ := free_near hp.2 (hf p.2 ⟨le_rfl, h1⟩)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (p.2-ε) < p.2 from
            max_lt hp.1 (by linarith))
          have hq3 := max_lt_iff.mp hq1
          refine .inr ⟨⟨q, hq3.1.le⟩, fun u hu => ?_, hq2.le, h1⟩
          rcases le_total p.2 u with h4 | h4
          · exact hf u ⟨h4, hu.2⟩
          · have := hu.1
            exact h2 u (abs_lt.mpr ⟨by linarith, by linarith⟩)
      · exact .inl (.inl hp)
    · intro h
      split_ifs with hp
      · rcases h with (h | h) | ⟨q, h1, h2⟩
        · exact absurd hp h
        · exact h.trans_le (nextZero_mem hp.2.le).1
        · exact (lt_nextZero h2.2 ht).mpr fun u hu => h1 u ⟨h2.1.trans hu.1, hu.2⟩
      · exact ht
  rw [e]
  exact (hD.compl.union (measurable_snd measurableSet_Ioi)).union
    (MeasurableSet.iUnion fun q => (free_meas q.2 ht).prod measurableSet_Icc)

/-- The two zeros around x. -/
def zerosAt (x : ℝ) (W : Path) : ℝ × ℝ := (lastZero W x, nextZero W x)

theorem zerosAt_meas (hx : x ∈ Ioo (0:ℝ) 1) : Measurable (zerosAt x) := by
  have h1 := lastZero_meas.comp (measurable_id.prodMk (measurable_const (a := x)))
  have h2 := nextZero_meas.comp (measurable_id.prodMk (measurable_const (a := x)))
  simp only [Function.comp_def, id_eq, ite_eq_left hx] at h1 h2
  exact h1.prodMk h2

/-- **The joint law of the two zeros around x** has the density `inten` on (0,x) × (x,1). -/
theorem zeros_law (hx : x ∈ Ioo (0:ℝ) 1) : wiener.map (zerosAt x) =
    (volume.restrict (Ioo 0 x ×ˢ Ioo x 1)).withDensity fun p => ENNReal.ofReal (inten p.1 p.2) := by
  set μ := (volume.restrict (Ioo 0 x ×ˢ Ioo x 1)).withDensity fun p => ENNReal.ofReal (inten p.1 p.2)
  have hR : MeasurableSet (Ioo 0 x ×ˢ Ioo x 1) := measurableSet_Ioo.prod measurableSet_Ioo
  have hμ : ∀ s ∈ Ioo 0 x, ∀ t ∈ Ioo x 1, μ (quad s t) = boxVal s t := by
    intro s hs t ht
    have e : quad s t ∩ Ioo 0 x ×ˢ Ioo x 1 = Ioo 0 s ×ˢ Ioo t 1 := by
      ext p
      simp only [quad, mem_inter_iff, mem_prod, mem_Iio, mem_Ioi, mem_Ioo]
      have := hs.2; have := ht.1
      constructor
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩; exact ⟨⟨c, a⟩, b, f⟩
      · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨b, c⟩, ⟨a, by linarith⟩, by linarith, d⟩
    rw [withDensity_apply _ (quad_meas s t), Measure.restrict_restrict (quad_meas s t), e,
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ inten_meas.ennreal_ofReal.aemeasurable]
    exact inten_box hs.1 (hs.2.trans ht.1) ht.2
  have hae : ∀ᵐ p ∂μ, p ∈ Ioo 0 x ×ˢ Ioo x 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hR)
  have hμ1 : IsProbabilityMeasure μ := ⟨by
    rw [← quad_one hx hμ]
    refine measure_congr ?_
    filter_upwards [hae] with p hp
    exact ⟨fun _ => ⟨hp.1.2, hp.2.1⟩, fun _ => trivial⟩⟩
  have hZ := zerosAt_meas hx
  have : IsProbabilityMeasure (wiener.map (zerosAt x)) :=
    ⟨by rw [Measure.map_apply hZ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine quad_ext hx (fun s hs t ht => ?_) hμ ?_ ?_
  · rw [Measure.map_apply hZ (quad_meas s t), boxVal, ← free_prob hs.1 (hs.2.trans ht.1) ht.2]
    congr 1
    ext W
    change (lastZero W x < s ∧ t < nextZero W x) ↔ Free s t W
    rw [lastZero_lt hs.1 hs.2.le hx.2, lt_nextZero ht.1.le ht.2]
    constructor
    · rintro ⟨h1, h2⟩ u hu
      rcases le_total u x with h | h
      · exact h1 u ⟨hu.1, h⟩
      · exact h2 u ⟨h, hu.2⟩
    · exact fun h => ⟨fun u hu => h u ⟨hu.1, hu.2.trans ht.1.le⟩,
        fun u hu => h u ⟨hs.2.le.trans hu.1, hu.2⟩⟩
  · refine (ae_map_iff hZ.aemeasurable ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_snd measurable_const))).mpr (ae_of_all _ fun W => ?_)
    exact ⟨(lastZero_mem hx.1.le).1, (nextZero_mem hx.2.le).2⟩
  · filter_upwards [hae] with p hp using ⟨hp.1.1.le, hp.2.2.le⟩

end OracleCount.WeakTrend
