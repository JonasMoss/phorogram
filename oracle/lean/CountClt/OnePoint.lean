module

public import CountClt.Band
public import CountClt.Expected
public import CountClt.Sorted
public import Mathlib.Tactic

/-! # An observation with a given path around it

`curve_prob`: a block of length of order 1/T has, with a probability bounded below, an observation x
near its middle such that the path from x stays between g and g+δ in the whole block. Here g is any
Lipschitz curve with g 0 = 0 that is positive near 0. The event uses only the counts in the block.
There is at most one such observation, as g is positive near 0. So the probability is the expected
number of these observations, and for a fixed x the two sides are independent (`right_band`,
`left_band`). -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-! ### Counts as functions of the position -/

theorem count_split {S S' S'' : Set ℝ} (w : Batch) (h : S'' = S ∪ S') (hd : Disjoint S S') :
    countIn S'' w = countIn S w + countIn S' w := by
  classical
  subst h
  simp only [countIn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : w.2 i ∈ S
  · have h2 : w.2 i ∉ S' := fun h2 => disjoint_left.mp hd h1 h2
    simp [h1, h2]
  · simp [h1]

theorem count_empty (w : Batch) : countIn ∅ w = 0 := by simp [countIn]

theorem count_ioc_sub (w : Batch) (x y : ℝ) :
    countIn (Ioc x y) w = countIn (Iic y) w - countIn (Iic x) w := by
  rcases le_total x y with h | h
  · rw [count_split w (Iic_union_Ioc_eq_Iic h).symm (disjoint_left.mpr fun z h1 h2 =>
      h2.1.not_ge h1)]
    omega
  · rw [Ioc_eq_empty h.not_gt, count_empty,
      Nat.sub_eq_zero_of_le (countIn_mono (Iic_subset_Iic.mpr h) w)]

theorem count_ico_sub (w : Batch) (x y : ℝ) :
    countIn (Ico x y) w = countIn (Iio y) w - countIn (Iio x) w := by
  rcases le_total x y with h | h
  · rw [count_split w (Iio_union_Ico_eq_Iio h).symm (disjoint_left.mpr fun z h1 h2 =>
      h2.1.not_gt h1)]
    omega
  · rw [Ico_eq_empty h.not_gt, count_empty,
      Nat.sub_eq_zero_of_le (countIn_mono (Iio_subset_Iio h) w)]

theorem count_point_sub (w : Batch) (x : ℝ) :
    countIn {x} w = countIn (Iic x) w - countIn (Iio x) w := by
  rw [count_split w (S := Iio x) (S' := {x}) (Iio_union_right (a := x)).symm
    (disjoint_left.mpr fun z h1 h2 => (h1 : z < x).ne h2)]
  omega

theorem meas_iio : Measurable fun p : ℝ × Batch => countIn (Iio p.1) p.2 := by
  refine measurable_of_Ici fun k => ?_
  have h : (fun p : ℝ × Batch => countIn (Iio p.1) p.2) ⁻¹' Ici k =
      ⋃ q : ℚ, Ioi (q:ℝ) ×ˢ (countIn (Iic (q:ℝ)) ⁻¹' Ici k) := by
    ext ⟨x, w⟩
    simp only [mem_preimage, mem_Ici, mem_iUnion, mem_prod, mem_Ioi]
    constructor
    · intro h
      obtain ⟨a, ha, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (count_left w x)
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn ha
      exact ⟨q, h2, by rw [show countIn (Iic (q:ℝ)) w = _ from hs ⟨h1, h2⟩]; exact h⟩
    · rintro ⟨q, h1, h2⟩
      exact h2.trans (countIn_mono (fun z hz => lt_of_le_of_lt hz h1) w)
  rw [h]
  exact MeasurableSet.iUnion fun q => measurableSet_Ioi.prod
    (measurable_countIn measurableSet_Iic measurableSet_Ici)

theorem meas_iic : Measurable fun p : ℝ × Batch => countIn (Iic p.1) p.2 := by
  refine measurable_of_Iic fun k => ?_
  have h : (fun p : ℝ × Batch => countIn (Iic p.1) p.2) ⁻¹' Iic k =
      ⋃ q : ℚ, Iio (q:ℝ) ×ˢ (countIn (Iic (q:ℝ)) ⁻¹' Iic k) := by
    ext ⟨x, w⟩
    simp only [mem_preimage, mem_Iic, mem_iUnion, mem_prod, mem_Iio]
    constructor
    · intro h
      obtain ⟨a, ha, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (count_right w x)
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn ha
      exact ⟨q, h1, by rw [(hs ⟨h1, h2⟩ : _ ∧ countIn (Iic (q:ℝ)) w = _).2]; exact h⟩
    · rintro ⟨q, h1, h2⟩
      exact (countIn_mono (Iic_subset_Iic.mpr h1.le) w).trans h2
  rw [h]
  exact MeasurableSet.iUnion fun q => measurableSet_Iio.prod
    (measurable_countIn measurableSet_Iic measurableSet_Iic)

/-! ### The event at a point -/

/-- The path to the right of x, for an observation at x that is not counted in w. -/
def BandR (F g : ℝ → ℝ) (δ : ℝ) (n : ℕ) (T d x : ℝ) (w : Batch) (y : ℝ) : Prop :=
  x ≤ y → y < d → g (T*(y-x)) ≤ (1 + countIn (Ioc x y) w - n*(F y - F x))/T ∧
    (1 + countIn (Ioc x y) w - n*(F y - F x))/T ≤ g (T*(y-x)) + δ

/-- The path to the left of x. -/
def BandL (F g : ℝ → ℝ) (δ : ℝ) (n : ℕ) (T c x : ℝ) (w : Batch) (y : ℝ) : Prop :=
  c ≤ y → y ≤ x → g (T*(y-x)) ≤ (n*(F x - F y) - countIn (Ico y x) w)/T ∧
    (n*(F x - F y) - countIn (Ico y x) w)/T ≤ g (T*(y-x)) + δ

/-- The path around x stays in the band in the whole block [c,d). -/
def Band (F g : ℝ → ℝ) (δ : ℝ) (n : ℕ) (T c d x : ℝ) (w : Batch) : Prop :=
  (∀ y, BandR F g δ n T d x w y) ∧ ∀ y, BandL F g δ n T c x w y

variable {F g : ℝ → ℝ} {δ T c d x : ℝ} {n : ℕ} {w : Batch}

theorem bandR_dense (hF : Continuous F) (hg : Continuous g) (hT : 0 < T)
    (h : ∀ q : ℚ, BandR F g δ n T d x w q) (y : ℝ) : BandR F g δ n T d x w y := by
  intro h1 h2
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn h2
  have := band_dense (N := fun t => countIn (Ioc x t) w) (a := x) (b := b)
    (lo := fun y => g (T*(y-x))*T + n*(F y - F x) - 1)
    (hi := fun y => (g (T*(y-x))+δ)*T + n*(F y - F x) - 1) (by fun_prop) (by fun_prop)
    (fun t ht => ioc_right x w t ht.1) (fun t ht hr => ?_) y ⟨h1, hb1.le⟩
  · rw [le_div_iff₀ hT, div_le_iff₀ hT]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q:ℝ) = t := hr.elim (fun h => ⟨b, h.symm⟩) id
    have := h q ht.1 (ht.2.trans_lt hb2)
    rw [le_div_iff₀ hT, div_le_iff₀ hT] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem bandL_dense (hF : Continuous F) (hg : Continuous g) (hT : 0 < T)
    (hc : BandL F g δ n T c x w c) (h : ∀ q : ℚ, BandL F g δ n T c x w q) (y : ℝ) :
    BandL F g δ n T c x w y := by
  intro h1 h2
  have := band_dense (N := fun t => countIn (Ico (-t) x) w) (a := -x) (b := -c)
    (lo := fun t => n*(F x - F (-t)) - (g (T*(-t-x))+δ)*T)
    (hi := fun t => n*(F x - F (-t)) - g (T*(-t-x))*T) (by fun_prop) (by fun_prop)
    (fun t ht => ?_) (fun t ht hr => ?_) (-y) ⟨by linarith, by linarith⟩
  · rw [neg_neg] at this
    rw [le_div_iff₀ hT, div_le_iff₀ hT]
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · have h : ∀ i, ∀ᶠ v in 𝓝[>] t, (-v ≤ w.2 i ↔ -t ≤ w.2 i) := fun i => by
      rcases le_or_gt (-t) (w.2 i) with h | h
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact iff_of_true ((neg_le_neg (le_of_lt hv)).trans h) h
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t < -w.2 i by linarith))]
          with v hv
        exact iff_of_false (not_le.mpr (by linarith [show v < -w.2 i from hv])) h.not_ge
    filter_upwards [eventually_all.mpr h] with v hv
    exact count_congr fun i => and_congr_left fun _ => hv i
  · have h3 : BandL F g δ n T c x w (-t) := by
      rcases hr with rfl | ⟨q, rfl⟩
      · rwa [neg_neg]
      · exact_mod_cast h (-q)
    have := h3 (by linarith [ht.2]) (by linarith [ht.1])
    rw [le_div_iff₀ hT, div_le_iff₀ hT] at this
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

theorem meas_bandR (hF : Continuous F) (hg : Continuous g) (y : ℝ) :
    MeasurableSet {p : ℝ × Batch | BandR F g δ n T d p.1 p.2 y} := by
  have h1 : Measurable fun p : ℝ × Batch => ((countIn (Ioc p.1 y) p.2 : ℕ) : ℝ) := by
    simp_rw [count_ioc_sub]
    exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (((measurable_countIn measurableSet_Iic).comp measurable_snd).sub meas_iic)
  have h2 := hF.measurable
  have h3 := hg.measurable
  unfold BandR
  refine measurableSet_setOfPred.mpr (.imp (measurableSet_setOfPred.mp
    (measurableSet_le measurable_fst measurable_const)) (.imp measurable_const (.and
      (measurableSet_setOfPred.mp (measurableSet_le (by fun_prop) (by fun_prop)))
      (measurableSet_setOfPred.mp (measurableSet_le (by fun_prop) (by fun_prop))))))

theorem meas_bandL (hF : Continuous F) (hg : Continuous g) (y : ℝ) :
    MeasurableSet {p : ℝ × Batch | BandL F g δ n T c p.1 p.2 y} := by
  have h1 : Measurable fun p : ℝ × Batch => ((countIn (Ico y p.1) p.2 : ℕ) : ℝ) := by
    simp_rw [count_ico_sub]
    exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (meas_iio.sub ((measurable_countIn measurableSet_Iio).comp measurable_snd))
  have h2 := hF.measurable
  have h3 := hg.measurable
  unfold BandL
  refine measurableSet_setOfPred.mpr (.imp measurable_const (.imp (measurableSet_setOfPred.mp
    (measurableSet_le measurable_const measurable_fst)) (.and
      (measurableSet_setOfPred.mp (measurableSet_le (by fun_prop) (by fun_prop)))
      (measurableSet_setOfPred.mp (measurableSet_le (by fun_prop) (by fun_prop))))))

theorem meas_bands (hF : Continuous F) (hg : Continuous g) (hT : 0 < T) :
    MeasurableSet {p : ℝ × Batch | Band F g δ n T c d p.1 p.2} := by
  have h : {p : ℝ × Batch | Band F g δ n T c d p.1 p.2} =
      (⋂ q : ℚ, {p | BandR F g δ n T d p.1 p.2 q}) ∩ ({p | BandL F g δ n T c p.1 p.2 c} ∩
        ⋂ q : ℚ, {p | BandL F g δ n T c p.1 p.2 q}) := by
    ext p
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨fun q => h.1 q, h.2 c, fun q => h.2 q⟩, fun h =>
      ⟨bandR_dense hF hg hT h.1, bandL_dense hF hg hT h.2.1 h.2.2⟩⟩
  rw [h]
  exact (MeasurableSet.iInter fun q : ℚ => meas_bandR hF hg q).inter ((meas_bandL hF hg c).inter
    (MeasurableSet.iInter fun q : ℚ => meas_bandL hF hg q))

/-- The band depends on the counts in the block, without x. -/
theorem band_congr {w' : Batch} (hc : c ≤ x) (hd : x < d)
    (h : ∀ S, MeasurableSet S → S ⊆ Ico c d → x ∉ S → countIn S w' = countIn S w) :
    Band F g δ n T c d x w' ↔ Band F g δ n T c d x w := by
  refine and_congr (forall_congr' fun y => forall_congr' fun h1 => forall_congr' fun h2 => ?_)
    (forall_congr' fun y => forall_congr' fun h1 => forall_congr' fun h2 => ?_)
  · rw [h (Ioc x y) measurableSet_Ioc (fun z hz => ⟨hc.trans hz.1.le, hz.2.trans_lt h2⟩)
      fun h => h.1.ne rfl]
  · rw [h (Ico y x) measurableSet_Ico (fun z hz => ⟨h1.trans hz.1, hz.2.trans hd⟩)
      fun h => h.2.ne rfl]

/-- An observation in J with the path in the band. -/
def IsMark (F g : ℝ → ℝ) (δ : ℝ) (n : ℕ) (T c d : ℝ) (J : Set ℝ) (w : Batch) (x : ℝ) : Prop :=
  x ∈ J ∧ countIn {x} w = 1 ∧ Band F g δ n T c d x w

theorem isMark_congr {J : Set ℝ} (hJ : J ⊆ Ico c d) {w' : Batch}
    (h : ∀ S, MeasurableSet S → S ⊆ Ico c d → countIn S w' = countIn S w) :
    IsMark F g δ n T c d J w' x ↔ IsMark F g δ n T c d J w x := by
  refine and_congr_right fun hx => ?_
  rw [h {x} (measurableSet_singleton x) (singleton_subset_iff.mpr (hJ hx)),
    band_congr (hJ hx).1 (hJ hx).2 fun S h1 h2 _ => h S h1 h2]

theorem exists_point {S : Set ℝ} (h : countIn S w ≠ 0) : ∃ i, w.2 i ∈ S := by
  classical
  by_contra! hc
  exact h (Finset.sum_eq_zero fun i _ => ite_eq_right (hc i))

/-- **Two marks cannot be close**, as each path would be above the other one. -/
theorem mark_unique {J : Set ℝ} {r : ℝ} (hJ : J ⊆ Ico c d) (hT : 0 < T) (hF : Continuous F)
    (hg : Continuous g) (hr : ∀ x ∈ J, ∀ y ∈ J, T*(y-x) ≤ r)
    (hpos : ∀ t, 0 < |t| → |t| ≤ r → 0 < g t) {x y : ℝ} (hx : IsMark F g δ n T c d J w x)
    (hy : IsMark F g δ n T c d J w y) : x = y := by
  wlog hxy : x < y generalizing x y
  · rcases eq_or_ne x y with h | h
    · exact h
    · exact (this hy hx (h.symm.lt_of_le (not_lt.mp hxy))).symm
  exfalso
  have ht : 0 < T*(y-x) := mul_pos hT (by linarith)
  have h1 := (hy.2.2.2 x (hJ hx.1).1 hxy.le).1
  have h2 : 0 < g (T*(x-y)) := hpos _ (by
    rw [show T*(x-y) = -(T*(y-x)) by ring, abs_neg, abs_of_pos ht]; exact ht) (by
    rw [show T*(x-y) = -(T*(y-x)) by ring, abs_neg, abs_of_pos ht]; exact hr x hx.1 y hy.1)
  have h3 : 0 < g (T*(y-x)) := hpos _ (by rwa [abs_of_pos ht]) (by
    rw [abs_of_pos ht]; exact hr x hx.1 y hy.1)
  have h4 : countIn (Ico x y) w = 1 + countIn (Ioo x y) w := by
    rw [← hx.2.1]
    exact count_split w (by rw [singleton_union, insert_left_Ioo hxy])
      (disjoint_left.mpr fun z h1 h2 => h2.1.ne (h1 : z = x).symm)
  have h5 : g (T*(y-x))*T ≤ 1 + countIn (Ioo x y) w - n*(F y - F x) := by
    have e1 : ∀ᶠ v in 𝓝[<] y, countIn (Iic v) w = countIn (Iio y) w := count_left w y
    have e2 : ∀ᶠ v in 𝓝[<] y,
        0 ≤ 1 + (countIn (Ioo x y) w : ℝ) - n*(F v - F x) - g (T*(v-x))*T := by
      filter_upwards [e1, Ioo_mem_nhdsLT hxy] with v hv hv'
      have h6 := (hx.2.2.1 v hv'.1.le (hv'.2.trans (hJ hy.1).2)).1
      rw [le_div_iff₀ hT] at h6
      have h7 : countIn (Ioc x v) w = countIn (Ioo x y) w := by
        have h8 := count_ico_sub w x y
        have h9 := count_ioc_sub w x v
        have h10 := count_point_sub w x
        rw [hx.2.1] at h10
        rw [hv] at h9
        omega
      rw [h7] at h6
      linarith
    have e3 : Continuous fun v =>
        1 + (countIn (Ioo x y) w : ℝ) - n*(F v - F x) - g (T*(v-x))*T := by
      fun_prop
    have := ge_of_tendsto ((e3.tendsto y).mono_left nhdsWithin_le_nhds) e2
    linarith
  rw [le_div_iff₀ hT, h4] at h1
  push_cast at h1
  nlinarith [mul_pos h2 hT, mul_pos h3 hT]

/-! ### The probability at a fixed point -/

/-- The law has a density between m and M on [0,1]. -/
structure Steady (μ : Measure ℝ) (m M : ℝ) : Prop where
  pos : 0 < m
  low : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → m*(y-x) ≤ lawTime μ y - lawTime μ x
  high : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → lawTime μ y - lawTime μ x ≤ M*(y-x)

variable {μ : Measure ℝ} {m M K : ℝ}

theorem time_mem (hμ : Steady μ m M) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) (z : ℝ) :
    lawTime μ z ∈ Ioc (lawTime μ x) (lawTime μ y) ↔ z ∈ Ioc x y := by
  have hm := hμ.pos
  have hmono := monotone_lawTime μ
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨lt_of_not_ge fun h => (hmono h).not_gt h1, le_of_not_gt fun h => ?_⟩
    have h3 := hμ.low y (min z 1) (hx.trans hxy) (le_min h.le hy.le) (min_le_right _ _)
    have h4 : 0 < m*(min z 1 - y) := mul_pos hm (sub_pos.mpr (lt_min h hy))
    linarith [hmono (min_le_left z 1)]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, hmono h2⟩
    have h3 := hμ.low x z hx h1.le (h2.trans hy.le)
    have h4 : 0 < m*(z - x) := mul_pos hm (sub_pos.mpr h1)
    linarith

theorem time_inc (hμ : Steady μ m M) (hT : 0 < T) (hn : (n:ℝ) = T^3) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y < 1) (w : Batch) :
    batchZ n T (mapBatch (lawTime μ) w) (T*lawTime μ y) -
      batchZ n T (mapBatch (lawTime μ) w) (T*lawTime μ x) =
      (countIn (Ioc x y) w - n*(lawTime μ y - lawTime μ x))/T := by
  rw [batchZ_inc hT hn (mul_le_mul_of_nonneg_left (monotone_lawTime μ hxy) hT.le), zone,
    mul_div_cancel_left₀ _ hT.ne', mul_div_cancel_left₀ _ hT.ne', hn]
  have : countIn (Ioc (lawTime μ x) (lawTime μ y)) (mapBatch (lawTime μ) w) =
      countIn (Ioc x y) w := (show _ = countIn (lawTime μ ⁻¹' Ioc _ _) w from rfl).trans
        (count_congr fun i => time_mem hμ hx hxy hy (w.2 i))
  rw [this]
  congr 1; ring

/-- A curve in another time, extended to the line. -/
theorem retime (hK : 0 ≤ K) {S : Set ℝ} {φ ψ : ℝ → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, |ψ x - ψ y| ≤ K*|φ x - φ y|) :
    ∃ g, LipK K g ∧ ∀ x ∈ S, g (φ x) = ψ x := by
  let i := Function.invFunOn φ S
  have hi (x) (hx : x ∈ S) : i (φ x) ∈ S ∧ φ (i (φ x)) = φ x :=
    ⟨Function.invFunOn_mem ⟨x, hx, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩
  have h1 : LipschitzOnWith ⟨K, hK⟩ (ψ ∘ i) (φ '' S) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have := h _ (hi x hx).1 _ (hi y hy).1
    rw [(hi x hx).2, (hi y hy).2] at this
    exact this
  obtain ⟨g, hg, he⟩ := h1.extend_real
  refine ⟨g, fun s t => hg.dist_le_mul s t, fun x hx => ?_⟩
  rw [← he ⟨x, hx, rfl⟩]
  have := h _ (hi x hx).1 _ hx
  rw [(hi x hx).2, sub_self, abs_zero, mul_zero] at this
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

theorem retime_law (hμ : Steady μ m M) (hT : 0 < T) (hg : LipK K g) {x y z : ℝ}
    (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    |g (T*(y-x)) - g (T*(z-x))| ≤ K/m*|T*lawTime μ y - T*lawTime μ z| := by
  have hm := hμ.pos
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (hg 1 0)
  refine (hg _ _).trans ?_
  rw [show T*(y-x) - T*(z-x) = T*(y-z) by ring, ← mul_sub, abs_mul, abs_mul, abs_of_pos hT,
    div_mul_eq_mul_div, le_div_iff₀ hm]
  have h : m*|y-z| ≤ |lawTime μ y - lawTime μ z| := by
    rcases le_total y z with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
      exact (by linarith [hμ.low y z hy.1 h hz.2] : m*(z-y) ≤ _).trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (by linarith [hμ.low z y hz.1 h hy.2] : m*(y-z) ≤ _).trans (le_abs_self _)
  calc K*(T*|y-z|)*m = K*T*(m*|y-z|) := by ring
    _ ≤ K*T*|lawTime μ y - lawTime μ z| := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

variable [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem Steady.hi_pos {μ : Measure ℝ} (hμ : Steady μ m M) : 0 < M := by
  have h0 := hμ.pos
  have h1 := hμ.low 0 1 le_rfl zero_le_one le_rfl
  have h2 := hμ.high 0 1 le_rfl zero_le_one le_rfl
  linarith

/-- For a fixed x with room on both sides the band has probability at least q/T². The numbers q and
N serve all laws between m and M. -/
theorem point_prob_unif (hm : 0 < m) (hM : 0 < M) {b : ℝ} (hK : 0 < K) (hb : 0 < b) (hδ : 0 < δ) :
    ∃ q N : ℝ, 0 < q ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ],
      Steady μ m M →
      ∀ (g : ℝ → ℝ) (n : ℕ) (T c d x : ℝ), LipK K g → g 0 = 0 → 0 < T → N ≤ T →
      (n:ℝ) = T^3 → 0 ≤ c → d ≤ 1 → T*(d-c) ≤ 2*b → b/4 ≤ T*(x-c) → b/4 ≤ T*(d-x) →
      q/T^2 ≤ (poissonSample μ n).real
        {w | countIn {x} w = 0 ∧ Band (lawTime μ) g δ n T c d x w} := by
  obtain ⟨c₁, N₁, hc₁, hr⟩ := right_band (K := K/m) (H₀ := m*(b/4)) (H := M*(2*b)) (δ := δ)
    (by positivity) (by positivity) (by positivity) hδ
  obtain ⟨c₂, N₂, hc₂, hl⟩ := left_band (K := K/m) (H₀ := m*(b/4)) (H := M*(2*b)) (δ := δ)
    (by positivity) (by positivity) (by positivity) hδ
  refine ⟨c₁*c₂, max N₁ N₂, by positivity, ?_⟩
  intro μ _ _ hμ g n T c d x hg hg0 hT hN hn hc hd hlen hxc hxd
  set F := lawTime μ with hF
  have hmono : Monotone F := monotone_lawTime μ
  have hxc' : c < x := by
    by_contra! h
    nlinarith
  have hxd' : x < d := by
    by_contra! h
    nlinarith
  have hx1 : x < 1 := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hF0 (y) : 0 ≤ F y := cdf_nonneg μ y
  have hF1 (y) : F y ≤ 1 := cdf_le_one μ y
  -- the curve in the time of the law
  obtain ⟨g₁, hg₁, e₁⟩ := retime (S := Icc x 1) (φ := fun y => T*(F y - F x))
    (ψ := fun y => g (T*(y-x))) (show 0 ≤ K/m by positivity) (fun y hy z hz => by
      have := retime_law hμ hT hg (x := x) (y := y) (z := z) ⟨hx0.trans hy.1, hy.2⟩
        ⟨hx0.trans hz.1, hz.2⟩
      rwa [show T*(F y - F x) - T*(F z - F x) = T*F y - T*F z by ring])
  obtain ⟨g₂, hg₂, e₂⟩ := retime (S := Icc 0 x) (φ := fun y => T*(F x - F y))
    (ψ := fun y => g (T*(y-x))) (show 0 ≤ K/m by positivity) (fun y hy z hz => by
      have := retime_law hμ hT hg (x := x) (y := y) (z := z) ⟨hy.1, hy.2.trans hx1.le⟩
        ⟨hz.1, hz.2.trans hx1.le⟩
      rwa [show T*(F x - F y) - T*(F x - F z) = -(T*F y - T*F z) by ring, abs_neg])
  have z₁ : g₁ 0 = 0 := by simpa [hg0] using e₁ x ⟨le_rfl, hx1.le⟩
  have z₂ : g₂ 0 = 0 := by simpa [hg0] using e₂ x ⟨hx0, le_rfl⟩
  have l₁ := hμ.low x d hx0 hxd'.le hd
  have u₁ := hμ.high x d hx0 hxd'.le hd
  have l₂ := hμ.low c x hc hxc'.le hx1.le
  have u₂ := hμ.high c x hc hxc'.le hx1.le
  have scale {u v : ℝ} (h : u ≤ v) : T*u ≤ T*v := mul_le_mul_of_nonneg_left h hT.le
  obtain ⟨E₁, hE₁, hp₁, hw₁⟩ := hr n T (T*F x) (T*(F d - F x)) g₁ ((le_max_left _ _).trans hN) hn
    (mul_nonneg hT.le (hF0 x)) (by nlinarith [scale l₁]) (by nlinarith [scale u₁])
    (by nlinarith [hF1 d]) hg₁ z₁
  obtain ⟨E₂, hE₂, hp₂, hw₂⟩ := hl n T (T*F x) (T*(F x - F c)) g₂ ((le_max_right _ _).trans hN) hn
    (mul_le_of_le_one_right hT.le (hF1 x)) (by nlinarith [scale l₂]) (by nlinarith [scale u₂])
    (by nlinarith [hF0 c]) hg₂ z₂
  have hdis : Disjoint (zone T (T*F x) (T*F x + T*(F d - F x)))
      (zone T (T*F x - T*(F x - F c)) (T*F x)) := (Ioc_disjoint_Ioc_of_le le_rfl).symm
  have hE : MeasurableSet (E₁ ∩ E₂) :=
    (region_le measurableSet_Ioc _ hE₁).inter (region_le measurableSet_Ioc _ hE₂)
  have h1 : c₁*c₂/T^2 ≤ (batchLaw n).real (E₁ ∩ E₂) := by
    rw [batchLaw, region_pair n measurableSet_Ioc measurableSet_Ioc hdis hE₁ hE₂]
    calc c₁*c₂/T^2 = c₁/T*(c₂/T) := by field_simp
      _ ≤ _ := mul_le_mul hp₁ hp₂ (by positivity) measureReal_nonneg
  have h2 : (batchLaw n).real (E₁ ∩ E₂) =
      (poissonSample μ n).real (mapBatch F ⁻¹' (E₁ ∩ E₂)) := by
    rw [batchLaw, ← map_lawTime μ, ← mapBatch_law μ hmono.measurable,
      map_measureReal_apply (measurable_mapBatch hmono.measurable) hE]
  rw [h2] at h1
  refine h1.trans (ENNReal.toReal_mono (by finiteness) (measure_mono_ae ?_))
  have hQ : ∀ᵐ w ∂poissonSample μ n, ∀ q : ℚ, ∀ i, w.2 i ≠ (q:ℝ) :=
    ae_all_iff.mpr fun q => no_point μ n q
  filter_upwards [no_point μ n x, no_point μ n c, hQ] with w hwx hwc hwQ hw
  have hw₁ := hw₁ _ hw.1
  have hw₂ := hw₂ _ hw.2
  have hFc := continuous_lawTime μ
  refine ⟨?_, bandR_dense hFc hg.cont hT fun q => ?_, ?_⟩
  · by_contra h
    obtain ⟨i, hi⟩ := exists_point h
    exact hwx i hi
  · intro h3 h4
    have h5 := hw₁ (T*(F q - F x)) ⟨mul_nonneg hT.le (sub_nonneg.mpr (hmono h3)),
      scale (sub_le_sub_right (hmono h4.le) _)⟩
    rw [e₁ q ⟨h3, h4.le.trans hd⟩, show T*F x + T*(F q - F x) = T*F q by ring,
      time_inc hμ hT hn hx0 h3 (h4.trans_le hd), ← add_div, ← add_sub_assoc] at h5
    exact h5
  · have left (y : ℝ) (hy : ∀ i, w.2 i ≠ y) : BandL F g δ n T c x w y := by
      intro h3 h4
      have h5 := hw₂ (T*(F x - F y)) ⟨mul_nonneg hT.le (sub_nonneg.mpr (hmono h4)),
        scale (sub_le_sub_left (hmono h3) _)⟩
      have h6 := time_inc hμ hT hn (hc.trans h3) h4 hx1 w
      have h7 : countIn (Ioc y x) w = countIn (Ico y x) w := count_congr fun i =>
        ⟨fun h => ⟨h.1.le, h.2.lt_of_ne (hwx i)⟩, fun h => ⟨h.1.lt_of_ne (hy i).symm, h.2.le⟩⟩
      have h8 : batchZ n T (mapBatch F w) (T*F y) - batchZ n T (mapBatch F w) (T*F x) =
          (n*(F x - F y) - countIn (Ico y x) w)/T := by
        rw [← neg_sub (batchZ n T (mapBatch F w) (T*F x)), h6, h7, ← neg_div, neg_sub]
      rw [e₂ y ⟨hc.trans h3, h4⟩, show T*F x - T*(F x - F y) = T*F y by ring, h8] at h5
      exact h5
    exact bandL_dense hFc hg.cont hT (left c hwc) fun q => left q (hwQ q)

/-- `point_prob_unif` for one law. -/
theorem point_prob (hμ : Steady μ m M) {b : ℝ} (hK : 0 < K) (hb : 0 < b) (hδ : 0 < δ) :
    ∃ q N : ℝ, 0 < q ∧ ∀ (g : ℝ → ℝ) (n : ℕ) (T c d x : ℝ), LipK K g → g 0 = 0 → 0 < T → N ≤ T →
      (n:ℝ) = T^3 → 0 ≤ c → d ≤ 1 → T*(d-c) ≤ 2*b → b/4 ≤ T*(x-c) → b/4 ≤ T*(d-x) →
      q/T^2 ≤ (poissonSample μ n).real
        {w | countIn {x} w = 0 ∧ Band (lawTime μ) g δ n T c d x w} := by
  obtain ⟨q, N, hq, h⟩ := point_prob_unif hμ.pos hμ.hi_pos hK hb hδ
  exact ⟨q, N, hq, h μ hμ⟩

/-! ### Some observation in the block -/

theorem mem_without {J : Set ℝ} (hJ : J ⊆ Ico c d) (i : Fin w.1) :
    (w.2 i ∈ J ∧ countIn {w.2 i} (without w i) = 0 ∧ Band F g δ n T c d (w.2 i) (without w i)) ↔
      IsMark F g δ n T c d J w (w.2 i) := by
  classical
  refine and_congr_right fun hx => and_congr ?_ (band_congr (hJ hx).1 (hJ hx).2 fun S _ _ h => ?_)
  · rw [countIn_without {w.2 i} w i, ite_eq_left (mem_singleton _)]
    omega
  · rw [countIn_without S w i, ite_eq_right h, add_zero]

/-- The part of the block where the observation is. -/
def strip (T c d j : ℝ) : Set ℝ := Ioc ((c+d)/2) ((c+d)/2 + j/T)

/-- The event that the block has a mark. -/
def markEvent (F g : ℝ → ℝ) (δ : ℝ) (n : ℕ) (T c d j : ℝ) : Set Batch :=
  {w | ∃ x, IsMark F g δ n T c d (strip T c d j) w x}

theorem markEvent_eq {J : Set ℝ} (hJ : J ⊆ Ico c d) :
    {w | ∃ x, IsMark F g δ n T c d J w x} = {w | ∃ i, (w.2 i, without w i) ∈
      {p : ℝ × Batch | p.1 ∈ J ∧ countIn {p.1} p.2 = 0 ∧ Band F g δ n T c d p.1 p.2}} := by
  ext w
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := exists_point (S := {x}) (w := w) (by rw [hx.2.1]; exact one_ne_zero)
    have hi : w.2 i = x := hi
    exact ⟨i, (mem_without hJ i).mpr (hi ▸ hx)⟩
  · rintro ⟨i, hi⟩
    exact ⟨w.2 i, (mem_without hJ i).mp hi⟩

theorem meas_marks (hF : Continuous F) (hg : Continuous g) (hT : 0 < T) {J : Set ℝ}
    (hJ : MeasurableSet J) : MeasurableSet
      {p : ℝ × Batch | p.1 ∈ J ∧ countIn {p.1} p.2 = 0 ∧ Band F g δ n T c d p.1 p.2} := by
  have h : Measurable fun p : ℝ × Batch => countIn {p.1} p.2 := by
    simp_rw [count_point_sub]; exact meas_iic.sub meas_iio
  exact (measurable_fst hJ).inter ((h (measurableSet_singleton 0)).inter (meas_bands hF hg hT))

theorem exists_meas {E : Set (ℝ × Batch)} (hE : MeasurableSet E) :
    MeasurableSet {w : Batch | ∃ i, (w.2 i, without w i) ∈ E} := by
  have h := measurable_points_sum (measurable_one.indicator hE :
    Measurable (E.indicator (1 : ℝ × Batch → ℝ≥0∞)))
  have h3 : {w : Batch | ∃ i, (w.2 i, without w i) ∈ E} =
      (fun w : Batch => ∑ i, E.indicator (1 : ℝ × Batch → ℝ≥0∞) (w.2 i, without w i)) ⁻¹' {0}ᶜ := by
    ext w; simp
  rw [h3]; exact h (measurableSet_singleton 0).compl

/-- The event uses only the counts in the block. -/
theorem markEvent_field (hF : Continuous F) (hg : Continuous g) (hT : 0 < T) {j : ℝ}
    (hJ : strip T c d j ⊆ Ico c d) :
    MeasurableSet[countField (Ico c d)] (markEvent F g δ n T c d j) := by
  have h1 : MeasurableSet (markEvent F g δ n T c d j) := by
    rw [markEvent, markEvent_eq hJ]
    exact exists_meas (meas_marks hF hg hT measurableSet_Ioc)
  have h2 := field_of_counts measurableSet_Ico (Φ := fun w => w ∈ markEvent F g δ n T c d j)
    (measurableSet_setOfPred.mp h1) fun w w' h => propext
      (exists_congr fun x => isMark_congr hJ h)
  exact (@measurableSet_setOfPred _ (countField (Ico c d)) _).mpr h2

omit [NullSingletonClass μ] in
theorem law_strip (hμ : Steady μ m M) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ENNReal.ofReal (m*(y-x)) ≤ μ (Ioc x y) := by
  have h : μ (Ioc x y) = ENNReal.ofReal (lawTime μ y - lawTime μ x) := by
    conv_lhs => rw [← measure_cdf μ]
    exact (ProbabilityTheory.cdf μ).measure_Ioc x y
  rw [h]
  exact ENNReal.ofReal_le_ofReal (hμ.low x y hx hxy hy)

/-- **A block has an observation with a given path around it**, with a probability that does not
depend on n, the block, the curve and the law between m and M. -/
theorem curve_prob_unif (hm : 0 < m) (hM : 0 < M) {b j : ℝ} (hK : 0 < K) (hb : 0 < b) (hδ : 0 < δ)
    (hj : 0 < j) (hjb : j ≤ b/8) :
    ∃ q N : ℝ, 0 < q ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ],
      Steady μ m M →
      ∀ (g : ℝ → ℝ) (n : ℕ) (T c d : ℝ), LipK K g → g 0 = 0 →
      (∀ t, 0 < |t| → |t| ≤ j → 0 < g t) → 0 < T → N ≤ T → (n:ℝ) = T^3 → 0 ≤ c → d ≤ 1 →
      b ≤ T*(d-c) → T*(d-c) ≤ 2*b →
      q ≤ (poissonSample μ n).real (markEvent (lawTime μ) g δ n T c d j) := by
  obtain ⟨q, N, hq, h⟩ := point_prob_unif hm hM hK hb hδ
  refine ⟨m*j*q, N, by positivity, ?_⟩
  intro μ _ _ hμ g n T c d hg hg0 hpos hT hN hn hc hd h1 h2
  set J := strip T c d j
  have hjT : T*(j/T) = j := mul_div_cancel₀ _ hT.ne'
  have hJ (x) (hx : x ∈ J) : b/4 ≤ T*(x-c) ∧ b/4 ≤ T*(d-x) := by
    have h3 := mul_lt_mul_of_pos_left hx.1 hT
    have h4 := mul_le_mul_of_nonneg_left hx.2 hT.le
    constructor <;> nlinarith
  have hJ' : J ⊆ Ico c d := fun x hx => by
    obtain ⟨h3, h4⟩ := hJ x hx
    refine ⟨?_, ?_⟩ <;> by_contra! h5 <;> nlinarith
  have hFc := continuous_lawTime μ
  set E := {p : ℝ × Batch | p.1 ∈ J ∧ countIn {p.1} p.2 = 0 ∧
    Band (lawTime μ) g δ n T c d p.1 p.2}
  have hE : MeasurableSet E := meas_marks hFc hg.cont hT measurableSet_Ioc
  have h3 := prob_unique_point μ n hE (.of_forall fun w i i' hi hi' => ?_)
  swap
  · have h4 := (mem_without hJ' i).mp hi
    have h5 := (mem_without hJ' i').mp hi'
    have h6 := mark_unique hJ' hT hFc hg.cont (fun x hx y hy => by
      have := mul_le_mul_of_nonneg_left (show y - x ≤ j/T by linarith [hx.1, hy.2]) hT.le
      linarith) hpos h4 h5
    by_contra hne
    classical
    have h7 := h4.2.1
    have h8 : countIn {w.2 i} w = (Finset.univ.filter fun l => w.2 l = w.2 i).card := by
      rw [Finset.card_filter]; rfl
    rw [h8] at h7
    exact hne (Finset.card_le_one.mp h7.le i (by simp) i' (by simp [h6]))
  rw [← markEvent_eq hJ'] at h3
  have h4 : ENNReal.ofReal (q/T^2) * ENNReal.ofReal (m*(j/T)) ≤
      ∫⁻ x, poissonSample μ n {w | (x, w) ∈ E} ∂μ := by
    have h5 : ENNReal.ofReal (m*(j/T)) ≤ μ J := by
      have h6 : 0 ≤ (c+d)/2 := by
        by_contra! h7
        nlinarith
      have h8 : (c+d)/2 + j/T ≤ 1 := by
        by_contra! h7
        have h9 := (hJ _ (right_mem_Ioc.mpr (lt_add_of_pos_right _ (div_pos hj hT)))).2
        nlinarith
      have := law_strip hμ h6 (le_add_of_nonneg_right (div_pos hj hT).le) h8
      rwa [add_sub_cancel_left] at this
    calc _ ≤ ENNReal.ofReal (q/T^2) * μ J := by gcongr
      _ = ∫⁻ x in J, ENNReal.ofReal (q/T^2) ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in J, poissonSample μ n {w | (x, w) ∈ E} ∂μ := by
          refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
          have h6 := h μ hμ g n T c d x hg hg0 hT hN hn hc hd h2 (hJ x hx).1 (hJ x hx).2
          refine ENNReal.ofReal_le_of_le_toReal (h6.trans (le_of_eq ?_))
          congr 2
          ext w
          exact (and_iff_right hx).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have h5 : ENNReal.ofReal (m*j*q) ≤ poissonSample μ n (markEvent (lawTime μ) g δ n T c d j) := by
    change _ ≤ poissonSample μ n {w | ∃ x, IsMark (lawTime μ) g δ n T c d J w x}
    rw [h3]
    calc ENNReal.ofReal (m*j*q) =
        ENNReal.ofReal n * (ENNReal.ofReal (q/T^2) * ENNReal.ofReal (m*(j/T))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hn]
          congr 1; field_simp
      _ ≤ _ := by
          rw [ENNReal.ofReal_natCast]
          exact mul_le_mul_right h4 _
  exact (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).mp h5

/-- `curve_prob_unif` for one law. -/
theorem curve_prob (hμ : Steady μ m M) {b j : ℝ} (hK : 0 < K) (hb : 0 < b) (hδ : 0 < δ)
    (hj : 0 < j) (hjb : j ≤ b/8) :
    ∃ q N : ℝ, 0 < q ∧ ∀ (g : ℝ → ℝ) (n : ℕ) (T c d : ℝ), LipK K g → g 0 = 0 →
      (∀ t, 0 < |t| → |t| ≤ j → 0 < g t) → 0 < T → N ≤ T → (n:ℝ) = T^3 → 0 ≤ c → d ≤ 1 →
      b ≤ T*(d-c) → T*(d-c) ≤ 2*b →
      q ≤ (poissonSample μ n).real (markEvent (lawTime μ) g δ n T c d j) := by
  obtain ⟨q, N, hq, h⟩ := curve_prob_unif hμ.pos hμ.hi_pos hK hb hδ hj hjb
  exact ⟨q, N, hq, h μ hμ⟩

end OracleCount.CLT
