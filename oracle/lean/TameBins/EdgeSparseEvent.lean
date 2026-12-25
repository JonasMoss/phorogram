module

public import TameBins.EdgeInterface
public import CountClt.NormalWindows
public import TameBins.NearBasic
import Mathlib.Tactic

/-!
# The event for a sparse block

The guards of a block `[c,d]`: no interval `[a,c)` or `(d,r]` with `a`, `r` in `J` has more than `ρ` times
its mass plus `B` observations. They are events of the data in `J` beyond the block, and by `LineBound`
they fail with a small probability (`guardL_le`, `guardR_le`). If a guard holds on `[l,r]` with a
smaller `ρ`, it fails on all of `I` with a probability that is exponentially small in the mass between
the block and the ends `l`, `r` (`farL_le`, `farR_le`). `one_prob`: the block has exactly one
observation, in a given part, with a fixed probability.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge.Sparse
open OracleCount (Batch poissonSample countIn)
open OracleCount.CLT (countField countIn_field countField_mono countField_le countIn_mono field_indep)
open OracleCount.AlmostSure (countIn_union)

variable {f : ℝ → ℝ} {n : ℕ} {I J : Set ℝ} {w : Batch} {a b c d l r ρ ρ' B x y : ℝ}

theorem cont (hf : Density f) (n : ℕ) : Continuous (mass f n) :=
  (intervalIntegral.continuous_primitive (fun _ _ => hf.integrable.intervalIntegrable) 0).const_mul _

/-- Few observations in all intervals that end at `c`. -/
def GuardL (f : ℝ → ℝ) (n : ℕ) (J : Set ℝ) (c ρ B : ℝ) (w : Batch) : Prop :=
  ∀ a ∈ J, a ≤ c → (countIn (Ico a c) w : ℝ) ≤ ρ * (mass f n c - mass f n a) + B

/-- Few observations in all intervals that start at `d`. -/
def GuardR (f : ℝ → ℝ) (n : ℕ) (J : Set ℝ) (d ρ B : ℝ) (w : Batch) : Prop :=
  ∀ r ∈ J, d ≤ r → (countIn (Ioc d r) w : ℝ) ≤ ρ * (mass f n r - mass f n d) + B

/-! ## Events of the data in `J` -/

theorem count_le_meas {S : Set ℝ} (hS : MeasurableSet S) (h : S ⊆ J) (M : ℝ) :
    MeasurableSet[countField J] {w | (countIn S w : ℝ) ≤ M} := by
  have h2 : MeasurableSet {k : ℕ | (k : ℝ) ≤ M} := .of_discrete
  exact countIn_field hS h h2

theorem guardL_meas (hf : Density f) (hJ : J.OrdConnected) (hc : c ∈ J) :
    MeasurableSet[countField (J ∩ Iio c)] {w | GuardL f n J c ρ B w} := by
  set T : Set ℝ := {a ∈ J | a ≤ c ∧ a ∈ range ((↑) : ℚ → ℝ) ∪ {x | IsLeast J x}}
  have hT : T.Countable := by
    have h1 : {x | IsLeast J x}.Countable := (show {x | IsLeast J x}.Subsingleton from
      fun x hx y hy => hx.unique hy).countable
    exact ((countable_range _).union h1).mono fun t ht => ht.2.2
  have e : {w | GuardL f n J c ρ B w} = ⋂ a ∈ T,
      {w | (countIn (Ico a c) w : ℝ) ≤ ρ * (mass f n c - mass f n a) + B} := by
    ext w
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun H a ha => H a ha.1 ha.2.1, fun H a ha hac => ?_⟩
    by_cases haT : IsLeast J a
    · exact H a ⟨ha, hac, .inr haT⟩
    obtain ⟨a', ha', haa⟩ : ∃ a' ∈ J, a' < a := by
      by_contra! k; exact haT ⟨ha, fun x hx => k x hx⟩
    by_contra! hlt
    have h1 : ∀ᶠ q in 𝓝[<] a, ρ * (mass f n c - mass f n q) + B < countIn (Ico a c) w :=
      ((((cont hf n).tendsto a).const_sub _).const_mul ρ |>.add_const B
        |>.eventually_lt_const hlt).filter_mono nhdsWithin_le_nhds
    obtain ⟨u, hu, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (h1.and (Ioo_mem_nhdsLT haa))
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show u < a from hu)
    obtain ⟨h2, h3⟩ := hs ⟨q1, q2⟩
    have h4 := H q ⟨hJ.out ha' ha ⟨h3.1.le, h3.2.le⟩, q2.le.trans hac, .inl ⟨q, rfl⟩⟩
    have h5 : (countIn (Ico a c) w : ℝ) ≤ countIn (Ico (q : ℝ) c) w := by
      exact_mod_cast countIn_mono (Ico_subset_Ico_left q2.le) w
    linarith
  rw [e]
  refine @MeasurableSet.biInter _ _ (countField (J ∩ Iio c)) _ _ hT fun a ha => ?_
  exact count_le_meas measurableSet_Ico
    (show Ico a c ⊆ J ∩ Iio c from fun x hx => ⟨hJ.out ha.1 hc (Ico_subset_Icc_self hx), hx.2⟩) _

theorem guardR_meas (hf : Density f) (hJ : J.OrdConnected) (hd : d ∈ J) :
    MeasurableSet[countField (J ∩ Ioi d)] {w | GuardR f n J d ρ B w} := by
  set T : Set ℝ := {a ∈ J | d ≤ a ∧ a ∈ range ((↑) : ℚ → ℝ) ∪ {x | IsGreatest J x}}
  have hT : T.Countable := by
    have h1 : {x | IsGreatest J x}.Countable := (show {x | IsGreatest J x}.Subsingleton from
      fun x hx y hy => hx.unique hy).countable
    exact ((countable_range _).union h1).mono fun t ht => ht.2.2
  have e : {w | GuardR f n J d ρ B w} = ⋂ a ∈ T,
      {w | (countIn (Ioc d a) w : ℝ) ≤ ρ * (mass f n a - mass f n d) + B} := by
    ext w
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun H a ha => H a ha.1 ha.2.1, fun H a ha hac => ?_⟩
    by_cases haT : IsGreatest J a
    · exact H a ⟨ha, hac, .inr haT⟩
    obtain ⟨a', ha', haa⟩ : ∃ a' ∈ J, a < a' := by
      by_contra! k; exact haT ⟨ha, fun x hx => k x hx⟩
    by_contra! hlt
    have h1 : ∀ᶠ q in 𝓝[>] a, ρ * (mass f n q - mass f n d) + B < countIn (Ioc d a) w :=
      ((((cont hf n).tendsto a).sub_const _).const_mul ρ |>.add_const B
        |>.eventually_lt_const hlt).filter_mono nhdsWithin_le_nhds
    obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (h1.and (Ioo_mem_nhdsGT haa))
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show a < u from hu)
    obtain ⟨h2, h3⟩ := hs ⟨q1, q2⟩
    have h4 := H q ⟨hJ.out ha ha' ⟨h3.1.le, h3.2.le⟩, hac.trans q1.le, .inl ⟨q, rfl⟩⟩
    have h5 : (countIn (Ioc d a) w : ℝ) ≤ countIn (Ioc d (q : ℝ)) w := by
      exact_mod_cast countIn_mono (Ioc_subset_Ioc_right q1.le) w
    linarith
  rw [e]
  refine @MeasurableSet.biInter _ _ (countField (J ∩ Ioi d)) _ _ hT fun a ha => ?_
  exact count_le_meas measurableSet_Ioc
    (show Ioc d a ⊆ J ∩ Ioi d from fun x hx => ⟨hJ.out hd ha.1 (Ioc_subset_Icc_self hx), hx.1⟩) _

/-! ## The guards hold often -/

/-- A little beyond `r` there is room, as the mass is continuous. -/
theorem exists_beyond (hf : Density f) {N : ℝ} (h : ρ * (mass f n x - mass f n d) + B < N) :
    ∃ y, x < y ∧ ρ * (mass f n y - mass f n d) + B < N := by
  have h1 : ∀ᶠ q in 𝓝[>] x, ρ * (mass f n q - mass f n d) + B < N :=
    ((((cont hf n).tendsto x).sub_const _).const_mul ρ |>.add_const B
      |>.eventually_lt_const h).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨y, h3, h2⟩

theorem guardL_le (hB : LineBound) (hf : Density f) (h0 : 0 ≤ B) (h1 : 1 < ρ) (h2 : ρ ≤ 2) :
    poissonSample (law f) n {w | ¬GuardL f n J c ρ B w} ≤
      ENNReal.ofReal (2 * Real.exp (-((ρ - 1) * B))) := by
  refine (measure_mono fun w hw => ?_).trans
    (hB f n c B (ρ - 1) hf h0 (by linarith) (by linarith)).2
  simp only [GuardL, mem_ofPred_eq] at hw; push Not at hw
  obtain ⟨a, -, hac, h⟩ := hw
  exact ⟨a, hac, le_trans (by linarith) (le_abs_self _)⟩

theorem guardR_le (hB : LineBound) (hf : Density f) (h0 : 0 ≤ B) (h1 : 1 < ρ) (h2 : ρ ≤ 2) :
    poissonSample (law f) n {w | ¬GuardR f n J d ρ B w} ≤
      ENNReal.ofReal (2 * Real.exp (-((ρ - 1) * B))) := by
  refine (measure_mono fun w hw => ?_).trans
    (hB f n d B (ρ - 1) hf h0 (by linarith) (by linarith)).1
  simp only [GuardR, mem_ofPred_eq] at hw; push Not at hw
  obtain ⟨r, -, hdr, h⟩ := hw
  obtain ⟨y, hy, h3⟩ := exists_beyond hf h
  refine ⟨y, hdr.trans hy.le, le_trans ?_ (le_abs_self _)⟩
  have h4 : (countIn (Ioc d r) w : ℝ) ≤ countIn (Ico d y) w := by
    exact_mod_cast countIn_mono
      (show Ioc d r ⊆ Ico d y from fun x hx => ⟨hx.1.le, hx.2.trans_lt hy⟩) w
  linarith

/-- The guard on `[l,c)` with `5/4` gives that on all of `I` with `3/2`, up to a small probability. -/
theorem farL_le (hB : LineBound) (hf : Density f) (hlJ : ∀ a ∈ I, l ≤ a → a ≤ c → a ∈ J)
    (hl : l ∈ J) (hlc : l ≤ c) :
    poissonSample (law f) n {w | GuardL f n J c (5 / 4) B w ∧ ¬GuardL f n I c (3 / 2) B w} ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / 8 * (mass f n c - mass f n l)))) := by
  have hm := mass_mono hf n
  have h3 := hm hlc
  refine (measure_mono fun w hw => ?_).trans ((hB f n l ((mass f n c - mass f n l) / 4) (1 / 2) hf
    (by linarith) (by norm_num) (by norm_num)).2.trans_eq (by congr 4; ring))
  obtain ⟨g, hw⟩ := hw
  simp only [GuardL] at hw; push Not at hw
  obtain ⟨a, haI, hac, h⟩ := hw
  have h4 := hm hac
  have hal : a < l := by
    by_contra! k
    have := g a (hlJ a haI k hac) hac
    linarith
  have h5 := g l hl hlc
  have h6 : (countIn (Ico a c) w : ℝ) = countIn (Ico a l) w + countIn (Ico l c) w := by
    have h7 : Disjoint (Ico a l) (Ico l c) := disjoint_left.2 fun x hx hy => hy.1.not_gt hx.2
    rw [← Ico_union_Ico_eq_Ico hal.le hlc, countIn_union h7]
    push_cast; rfl
  exact ⟨a, hal.le, le_trans (by linarith) (le_abs_self _)⟩

theorem farR_le (hB : LineBound) (hf : Density f) (hrJ : ∀ a ∈ I, a ≤ r → d ≤ a → a ∈ J)
    (hr : r ∈ J) (hdr : d ≤ r) :
    poissonSample (law f) n {w | GuardR f n J d (3 / 2) B w ∧ ¬GuardR f n I d 2 B w} ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / 8 * (mass f n r - mass f n d)))) := by
  have hm := mass_mono hf n
  have h3 := hm hdr
  refine (measure_mono fun w hw => ?_).trans ((hB f n r ((mass f n r - mass f n d) / 2) 1 hf
    (by linarith) (by norm_num) (by norm_num)).1.trans (ENNReal.ofReal_le_ofReal (by
      gcongr 2 * Real.exp (-?_); linarith)))
  obtain ⟨g, hw⟩ := hw
  simp only [GuardR] at hw; push Not at hw
  obtain ⟨a, haI, hda, h⟩ := hw
  have h4 := hm hda
  have hal : r < a := by
    by_contra! k
    have := g a (hrJ a haI k hda) hda
    linarith
  have h5 := g r hr hdr
  obtain ⟨y, hy, h7⟩ := exists_beyond hf h
  have h6 : (countIn (Ioc d a) w : ℝ) ≤ countIn (Ioc d r) w + countIn (Ico r y) w := by
    have h8 : countIn (Ioc d a) w ≤ countIn (Ioc d r ∪ Ioo r y) w := countIn_mono (fun x hx => by
      rcases le_or_gt x r with k | k
      · exact .inl ⟨hx.1, k⟩
      · exact .inr ⟨k, hx.2.trans_lt hy⟩) w
    have h10 : Disjoint (Ioc d r) (Ioo r y) := disjoint_left.2 fun x hx hy => hy.1.not_ge hx.2
    rw [countIn_union h10] at h8
    have h9 : countIn (Ioo r y) w ≤ countIn (Ico r y) w := countIn_mono Ioo_subset_Ico_self w
    exact_mod_cast h8.trans (by omega)
  exact ⟨y, hal.le.trans hy.le, le_trans (by linarith) (le_abs_self _)⟩

/-! ## One observation in the block -/

theorem mass_Ico (hf : Density f) (n : ℕ) (h : a ≤ b) :
    n * (law f).real (Ico a b) = mass f n b - mass f n a := by
  have h1 : (law f).real (Ico a b) = ∫ t in Ico a b, f t := hf.real_eq measurableSet_Ico
  rw [mass_sub hf, h1, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le h]

theorem mass_Icc (hf : Density f) (n : ℕ) (h : a ≤ b) :
    n * (law f).real (Icc a b) = mass f n b - mass f n a := by
  have h1 : (law f).real (Icc a b) = ∫ t in Icc a b, f t := hf.real_eq measurableSet_Icc
  rw [mass_sub hf, h1, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le h]

theorem count_prob [IsProbabilityMeasure (law f)] {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) :
    (poissonSample (law f) n).real {w | countIn S w = k} =
      Real.exp (-(n * (law f).real S)) * (n * (law f).real S) ^ k / k.factorial := by
  have h := OracleCount.countIn_law (law f) n hS
  have h1 : {w | countIn S w = k} = countIn S ⁻¹' {k} := rfl
  rw [h1, ← map_measureReal_apply (OracleCount.measurable_countIn hS) (measurableSet_singleton k), h,
    ProbabilityTheory.poissonMeasure_real_singleton]
  have e : ((n * ((law f) S).toNNReal : ℝ≥0) : ℝ) = n * (law f).real S := by push_cast; rfl
  rw [e]

/-- Exactly one observation, and it is in `[a,b)`. -/
def One (a b c d : ℝ) (w : Batch) : Prop :=
  countIn (Ico c a) w = 0 ∧ countIn (Ico a b) w = 1 ∧ countIn (Icc b d) w = 0

theorem count_eq_meas {S : Set ℝ} (hS : MeasurableSet S) (h : S ⊆ J) (k : ℕ) :
    MeasurableSet[countField J] {w | countIn S w = k} := countIn_field hS h (measurableSet_singleton k)

theorem one_meas (h1 : c ≤ a) (h2 : a ≤ b) (h3 : b ≤ d) :
    MeasurableSet[countField (Icc c d)] {w | One a b c d w} := by
  have m1 := count_eq_meas (J := Icc c d) (measurableSet_Ico (a := c) (b := a))
    (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) 0
  have m2 := count_eq_meas (J := Icc c d) (measurableSet_Ico (a := a) (b := b))
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) 1
  have m3 := count_eq_meas (J := Icc c d) (measurableSet_Icc (a := b) (b := d))
    (fun x hx => ⟨by linarith [hx.1], hx.2⟩) 0
  exact @MeasurableSet.inter _ (countField (Icc c d)) _ _ m1
    (@MeasurableSet.inter _ (countField (Icc c d)) _ _ m2 m3)

theorem inter_prob [IsProbabilityMeasure (law f)] {U W : Set ℝ} (hd : Disjoint U W) {E F : Set Batch}
    (hE : MeasurableSet[countField U] E) (hF : MeasurableSet[countField W] F) :
    (poissonSample (law f) n).real (E ∩ F) =
      (poissonSample (law f) n).real E * (poissonSample (law f) n).real F := by
  simp only [measureReal_def]
  rw [((Indep_iff _ _ _).mp (field_indep (law f) n hd)) E F hE hF, ENNReal.toReal_mul]

theorem one_prob [IsProbabilityMeasure (law f)] (hf : Density f) (h1 : c ≤ a) (h2 : a ≤ b)
    (h3 : b ≤ d) (h : mass f n b - mass f n a = 1) :
    (poissonSample (law f) n).real {w | One a b c d w} =
      Real.exp (-(mass f n d - mass f n c)) := by
  have m1 := count_eq_meas (J := Ico c a) (measurableSet_Ico (a := c) (b := a)) subset_rfl 0
  have m2 := count_eq_meas (J := Ico a d ∪ {d}) (measurableSet_Ico (a := a) (b := b))
    (fun x hx => .inl ⟨hx.1, by linarith [hx.2]⟩) 1
  have m2' := count_eq_meas (J := Ico a b) (measurableSet_Ico (a := a) (b := b)) subset_rfl 1
  have m3 := count_eq_meas (J := Ico a d ∪ {d}) (measurableSet_Icc (a := b) (b := d))
    (fun x hx => by
      rcases hx.2.eq_or_lt with k | k
      · exact .inr k
      · exact .inl ⟨h2.trans hx.1, k⟩) 0
  have m3' := count_eq_meas (J := Icc b d) (measurableSet_Icc (a := b) (b := d)) subset_rfl 0
  have e : {w | One a b c d w} = {w | countIn (Ico c a) w = 0} ∩
      ({w | countIn (Ico a b) w = 1} ∩ {w | countIn (Icc b d) w = 0}) := rfl
  have d1 : Disjoint (Ico c a) (Ico a d ∪ {d}) := disjoint_left.2 fun x hx hy => by
    rcases hy with hy | hy
    · exact hy.1.not_gt hx.2
    · rw [mem_singleton_iff] at hy; linarith [hx.2]
  have d2 : Disjoint (Ico a b) (Icc b d) := disjoint_left.2 fun x hx hy => hy.1.not_gt hx.2
  rw [e, inter_prob d1 m1
      (@MeasurableSet.inter _ (countField (Ico a d ∪ {d})) _ _ m2 m3),
    inter_prob d2 m2' m3', count_prob measurableSet_Ico,
    count_prob measurableSet_Ico, count_prob measurableSet_Icc, mass_Ico hf n h1, mass_Ico hf n h2,
    mass_Icc hf n h3, h]
  simp only [pow_zero, pow_one, mul_one, Nat.factorial, Nat.cast_one, div_one]
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith

end TameBins.Edge.Sparse
