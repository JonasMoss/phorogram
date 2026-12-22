module

public import Count.Histogram

/-!
# Energy on finite families of increments

Intervals may touch. Using half-open intervals to add their integrals
keeps the proof independent of any choice of values at knots.
-/

open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount

/-- A family of positive-length subintervals with disjoint interiors. -/
structure DisjointIntervals {ι : Type} (l r : ℝ) (s t : ι → ℝ) : Prop where
  left : ∀ i, l ≤ s i
  lt : ∀ i, s i < t i
  right : ∀ i, t i ≤ r
  sep : Pairwise fun i j => t i ≤ s j ∨ t j ≤ s i

/-- Every finite disjoint family spends at most the stated budget. -/
structure HasEnergyOn (u : ℝ → ℝ) (l r E : ℝ) : Prop where
  nonneg : 0 ≤ E
  bound : ∀ {ι : Type} [Fintype ι] {s t : ι → ℝ}, DisjointIntervals l r s t →
    ∑ i, (u (t i) - u (s i)) ^ 2 / (t i - s i) ≤ E

variable {ι : Type} {l r E : ℝ} {s t : ι → ℝ} {u : ℝ → ℝ}

theorem DisjointIntervals.subintervals (h : DisjointIntervals l r s t)
    {p q : ι → ℝ} (hp : ∀ i, s i ≤ p i) (hpq : ∀ i, p i < q i)
    (hq : ∀ i, q i ≤ t i) : DisjointIntervals l r p q := by
  refine ⟨fun i => (h.left i).trans (hp i), hpq, fun i => (hq i).trans (h.right i), ?_⟩
  intro i j hij
  exact (h.sep hij).imp (fun h => (hq i).trans (h.trans (hp j)))
    (fun h => (hq j).trans (h.trans (hp i)))

theorem DisjointIntervals.sum_integral_le [Fintype ι] (h : DisjointIntervals l r s t)
    (hlr : l ≤ r) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume l r)
    (hg₀ : ∀ x, 0 ≤ g x) :
    (∑ i, ∫ x in s i..t i, g x) ≤ ∫ x in l..r, g x := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mp hg
  have hsub (i : ι) : Set.Ioc (s i) (t i) ⊆ Set.Ioc l r :=
    Set.Ioc_subset_Ioc (h.left i) (h.right i)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι))
      (fun i => Set.Ioc (s i) (t i)) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases h.sep hij with h | h
    · exact (not_lt_of_ge (hi.2.trans h)) hj.1
    · exact (not_lt_of_ge (hj.2.trans h)) hi.1
  rw [Finset.sum_congr rfl (fun i _ =>
    intervalIntegral.integral_of_le (f := g) (μ := volume) (h.lt i).le),
    intervalIntegral.integral_of_le hlr]
  rw [← integral_biUnion_finset Finset.univ (s := fun i => Set.Ioc (s i) (t i))
    (fun _ _ => measurableSet_Ioc) hdisj (fun i _ => hi.mono_set (hsub i))]
  apply setIntegral_mono_set hi (Filter.Eventually.of_forall hg₀)
  exact Filter.Eventually.of_forall (Set.iUnion₂_subset fun i _ => hsub i)

theorem DisjointIntervals.sum_width_le [Fintype ι] (h : DisjointIntervals l r s t)
    (hlr : l ≤ r) : (∑ i, (t i - s i)) ≤ r - l := by
  simpa [intervalIntegral.integral_const, smul_eq_mul] using
    h.sum_integral_le hlr (g := fun _ => 1) intervalIntegrable_const (fun _ => zero_le_one)

theorem HasEnergyOn.increment (hu : HasEnergyOn u l r E) {x y : ℝ}
    (hx : l ≤ x) (hxy : x < y) (hy : y ≤ r) :
    (u y - u x) ^ 2 ≤ E * (y - x) := by
  have h : DisjointIntervals l r (fun _ : Unit => x) (fun _ => y) :=
    ⟨fun _ => hx, fun _ => hxy, fun _ => hy, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  apply (div_le_iff₀ (sub_pos.mpr hxy)).mp
  simpa using hu.bound h

/-- A total variation bound, stated directly on disjoint increments. -/
theorem HasEnergyOn.variation_sq [Fintype ι] (hu : HasEnergyOn u l r E)
    (hlr : l ≤ r) (h : DisjointIntervals l r s t) :
    (∑ i, |u (t i) - u (s i)|) ^ 2 ≤ E * (r - l) := by
  have hw (i : ι) := sub_pos.mpr (h.lt i)
  refine le_trans ?_ (mul_le_mul (hu.bound h) (h.sum_width_le hlr)
    (Finset.sum_nonneg fun i _ => (hw i).le) hu.nonneg)
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    _ (fun i _ => div_nonneg (sq_nonneg _) (hw i).le) (fun i _ => (hw i).le)
  intro i _
  rw [sq_abs, div_mul_cancel₀ _ (hw i).ne']

theorem HasEnergyOn.variation [Fintype ι] (hu : HasEnergyOn u 0 1 E)
    (h : DisjointIntervals 0 1 s t) :
    ∑ i, |u (t i) - u (s i)| ≤ Real.sqrt E := by
  apply Real.le_sqrt_of_sq_le
  simpa using hu.variation_sq zero_le_one h

theorem HasEnergyOn.mono (hu : HasEnergyOn u l r E) {p q E' : ℝ}
    (hp : l ≤ p) (hq : q ≤ r) (hE : E ≤ E') : HasEnergyOn u p q E' := by
  refine ⟨hu.nonneg.trans hE, ?_⟩
  intro ι _ s t h
  have h' : DisjointIntervals l r s t :=
    ⟨fun i => hp.trans (h.left i), h.lt, fun i => (h.right i).trans hq, h.sep⟩
  exact (hu.bound h').trans hE

/-- Normalize a leaf to unit length with Brownian scaling. The centering
constant is arbitrary and may depend on the data. -/
theorem HasEnergyOn.rescale {w : ℝ} (hu : HasEnergyOn u l (l + w) E)
    (hw : 0 < w) (c : ℝ) :
    HasEnergyOn (fun x => (u (l + w * x) - c) / Real.sqrt w) 0 1 E := by
  refine ⟨hu.nonneg, ?_⟩
  intro ι _ s t h
  have h' : DisjointIntervals l (l + w) (fun i => l + w * s i) (fun i => l + w * t i) := by
    refine ⟨fun i => le_add_of_nonneg_right (mul_nonneg hw.le (h.left i)),
      fun i => add_lt_add_right (mul_lt_mul_of_pos_left (h.lt i) hw) l,
      fun i => add_le_add_right (mul_le_of_le_one_right hw.le (h.right i)) l, ?_⟩
    exact fun i j hij => (h.sep hij).imp
      (fun hij => add_le_add_right (mul_le_mul_of_nonneg_left hij hw.le) l)
      (fun hji => add_le_add_right (mul_le_mul_of_nonneg_left hji hw.le) l)
  refine le_of_eq_of_le (Finset.sum_congr rfl ?_) (hu.bound h')
  intro i _
  rw [← sub_div, sub_sub_sub_cancel_right, div_pow, Real.sq_sqrt hw.le,
    div_div, add_sub_add_left_eq_sub, mul_sub]

theorem HasEnergyOn.oscillation_sq (hu : HasEnergyOn u l r E) {x y : ℝ}
    (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc l r) :
    |u y - u x| ^ 2 ≤ E * |y - x| := by
  rw [sq_abs]
  rcases lt_trichotomy x y with h | rfl | h
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact hu.increment hx.1 h hy.2
  · simp
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h), sub_sq_comm]
    exact hu.increment hy.1 h hx.2

theorem HasEnergyOn.continuousOn (hu : HasEnergyOn u l r E) :
    ContinuousOn u (Set.Icc l r) := by
  apply Metric.continuousOn_iff.mpr
  intro x hx ε hε
  have hE : 0 < E + 1 := by linarith [hu.nonneg]
  refine ⟨ε ^ 2 / (E + 1), div_pos (sq_pos_of_pos hε) hE, ?_⟩
  intro y hy h
  rw [Real.dist_eq] at h ⊢
  have hs := hu.oscillation_sq hx hy
  have ht := (lt_div_iff₀ hE).mp h
  nlinarith [abs_nonneg (y - x)]

/-- A bisection test fails if two values on the parent differ by more than a/4.
Ordering the witnesses is harmless because the distance is symmetric. -/
def FailsTest (u : ℝ → ℝ) (l r a : ℝ) : Prop :=
  ∃ x y, l ≤ x ∧ x < y ∧ y ≤ r ∧ a / 4 < |u y - u x|

theorem HasEnergyOn.child_width (hu : HasEnergyOn u l r 1)
    {p q w a : ℝ} (ha : 0 < a) (hp : l ≤ p) (hq : q ≤ r)
    (hw : q - p ≤ 2 * w) (h : FailsTest u p q a) : a ^ 2 / 32 < w := by
  obtain ⟨x, y, hx, hxy, hy, hz⟩ := h
  have hb := hu.increment (hp.trans hx) hxy (hy.trans hq)
  have hs := pow_lt_pow_left₀ hz (by positivity) (show (2 : ℕ) ≠ 0 by decide)
  rw [sq_abs] at hs
  linarith

/-- Disjoint failed parents of width at most 2w have at most 64 Ew/a²
children altogether. This counts both children even if one is split again. -/
theorem HasEnergyOn.child_count [Fintype ι] (hu : HasEnergyOn u l r E)
    {w a : ℝ} (ha : 0 < a) (hw : 0 < w) (h : DisjointIntervals l r s t)
    (hwidth : ∀ i, t i - s i ≤ 2 * w) (hfail : ∀ i, FailsTest u (s i) (t i) a) :
    2 * (Fintype.card ι : ℝ) ≤ 64 * E * w / a ^ 2 := by
  unfold FailsTest at hfail
  choose p q hp hpq hq hdiff using hfail
  have hb := hu.bound (h.subintervals hp hpq hq)
  have hi (i : ι) :
      a ^ 2 ≤ (u (q i) - u (p i)) ^ 2 / (q i - p i) * (32 * w) := by
    have hs := pow_lt_pow_left₀ (hdiff i) (by positivity) (show (2 : ℕ) ≠ 0 by decide)
    rw [sq_abs] at hs
    have hm : q i - p i ≤ 2 * w := by linarith [hp i, hq i, hwidth i]
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr (hpq i))]
    nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg a),
      mul_le_mul_of_nonneg_right hs.le hw.le]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  rw [le_div_iff₀ (sq_pos_of_pos ha)]
  linarith [hs.trans (mul_le_mul_of_nonneg_right hb (by positivity))]

section Histogram

variable {x y T : ℝ} {g : ℝ → ℝ}

theorem restrict_interval (hg : IntervalIntegrable g volume l r)
    (hx : l ≤ x) (hxy : x ≤ y) (hy : y ≤ r) : IntervalIntegrable g volume x y := by
  apply hg.mono_set
  rw [Set.uIcc_of_le hxy, Set.uIcc_of_le (hx.trans (hxy.trans hy))]
  exact Set.Icc_subset_Icc hx hy

theorem integral_cauchy (hxy : x < y) (hg : IntervalIntegrable g volume x y)
    (hg₂ : IntervalIntegrable (fun z => g z ^ 2) volume x y) :
    (∫ z in x..y, g z) ^ 2 ≤ (y - x) * ∫ z in x..y, g z ^ 2 := by
  have hs (c : ℝ) : 0 ≤ (∫ z in x..y, g z ^ 2) -
      2 * c * (∫ z in x..y, g z) + (y - x) * c ^ 2 := by
    rw [← smul_eq_mul (y - x), ← intervalIntegral.integral_const,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hg₂ (hg.const_mul _),
      ← intervalIntegral.integral_add (hg₂.sub (hg.const_mul _)) intervalIntegrable_const]
    apply intervalIntegral.integral_nonneg_of_forall hxy.le
    intro z
    nlinarith [sq_nonneg (g z - c)]
  have hw := sub_pos.mpr hxy
  have h := hs ((∫ z in x..y, g z) / (y - x))
  field_simp at h
  nlinarith

private theorem clock_lower (hT : 0 < T) (hx : 0 ≤ x) (hxy : x < y) :
    T * ((y - x) / 2) ≤ T * cdf y - T * cdf x := by
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hT.le
  unfold cdf
  nlinarith

private theorem clock_strict (hT : 0 < T) (hx : 0 ≤ x) (hxy : x < y) :
    T * cdf x < T * cdf y :=
  sub_pos.mp (lt_of_lt_of_le (mul_pos hT (half_pos (sub_pos.mpr hxy)))
    (clock_lower hT hx hxy))

/-- The cost of a single increment in transformed time. Here g is the
realized error H - f, and n = T³. -/
theorem histogram_increment (hT : 0 < T) (hx : 0 ≤ x) (hxy : x < y)
    (hg : IntervalIntegrable g volume x y)
    (hg₂ : IntervalIntegrable (fun z => g z ^ 2) volume x y)
    (hu : u (T * cdf y) - u (T * cdf x) = T ^ 2 * ∫ z in x..y, g z) :
    (u (T * cdf y) - u (T * cdf x)) ^ 2 / (T * cdf y - T * cdf x) ≤
      2 * T ^ 3 * ∫ z in x..y, g z ^ 2 := by
  rw [hu]
  have hw := sub_pos.mpr hxy
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hT (half_pos hw))
    (clock_lower hT hx hxy)).trans ?_
  rw [div_le_iff₀ (mul_pos hT (half_pos hw))]
  convert mul_le_mul_of_nonneg_left (integral_cauchy hxy hg hg₂)
    (show 0 ≤ T ^ 4 by positivity) using 1 <;> ring

/-- Pull back arbitrary disjoint intervals through t = T F(x) on a physical
window [l,r]. The CDF is used only on the nonnegative half-line. -/
theorem DisjointIntervals.pullback (hT : 0 < T) (hl : 0 ≤ l) (hlr : l ≤ r)
    (h : DisjointIntervals (T * cdf l) (T * cdf r) s t) :
    ∃ p q : ι → ℝ, DisjointIntervals l r p q ∧
      (∀ i, T * cdf (p i) = s i) ∧ (∀ i, T * cdf (q i) = t i) := by
  have hc : Continuous (fun z => T * cdf z) := by unfold cdf; fun_prop
  have hs (i : ι) : ∃ x ∈ Set.Icc l r, T * cdf x = s i :=
    intermediate_value_Icc hlr hc.continuousOn ⟨h.left i, (h.lt i).le.trans (h.right i)⟩
  have ht (i : ι) : ∃ y ∈ Set.Icc l r, T * cdf y = t i :=
    intermediate_value_Icc hlr hc.continuousOn ⟨(h.left i).trans (h.lt i).le, h.right i⟩
  choose p hp hps using hs
  choose q hq hqt using ht
  have hle (i j : ι) (hij : t i ≤ s j) : q i ≤ p j := by
    rw [← hqt, ← hps] at hij
    exact le_of_not_gt fun h => (clock_strict hT (hl.trans (hp j).1) h).not_ge hij
  refine ⟨p, q, ⟨fun i => (hp i).1, ?_, fun i => (hq i).2, ?_⟩, hps, hqt⟩
  · intro i
    have hi := h.lt i
    rw [← hps, ← hqt] at hi
    rcases lt_trichotomy (p i) (q i) with h | h | h
    · exact h
    · rw [h] at hi
      exact (lt_irrefl _ hi).elim
    · exact (hi.not_ge (clock_strict hT (hl.trans (hq i).1) h).le).elim
  · exact fun i j hij => (h.sep hij).imp (hle i j) (hle j i)

/-- Local transfer. Additive centering of the curve has no effect on the
budget, since only its increments enter the hypothesis. -/
theorem HasEnergyOn.of_increments (hT : 0 < T) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hg : IntervalIntegrable g volume l r)
    (hg₂ : IntervalIntegrable (fun z => g z ^ 2) volume l r)
    (hu : ∀ x y, l ≤ x → x < y → y ≤ r →
      u (T * cdf y) - u (T * cdf x) = T ^ 2 * ∫ z in x..y, g z) :
    HasEnergyOn u (T * cdf l) (T * cdf r) (2 * T ^ 3 * ∫ z in l..r, g z ^ 2) := by
  constructor
  · exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg_of_forall hlr fun _ => sq_nonneg _)
  intro ι _ s t h
  obtain ⟨p, q, hpq, hps, hqt⟩ := h.pullback hT hl hlr
  have hsum := hpq.sum_integral_le hlr hg₂ (fun _ => sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← hps, ← hqt]
  exact histogram_increment hT (hl.trans (hpq.left i)) (hpq.lt i)
    (restrict_interval hg (hpq.left i) (hpq.lt i).le (hpq.right i))
    (restrict_interval hg₂ (hpq.left i) (hpq.lt i).le (hpq.right i))
    (hu _ _ (hpq.left i) (hpq.lt i) (hpq.right i))

/-- For the fitted CDF A(x) = ∫₀ˣ H, the curve T² (A - F) in time T F
has energy at most twice the sample size times the realized squared loss
on *every* physical subinterval of [0,1]. -/
theorem HasEnergyOn.of_histogram {H : ℝ → ℝ} {n : ℝ}
    (hT : 0 < T) (hn : n = T ^ 3)
    (hH : IntervalIntegrable H volume 0 1)
    (hL : IntervalIntegrable (fun z => (H z - density z) ^ 2) volume 0 1)
    (hu : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      u (T * cdf x) = T ^ 2 * ((∫ z in (0 : ℝ)..x, H z) - cdf x))
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    HasEnergyOn u (T * cdf l) (T * cdf r)
      (2 * n * ∫ z in l..r, (H z - density z) ^ 2) := by
  have hf : Continuous density := by unfold density; fun_prop
  rw [hn]
  apply HasEnergyOn.of_increments hT hl hlr
    ((restrict_interval hH hl hlr hr).sub (hf.intervalIntegrable l r))
    (restrict_interval hL hl hlr hr)
  intro x y hx hxy hy
  have hx₀ := hl.trans hx
  have hy₁ := hy.trans hr
  have h₀x := restrict_interval hH le_rfl hx₀ (hxy.le.trans hy₁)
  have hxy' := restrict_interval hH hx₀ hxy.le hy₁
  rw [hu y ⟨hx₀.trans hxy.le, hy₁⟩, hu x ⟨hx₀, hxy.le.trans hy₁⟩,
    ← intervalIntegral.integral_add_adjacent_intervals h₀x hxy',
    intervalIntegral.integral_sub hxy' (hf.intervalIntegrable x y), integral_density]
  ring

end Histogram
end OracleCount
