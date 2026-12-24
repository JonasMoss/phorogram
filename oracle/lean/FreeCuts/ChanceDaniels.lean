module

public import FreeCuts.Interface

/-!
# Daniels' theorem

For `m` independent uniform points on `[0,x]` the probability that every `[0,s]` contains at most
`s/a` of them is `1 - m a/x`. Only the lower bound is proved. The proof splits by the largest point.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

/-- The points of `(0,x)^m` for which every `[0,s]` contains at most `s/a` coordinates. -/
def lowSet (a : ℝ) (m : ℕ) (x : ℝ) : Set (Fin m → ℝ) :=
  {u | (∀ i, u i ∈ Ioo 0 x) ∧ ∀ i, a * (Finset.univ.filter fun j => u j ≤ u i).card ≤ u i}

theorem measurable_rank {Ω ι : Type*} [MeasurableSpace Ω] (S : Finset ι) {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ S, Measurable (g i)) {i : ι} (hi : i ∈ S) :
    Measurable fun w => ((S.filter fun j => g j w ≤ g i w).card : ℝ) := by
  have : (fun w => ((S.filter fun j => g j w ≤ g i w).card : ℝ)) =
      fun w => ∑ j ∈ S, if g j w ≤ g i w then (1 : ℝ) else 0 := by
    funext w; simp
  rw [this]
  exact Finset.measurable_fun_sum _ fun j hj =>
    Measurable.ite (measurableSet_le (hg j hj) (hg i hi)) measurable_const measurable_const

/-- Pairs of a largest point, greater than `b`, and the other `m` points, which lie in `lowSet`. -/
def topSet (a b : ℝ) (m : ℕ) (x : ℝ) : Set (ℝ × (Fin m → ℝ)) :=
  {q | q.1 ∈ Ioo b x ∧ q.2 ∈ lowSet a m q.1}

theorem measurableSet_topSet (a b : ℝ) (m : ℕ) (x : ℝ) : MeasurableSet (topSet a b m x) := by
  have h (i : Fin m) : Measurable fun q : ℝ × (Fin m → ℝ) => q.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have h1 : topSet a b m x = {q | q.1 ∈ Ioo b x} ∩ ((⋂ i, {q | 0 < q.2 i} ∩ {q | q.2 i < q.1}) ∩
      ⋂ i, {q | a * (Finset.univ.filter fun j => q.2 j ≤ q.2 i).card ≤ q.2 i}) := by
    ext q; simp [topSet, lowSet]
  rw [h1]
  refine (measurable_fst measurableSet_Ioo).inter
    (.inter (.iInter fun i => ?_) (.iInter fun i => ?_))
  · exact (measurableSet_lt measurable_const (h i)).inter (measurableSet_lt (h i) measurable_fst)
  · exact measurableSet_le
      ((measurable_rank _ (fun i _ => h i) (Finset.mem_univ i)).const_mul a) (h i)

theorem volume_topSet_ge {a b x : ℝ} {m : ℕ} (ha : 0 ≤ a) (hb : b = (m + 1) * a) (hx : b < x)
    (ih : ∀ t, 0 ≤ t → ENNReal.ofReal (t ^ m - m * a * t ^ (m - 1)) ≤ volume (lowSet a m t)) :
    ENNReal.ofReal ((x ^ (m + 1) - (m + 1) * a * x ^ m) / (m + 1)) ≤ volume (topSet a b m x) := by
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => (t ^ (m + 1) - (m + 1) * a * t ^ m) / (m + 1))
      (t ^ m - m * a * t ^ (m - 1)) t := by
    have h1 := (((hasDerivAt_pow (m + 1) t).sub ((hasDerivAt_pow m t).const_mul
      ((m + 1) * a))).div_const (m + 1 : ℝ))
    convert h1 using 1
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp
  have hc : Continuous fun t : ℝ => t ^ m - m * a * t ^ (m - 1) := by fun_prop
  have hi : ∫ t in b..x, (t ^ m - m * a * t ^ (m - 1)) =
      (x ^ (m + 1) - (m + 1) * a * x ^ m) / (m + 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _)]
    have : b ^ (m + 1) - (m + 1) * a * b ^ m = 0 := by rw [pow_succ, ← hb]; ring
    rw [this]; ring
  rw [← hi, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_topSet a b m x),
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun t => ?_
    by_cases ht : t ∈ Ioo b x
    · rw [indicator_of_mem ht]
      refine (ih t (hb0.trans ht.1.le)).trans (measure_mono fun w hw => ⟨ht, hw⟩)
    · rw [indicator_of_notMem ht]; exact zero_le
  · exact (hc.integrableOn_Icc (a := b) (b := x)).mono_set Ioo_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht => ?_)
    have h0 : 0 ≤ t := hb0.trans ht.1.le
    rcases m with _ | m
    · simp
    · have : ((m + 1 : ℕ) : ℝ) * a ≤ t := by
        refine le_trans ?_ ht.1.le
        rw [hb]; push_cast; nlinarith
      have h2 : 0 ≤ t ^ m := by positivity
      simp only [Nat.add_sub_cancel, Pi.zero_apply, pow_succ]
      nlinarith

theorem insertNth_mem_lowSet {a b x : ℝ} {m : ℕ} (hb : b = (m + 1) * a) (ha : 0 ≤ a)
    (p : Fin (m + 1)) {u : Fin (m + 1) → ℝ} (hu : (u p, p.removeNth u) ∈ topSet a b m x) :
    u ∈ lowSet a (m + 1) x := by
  obtain ⟨h1, h2, h3⟩ := hu
  simp only [Fin.removeNth] at h1 h2 h3
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  constructor
  · intro i
    rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j, rfl⟩
    · exact ⟨hb0.trans_lt h1.1, h1.2⟩
    · exact ⟨(h2 j).1, (h2 j).2.trans h1.2⟩
  · intro i
    rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j, rfl⟩
    · refine le_trans ?_ h1.1.le
      have : ((Finset.univ.filter fun j => u j ≤ u i).card : ℝ) ≤ m + 1 := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      rw [hb]; nlinarith
    · refine le_trans (le_of_eq ?_) (h3 j)
      congr 2
      have : (Finset.univ.filter fun k => u k ≤ u (p.succAbove j)) =
          (Finset.univ.filter fun k => u (p.succAbove k) ≤ u (p.succAbove j)).map
            p.succAboveEmb := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.coe_succAboveEmb]
        constructor
        · intro hk
          rcases Fin.eq_self_or_eq_succAbove p k with rfl | ⟨l, rfl⟩
          · exact absurd hk (h2 j).2.not_ge
          · exact ⟨l, hk, rfl⟩
        · rintro ⟨l, hl, rfl⟩; exact hl
      rw [this, Finset.card_map]; congr!

/-- **Daniels' theorem**, lower bound, as a volume. -/
theorem volume_lowSet_ge {a : ℝ} (ha : 0 ≤ a) (m : ℕ) : ∀ x : ℝ, 0 ≤ x →
    ENNReal.ofReal (x ^ m - m * a * x ^ (m - 1)) ≤ volume (lowSet a m x) := by
  induction m with
  | zero =>
    intro x _
    have : lowSet a 0 x = univ := by ext u; simp [lowSet]
    rw [this]; simp [volume_pi]
  | succ m ih =>
    intro x hx
    set b : ℝ := (m + 1) * a with hb
    rcases le_or_gt x b with h | h
    · refine (ENNReal.ofReal_of_nonpos ?_).trans_le (zero_le)
      have : 0 ≤ x ^ m := by positivity
      simp only [Nat.add_sub_cancel, pow_succ]; push_cast
      nlinarith
    · let B (p : Fin (m + 1)) : Set (Fin (m + 1) → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) p ⁻¹' topSet a b m x
      have hB (p) : volume (B p) = volume (topSet a b m x) :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) p).measure_preimage
          (measurableSet_topSet a b m x).nullMeasurableSet
      have hm (p u) (hu : u ∈ B p) : (u p, p.removeNth u) ∈ topSet a b m x := hu
      have hd : Pairwise (Function.onFun Disjoint B) := by
        intro p q hpq
        refine disjoint_left.mpr fun u hp hq => ?_
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hpq
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hpq.symm
        have h1 := ((hm p u hp).2.1 k).2
        have h2 := ((hm q u hq).2.1 j).2
        simp only [Fin.removeNth, hj, hk] at h1 h2
        exact lt_asymm h1 h2
      calc _ = ((m + 1 : ℕ) : ENNReal) *
            ENNReal.ofReal ((x ^ (m + 1) - (m + 1) * a * x ^ m) / (m + 1)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have : (m : ℝ) + 1 ≠ 0 := by positivity
            push_cast; field_simp
        _ ≤ ((m + 1 : ℕ) : ENNReal) * volume (topSet a b m x) := by
            gcongr; exact volume_topSet_ge ha hb h ih
        _ = ∑ p, volume (B p) := by simp [hB]
        _ = volume (⋃ p, B p) := by
            rw [measure_iUnion hd fun p =>
              (MeasurableEquiv.measurable _) (measurableSet_topSet a b m x), tsum_fintype]
        _ ≤ _ := measure_mono (iUnion_subset fun p u hu =>
            insertNth_mem_lowSet hb ha p (hm p u hu))

/-- The case `a = 4x/(5m)`: with probability at least `1/5` no interval `[0,s]` contains more than
`5/4` times the expected number of points. -/
theorem volume_five_fourths {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (x ^ m / 5) ≤ volume {u : Fin m → ℝ | (∀ i, u i ∈ Ioo 0 x) ∧
      ∀ i, 4 * x * (Finset.univ.filter fun j => u j ≤ u i).card ≤ 5 * m * u i} := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    ((volume_lowSet_ge (a := 4 * x / (5 * m)) (by positivity) m x hx).trans (measure_mono ?_))
  · rcases m with _ | m
    · norm_num
    · have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp; apply le_of_eq; ring
  · rintro u ⟨h1, h2⟩
    refine ⟨h1, fun i => ?_⟩
    have hm : (0 : ℝ) < m := by exact_mod_cast i.pos
    have := h2 i
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    linarith

end FreeCuts
