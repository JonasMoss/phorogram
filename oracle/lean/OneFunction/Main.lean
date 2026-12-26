module

public import OneFunction.Between
public import OneFunction.Windows
public import Rigid.CommonKnots
public import Rigid.Unique

/-!
# All best histograms are one function

Up to a small probability all best histograms share a knot in each window of `exists_windows`, and
there are enough observations between neighbouring windows. Then `histogram_eq` applies between
neighbours.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OneFunction
open FreeCuts Rigid

variable {n : ℕ} {f f' f'' : ℝ → ℝ} {X : Fin n → ℝ} {s s' : List Knot}

/-- A place in [0,1) lies between two neighbours of a finite sequence from 0 to 1. -/
theorem exists_step (z : ℕ → ℝ) {x : ℝ} : ∀ M : ℕ, z 0 ≤ x → x < z (M + 1) →
    ∃ i ≤ M, z i ≤ x ∧ x < z (i + 1)
  | 0, h0, h1 => ⟨0, le_rfl, h0, h1⟩
  | M + 1, h0, h1 => by
    rcases le_or_gt (z (M + 1)) x with h | h
    · exact ⟨M + 1, le_rfl, h, h1⟩
    · obtain ⟨i, hi, h2⟩ := exists_step z M h0 h
      exact ⟨i, by omega, h2⟩

/-! ## The curve of the counts -/

/-- A histogram is an integrable function. -/
theorem integrable_histogram (n : ℕ) : ∀ s : List Knot, Integrable (histogram n s)
  | [] => integrable_zero _ _ _
  | [_] => integrable_zero _ _ _
  | p :: q :: s => by
    classical
    have : histogram n (p :: q :: s) =
        (Ico p.1 q.1).piecewise (fun _ => height n p q) (histogram n (q :: s)) := by
      ext x; simp only [histogram, Set.piecewise, mem_Ico]
    rw [this]
    exact Integrable.piecewise measurableSet_Ico.nullMeasurableSet (integrableOn_const (by simp))
      (integrable_histogram n (q :: s)).integrableOn

/-- The integral of a histogram between two knots is the proportion of observations there. -/
theorem integral_histogram (n : ℕ) : ∀ (s : List Knot) (p : Knot),
    (p :: s).IsChain (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) → ∀ z ∈ p :: s,
      ∫ x in p.1..z.1, histogram n (p :: s) x = ((z.2 : ℝ) - p.2) / n
  | [], p, _, z, hz => by
    obtain rfl : z = p := by simpa using hz
    simp
  | q :: s, p, h, z, hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · simp
    rw [List.isChain_cons_cons] at h
    have h1 := h.1.1
    have h2 : q.1 ≤ z.1 := by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact le_rfl
      · exact ((List.pairwise_cons.1 (Notch.chain_iff.1 h.2)).1 z hz).1.le
    have ii := integrable_histogram n (p :: q :: s)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := q.1) ii.intervalIntegrable
      ii.intervalIntegrable]
    have a : ∫ x in p.1..q.1, histogram n (p :: q :: s) x = ∫ _ in p.1..q.1, height n p q := by
      rw [intervalIntegral.integral_of_le h1.le, intervalIntegral.integral_of_le h1.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by simp [histogram, hx.1.le, hx.2]
    have b : ∫ x in q.1..z.1, histogram n (p :: q :: s) x =
        ∫ x in q.1..z.1, histogram n (q :: s) x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le h2] at hx
      simp [histogram, hx.1.not_gt]
    rw [a, b, integral_histogram n s q h.2 z hz, intervalIntegral.integral_const, smul_eq_mul,
      height]
    have := (sub_pos.2 h1).ne'
    field_simp
    rcases eq_or_ne (n : ℝ) 0 with h0 | h0
    · simp [h0]
    · field_simp; ring

/-- **The knots of one best histogram lie on the curve of the other.** If the histograms `s` and
`s'` are the same function, then the curve of counts of `s'` goes through all knots of `s`. So a
knot of `s` that is not a knot of `s'` cuts a bin of `s'` into bins of the same height. -/
theorem knot_on_curve (h : IsPartition X s)
    (e : histogram n s = histogram n s') :
    ∀ z ∈ s, (z.2 : ℝ) / n = ∫ x in (0 : ℝ)..z.1, histogram n s' x := by
  intro z hz
  rw [← e]
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.first
  simpa using (integral_histogram n t (0, 0) h.chain z hz).symm

/-! ## The theorem -/

/-- **One function with short bins.** Let `f` be at least `K`, and `ε ≤ K/1000`. Up to a small
probability all best histograms are the same function, the bins of all of them have at least the
height `K/2`, and the integral of `|f'| + |f''|` over each bin is at most `ε`. -/
theorem one_histogram_bins (hf : Smooth2 f f' f'') {K ε : ℝ} (K0 : 0 < K)
    (hK : ∀ x ∈ Icc (0 : ℝ) 1, K ≤ f x) (ε0 : 0 < ε) (hε : ε ≤ 1 / 1000 * K) :
    Small fun n => (sampleLaw f n).real {X | ¬ ((∀ s s', IsOptimal f X s → IsOptimal f X s' →
      histogram n s = histogram n s') ∧ ∀ u p q v, IsOptimal f X (u ++ p :: q :: v) →
        K / 2 ≤ height n p q ∧ ∫ x in p.1..q.1, (|f' x| + |f'' x|) ≤ ε)} := by
  obtain ⟨M, a, u, v, κ, Λ, a0, hw, hτ⟩ := exists_windows hf ε0
  have hP (n : ℕ) : IsProbabilityMeasure (sampleLaw f n) := sampleLaw_prob hf.density n
  have h1 := shared_in_windows hf M hw
  have h2 := small_count (32 / (K * a) + 4) (show 0 < (K * a) ^ 2 / 128 by positivity)
  refine (h1.add h2).of_eventually (fun n => measureReal_le_one) ?_
  filter_upwards [eventually_gt_atTop 0] with n n0
  have h3 := count_intervals hf.density n K0 a0 hK
  rw [mul_div_assoc] at h3
  have c0 : ContinuousOn f (Icc 0 1) := fun x hx => (hf.one x hx).continuousWithinAt
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add le_rfl h3))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [common_knots f hf.density c0 n] with X hA (hbad : ¬ _)
  by_contra hgood
  simp only [Set.mem_union, not_or] at hgood
  obtain ⟨⟨hX, hsh⟩, hc⟩ := And.intro (not_not.1 hgood.1) (not_not.1 hgood.2)
  choose! τ t1 t2 using hsh
  have hz := hτ τ t1
  set z := knotPlace M τ with hzdef
  have z0 : z 0 = 0 := rfl
  have zM : z (M + 1) = 1 := by simp [z, knotPlace]
  -- all best histograms have these knots
  have mem : ∀ i ≤ M + 1, ∀ s, IsOptimal f X s → (z i, below X (z i)) ∈ s := by
    rintro (_ | i) hi s hs
    · rw [z0, Rigid.below_zero hX]; exact (ends_mem hs.1).1
    · rcases Nat.lt_or_ge i M with h | h
      · have : z (i + 1) = τ i := by simp [z, knotPlace, Nat.succ_le_of_lt h]
        rw [this]; exact t2 i h s hs
      · obtain rfl : i = M := by omega
        rw [zM, Rigid.below_one hX]; exact (ends_mem hs.1).2
  have enough (i : ℕ) (hi : i ≤ M) (q0 : 0 ≤ z i) (q1 : z (i + 1) ≤ 1) :
      3 / 4 * (n * ∫ x in z i..z (i + 1), f x) ≤
        (below X (z (i + 1)) : ℝ) - (below X (z i) : ℕ) := by
    have k : (below X (z i) : ℝ) ≤ upto X (z i) := by
      exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ => le_of_lt)
    exact (hc _ _ q0 (hz i hi).1 q1).trans (sub_le_sub_left k _)
  have calm (i : ℕ) (hi : i ≤ M) (q0 : 0 ≤ z i) (q1 : z (i + 1) ≤ 1) :
      Calm f f' f'' K (z i) (z (i + 1)) :=
    ⟨K0, fun y hy => hK y ⟨q0.trans hy.1, hy.2.trans q1⟩, (hz i hi).2.trans hε⟩
  refine hbad ⟨fun s s' h h' => funext fun x => ?_, fun u p q v h => ?_⟩
  · by_cases hx : x ∈ Ico (0 : ℝ) 1
    swap
    · rw [histogram_outside s h.1.mem_Icc hx, histogram_outside s' h'.1.mem_Icc hx]
    obtain ⟨i, hi, i1, i2⟩ := exists_step z M (z0 ▸ hx.1) (zM ▸ hx.2)
    have p1 := mem i (by omega)
    have p2 := mem (i + 1) (by omega)
    have q0 := (h.1.mem_Icc _ (p1 s h)).1
    have q1 := (h.1.mem_Icc _ (p2 s h)).2
    exact histogram_eq (P := (z i, below X (z i))) (Q := (z (i + 1), below X (z (i + 1))))
      hf n0 hA h h' ⟨p1 s h, p1 s' h'⟩ ⟨p2 s h, p2 s' h'⟩ (calm i hi q0 q1)
      (enough i hi q0 q1) i1 i2
  · obtain ⟨b0, b1, b2, -⟩ := h.1.bin
    obtain ⟨i, hi, i1, i2⟩ := exists_step z M (z0 ▸ b0) (zM ▸ b1.trans_le b2)
    have p1 := mem i (by omega) _ h
    have p2 := mem (i + 1) (by omega) _ h
    have q0 := (h.1.mem_Icc _ p1).1
    have q1 := (h.1.mem_Icc _ p2).2
    obtain ⟨k1, k2⟩ := high_bin (P := (z i, below X (z i))) (Q := (z (i + 1), below X (z (i + 1))))
      hf n0 h p1 p2 (calm i hi q0 q1) (enough i hi q0 q1) i1 i2
    refine ⟨k1, le_trans ?_ (hz i hi).2⟩
    refine intervalIntegral.integral_mono_interval i1 b1.le k2
      (.of_forall fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
    exact ((hf.cont_deriv.abs.add hf.cont.abs).mono (uIcc_subset_Icc
      ⟨q0, (i1.trans_lt i2).le.trans q1⟩ ⟨q0.trans (i1.trans_lt i2).le, q1⟩)).intervalIntegrable

/-- **One function.** Let `f > 0` be twice continuously differentiable on [0,1]. Then all best
histograms are the same function, with a probability of at least `1 - C exp(-c n^(1/6))`. -/
theorem one_histogram : OneHistogram := by
  intro f f' f'' hf
  obtain ⟨K, K0, hK⟩ := hf.lower
  refine (one_histogram_bins hf K0 hK (by positivity) le_rfl).of_le fun n => ?_
  have := sampleLaw_prob hf.density n
  exact measureReal_mono fun X hX h => hX h.1

end OneFunction
