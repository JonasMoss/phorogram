module

public import GridGeneral.BestPhi
public import Mathlib.Topology.Order.Monotone

/-! # The best number of knots at the price 1

`IsBest t r`: r > 0 minimizes t φ(r) + r. Here t is the density divided by the price of a knot.

* `exists_best`: a minimizer exists for t > 0.
* `IsBest.mono`: minimizers are monotone in t, for any choice. No convexity of φ is needed.
* `IsBest.le`: r ≤ (25/12)(t^(1/3) + t).
* `best_unbounded`: if φ > `sharpC` everywhere, minimizers tend to infinity with t.
* `bestR`: one choice of minimizers. It is monotone, so it has countably many jumps, and where it is
  continuous the minimizer is unique (`best_unique`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {t t' r r' : ℝ}

/-- r minimizes t φ + identity on (0,∞). -/
def IsBest (t r : ℝ) : Prop := 0 < r ∧ ∀ s, 0 < s → t * phi r + r ≤ t * phi s + s

theorem exists_best (ht : 0 < t) : ∃ r, IsBest t r := by
  let h (r : ℝ) : ℝ := t * phi r + r
  have h1 : 1 ≤ h 1 := by
    have := mul_nonneg ht.le (phi_nonneg one_pos); simp only [h]; linarith
  have h1' : 0 < h 1 := one_pos.trans_le h1
  let a : ℝ := min 1 (t/(12*h 1))
  have ha : 0 < a := lt_min one_pos (by positivity)
  have hab : a ≤ h 1 := (min_le_left _ _).trans h1
  have hc : ContinuousOn h (Icc a (h 1)) :=
    (continuousOn_const.mul
      (phi_cont.mono fun x (hx : x ∈ Icc a (h 1)) => ha.trans_le hx.1)).add continuousOn_id
  obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hc
  have hr1 : h r ≤ h 1 := hmin (show (1:ℝ) ∈ Icc a (h 1) from ⟨min_le_left _ _, h1⟩)
  refine ⟨r, ha.trans_le hr.1, fun s hs => ?_⟩
  by_cases hsa : a ≤ s
  · by_cases hsb : s ≤ h 1
    · exact hmin (show s ∈ Icc a (h 1) from ⟨hsa, hsb⟩)
    · have := mul_nonneg ht.le (phi_nonneg hs)
      exact hr1.trans (by linarith [not_le.1 hsb])
  · -- to the left of a the lower bound of φ is too large
    have hsa := not_le.1 hsa
    have hs1 : s < 1 := hsa.trans_le (min_le_left _ _)
    have hs2 : s < t/(12*h 1) := hsa.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at hs2
    have h2 := mul_le_mul_of_nonneg_left (phi_ge hs) ht.le
    have h3 : h 1 ≤ t * (1/(12*s^2)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      have h4 : s^2 ≤ s := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 12*h 1 by positivity)
      linarith
    exact hr1.trans (by linarith)

theorem IsBest.mono (h : IsBest t r) (h' : IsBest t' r') (ht : 0 ≤ t) (htt : t < t') : r ≤ r' := by
  have h1 := h.2 r' h'.1
  have h2 := h'.2 r h.1
  have h3 : phi r' ≤ phi r := by
    by_contra hlt
    have := mul_pos (sub_pos.2 htt) (sub_pos.2 (not_le.1 hlt))
    nlinarith
  have := mul_le_mul_of_nonneg_left h3 ht
  linarith

theorem IsBest.le (h : IsBest t r) (ht : 0 < t) : r ≤ 25/12 * (t^(1/3:ℝ) + t) := by
  have key (s : ℝ) (hs : 0 < s) : r ≤ t * (s + 1/(12*s^2)) + s := by
    have h1 := h.2 s hs
    have h2 := mul_le_mul_of_nonneg_left (phi_le hs) ht.le
    have h3 := mul_nonneg ht.le (phi_nonneg h.1)
    linarith
  have hu : 0 < t^(1/3:ℝ) := by positivity
  rcases le_total t 1 with h1 | h1
  · have h2 := key _ hu
    set u := t^(1/3:ℝ)
    have e : t = u^3 := by
      simp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
    have h3 : t * (u + 1/(12*u^2)) = t*u + u/12 := by
      nth_rw 1 [e]; rw [e]; field_simp
    have h4 : t * u ≤ u := mul_le_of_le_one_left hu.le h1
    rw [h3] at h2
    linarith
  · have h2 := key 1 one_pos
    norm_num at h2 ⊢
    linarith

/-- If no finite number of knots is as good as infinitely many, more is bought at a low price. -/
theorem best_unbounded (hC : ∀ r, 0 < r → sharpC < phi r) (M : ℝ) :
    ∃ t₀ > 0, ∀ t, t₀ ≤ t → ∀ r, IsBest t r → M < r := by
  -- on (0, M'] the function φ stays above some κ > sharpC
  obtain ⟨κ, hκ, hκM⟩ : ∃ κ, sharpC < κ ∧ ∀ r, 0 < r → r ≤ M → κ ≤ phi r := by
    let a : ℝ := min 1 (1/(12*(sharpC+1)))
    have hC0 := sharpC_nonneg
    have ha : 0 < a := lt_min one_pos (by positivity)
    have hsmall (r : ℝ) (hr : 0 < r) (hra : r < a) : sharpC + 1 ≤ phi r := by
      refine le_trans ?_ (phi_ge hr)
      have h1 : r < 1 := hra.trans_le (min_le_left _ _)
      have h2 : r < 1/(12*(sharpC+1)) := hra.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h2
      rw [le_div_iff₀ (by positivity)]
      have h4 : r^2 ≤ r := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 12*(sharpC+1) by positivity)
      linarith
    rcases (Icc a M).eq_empty_or_nonempty with he | hne
    · refine ⟨sharpC+1, by linarith, fun r hr hrM => hsmall r hr ?_⟩
      by_contra h
      have : r ∈ Icc a M := ⟨not_lt.1 h, hrM⟩
      rw [he] at this; exact this
    · obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn hne
        (phi_cont.mono fun x (hx : x ∈ Icc a M) => ha.trans_le hx.1)
      refine ⟨min (sharpC+1) (phi x), lt_min (by linarith) (hC x (ha.trans_le hx.1)),
        fun r hr hrM => ?_⟩
      rcases lt_or_ge r a with h | h
      · exact (min_le_left _ _).trans (hsmall r hr h)
      · exact (min_le_right _ _).trans (hmin (show r ∈ Icc a M from ⟨h, hrM⟩))
  obtain ⟨s, hs, hsκ⟩ := phi_near (half_pos (sub_pos.2 hκ))
  have hgap : 0 < κ - phi s := by linarith
  refine ⟨s/(κ - phi s) + 1, by positivity, fun t ht r hr => ?_⟩
  by_contra hrM
  have h1 := hr.2 s hs
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h2 := mul_le_mul_of_nonneg_left (hκM r hr.1 (not_lt.1 hrM)) ht0.le
  have h3 : s/(κ - phi s) < t := by linarith
  rw [div_lt_iff₀ hgap] at h3
  linarith [hr.1]

/-! ### A choice of minimizers -/

open scoped Classical in
/-- A minimizer for t > 0, and 0 otherwise. -/
def bestR (t : ℝ) : ℝ := if h : 0 < t then (exists_best h).choose else 0

theorem bestR_spec (ht : 0 < t) : IsBest t (bestR t) := by
  rw [bestR, dite_eq_left ht]; exact (exists_best ht).choose_spec

theorem bestR_of_nonpos (ht : t ≤ 0) : bestR t = 0 := by rw [bestR, dite_eq_right (not_lt.2 ht)]

theorem bestR_nonneg (t : ℝ) : 0 ≤ bestR t := by
  rcases lt_or_ge 0 t with h | h
  · exact (bestR_spec h).1.le
  · rw [bestR_of_nonpos h]

theorem bestR_mono : Monotone bestR := by
  intro t t' h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  rcases lt_or_ge 0 t with h0 | h0
  · exact (bestR_spec h0).mono (bestR_spec (h0.trans h)) h0.le h
  · rw [bestR_of_nonpos h0]; exact bestR_nonneg _

theorem bestR_le (ht : 0 ≤ t) : bestR t ≤ 25/12 * (t^(1/3:ℝ) + t) := by
  rcases ht.eq_or_lt with rfl | h
  · rw [bestR_of_nonpos le_rfl]; positivity
  · exact (bestR_spec h).le h

/-- The jumps of the choice. -/
def jumps : Set ℝ := {t | ¬ ContinuousAt bestR t}

theorem jumps_countable : jumps.Countable := bestR_mono.countable_not_continuousAt

/-- Away from the jumps there is only one minimizer. -/
theorem best_unique (ht : 0 < t) (hj : t ∉ jumps) (h : IsBest t r) : r = bestR t := by
  have hc : ContinuousAt bestR t := not_not.1 hj
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Ioi t))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact h.mono (bestR_spec (ht.trans hs)) ht.le hs
  · refine le_of_tendsto (hc.mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hs h0
    exact (bestR_spec h0).mono h (le_of_lt h0) hs

end OracleCount.GridGeneral
