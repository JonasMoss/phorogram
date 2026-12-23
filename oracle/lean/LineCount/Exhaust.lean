module

public import LineCount.Levels
import Mathlib.Tactic

/-! # Windows that exhaust the line

`exists_window`: a window with good ends that contains [-r₀,r₀] up to a set where f is zero, such
that few bins meet the complement. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {f g : ℝ → ℝ} {J : Set ℝ} {a u w ε : ℝ}

/-- A good right end. -/
theorem exists_end (hc : ContinuousOn g (Ici a)) (hlim : Tendsto g atTop (𝓝 0))
    (hg0 : ∀ x, 0 ≤ g x) (hpos : ∃ x, a ≤ x ∧ 0 < g x) (r₀ : ℝ) :
    ∃ v, RightEnd g v ∧ (∃ x, a ≤ x ∧ x < v ∧ 0 < g x) ∧ (r₀ ≤ v ∨ ∀ x ≥ v, g x = 0) := by
  by_cases h : ∃ x, max r₀ a ≤ x ∧ 0 < g x
  · -- the first point where g falls to half of a positive value
    obtain ⟨r, hr, hgr⟩ := h
    have hra : a ≤ r := (le_max_right _ _).trans hr
    let A : Set ℝ := {x | r ≤ x ∧ g x ≤ g r/2}
    have hAne : A.Nonempty := by
      obtain ⟨y, hy1, hy2⟩ := ((hlim.eventually_le_const (show 0 < g r/2 by positivity)).and
        (eventually_ge_atTop r)).exists
      exact ⟨y, hy2, hy1⟩
    have hAb : BddBelow A := ⟨r, fun x hx => hx.1⟩
    have hAc : IsClosed A := by
      have h1 := (hc.mono (Ici_subset_Ici.mpr hra)).preimage_isClosed_of_isClosed isClosed_Ici
        (isClosed_Iic (a := g r/2))
      exact h1
    set v := sInf A
    have hv : v ∈ A := hAc.csInf_mem hAne hAb
    have hrv : r < v := lt_of_le_of_ne hv.1 fun h => by
      have := hv.2; rw [← h] at this; linarith
    refine ⟨v, fun d hd => ?_, ⟨r, hra, hrv, hgr⟩, .inl (((le_max_left _ _).trans hr).trans hv.1)⟩
    refine ⟨max r (v-d), ⟨le_max_right _ _, max_le hrv.le (by linarith)⟩, fun h => ?_⟩
    have hlt : max r (v-d) < v := max_lt hrv (by linarith)
    exact hlt.not_ge (csInf_le hAb ⟨le_max_left _ _, h.trans_le hv.2⟩)
  · -- the last point where g is positive
    push Not at h
    let A : Set ℝ := {x | a ≤ x ∧ 0 < g x}
    have hAb : BddAbove A := ⟨max r₀ a, fun x hx => by
      by_contra! h1
      exact (h x h1.le).not_gt hx.2⟩
    set s := sSup A
    obtain ⟨y, hy⟩ := hpos
    have hys : y ≤ s := le_csSup hAb hy
    have hzero : ∀ x > s, g x = 0 := fun x hx => by
      refine le_antisymm (not_lt.mp fun h1 => ?_) (hg0 x)
      exact hx.not_ge (le_csSup hAb ⟨(hy.1.trans hys).trans hx.le, h1⟩)
    have hs : g s = 0 := by
      have h1 : Tendsto g (𝓝[>] s) (𝓝 (g s)) :=
        ((hc s (hy.1.trans hys)).mono fun x hx => (hy.1.trans hys).trans (le_of_lt hx))
      have h2 : Tendsto g (𝓝[>] s) (𝓝 0) := tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun x hx => (hzero x hx).symm)
      exact tendsto_nhds_unique h1 h2
    have hlt : y < s := lt_of_le_of_ne hys fun h1 => by rw [h1, hs] at hy; exact hy.2.false
    refine ⟨s, fun d hd => ?_, ⟨y, hy.1, hlt, hy.2⟩, .inr fun x hx => ?_⟩
    · obtain ⟨x, hx, hxs⟩ := exists_lt_of_lt_csSup ⟨y, hy⟩ (show s-d < s by linarith)
      exact ⟨x, ⟨hxs.le, le_csSup hAb hx⟩, by rw [hs]; exact hx.2.ne'⟩
    · rcases (show s ≤ x from hx).eq_or_lt with h1 | h1
      · rw [← h1]; exact hs
      · exact hzero x h1

/-- A window with good ends that has all but a small part of the bins. -/
structure Good (J : Set ℝ) (f : ℝ → ℝ) (r₀ ε u w : ℝ) : Prop where
  mem : u ∈ J
  pos : 0 < w
  left : LeftEnd J f u
  right : RightEnd f (u+w)
  mass : 0 < ∫ x in u..u+w, f x
  cover : ∀ x, |x| ≤ r₀ → x ∉ Icc u (u+w) → f x = 0
  few : ∀ n : ℕ, MeetBound J f n (Ico u (u+w))ᶜ (ε*(n:ℝ)^(2/3:ℝ) + 2)

theorem H1On.pos_mem (h : H1On J f) : ∃ x ∈ J, 0 < f x := by
  by_contra! h1
  have h2 : ∀ x, f x = 0 := fun x => by
    by_cases hx : x ∈ J
    · exact le_antisymm (h1 x hx) (h.density.nonneg x)
    · exact h.zero x hx
  have := h.density.total
  simp [h2] at this

theorem H1On.exists_good (h : H1On J f) (ht : Tame f) (hε : 0 < ε) (r₀ : ℝ) :
    ∃ u w, Good J f r₀ ε u w := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := h.pos_mem
  obtain ⟨δ, hδ, hm⟩ := ht.moment
  obtain ⟨R, hR⟩ := ht.right
  have hlim := tendsto_tail h.density.nonneg hR hδ hm
  -- the left end
  obtain ⟨u, huJ, hul, hux, hu1, hu2⟩ : ∃ u ∈ J, LeftEnd J f u ∧ (∃ x, u < x ∧ 0 < f x) ∧
      (∀ x, |x| ≤ r₀ → x < u → f x = 0) ∧
      ∀ n : ℕ, MeetBound J f n (Iio u) (ε/2*(n:ℝ)^(2/3:ℝ) + 1) := by
    rcases h.shape with rfl | rfl
    · obtain ⟨R', hR'⟩ := ht.left
      obtain ⟨r, r1, r2⟩ := h.left_tail ht (max r₀ 0+1) (show 0 < ε/2 by positivity)
      have hr0 : 0 < r := by linarith [le_max_right r₀ 0]
      have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x =>
        (h.cont (mem_univ (x-1))).continuousAt (Ici_mem_nhds (by linarith))
      have hanti : AntitoneOn (fun x => f (-x)) (Ici (-R')) := fun x hx y hy hxy =>
        hR' (by have := mem_Ici.mp hy; simp only [mem_Iic]; linarith)
          (by have := mem_Ici.mp hx; simp only [mem_Iic]; linarith) (neg_le_neg hxy)
      obtain ⟨v, v1, ⟨y, -, hyv, hy0⟩, v3⟩ := exists_end (g := fun x => f (-x)) (a := -x₀)
        (hcont.comp continuous_neg).continuousOn
        (tendsto_tail (fun x => h.density.nonneg _) hanti hδ (by simpa using hm.comp_neg))
        (fun x => h.density.nonneg _) ⟨-x₀, le_rfl, by simpa using hfx₀⟩ r
      refine ⟨-v, mem_univ _, .inr ⟨⟨1, one_pos, mem_univ _⟩, fun d hd => ?_⟩, 
        ⟨-y, by linarith, hy0⟩, fun x hx hxv => ?_, fun n => ?_⟩
      · obtain ⟨x, hx, hne⟩ := v1 d hd
        exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, hne⟩
      · rcases v3 with v3 | v3
        · have := neg_abs_le x
          linarith [le_max_left r₀ 0]
        · have := v3 (-x) (by linarith)
          rwa [neg_neg] at this
      · rcases v3 with v3 | v3
        · exact (r2 n).mono (Iio_subset_Iio (by linarith)) le_rfl
        · refine (MeetBound.tally h.density measurableSet_Iio).mono le_rfl ?_
          rw [real_eq h.density measurableSet_Iio, setIntegral_eq_zero_of_forall_eq_zero,
            mul_zero]
          · positivity
          · intro x hx
            have := v3 (-x) (by have := mem_Iio.mp hx; linarith)
            rwa [neg_neg] at this
    · refine ⟨0, self_mem_Ici, .inl fun x hx => hx, ?_, fun x _ hx => h.zero x (by simpa using hx),
        fun n => ?_⟩
      · have h1 : Tendsto f (𝓝[>] x₀) (𝓝 (f x₀)) :=
          ((h.cont self_mem_Ici) x₀ hx₀).mono fun x hx => hx₀.trans (le_of_lt hx)
        obtain ⟨x, hx1, hx2⟩ := ((h1.eventually_const_lt hfx₀).and self_mem_nhdsWithin).exists
        exact ⟨x, lt_of_le_of_lt hx₀ hx2, hx1⟩
      · refine (MeetBound.tally h.density measurableSet_Iio).mono le_rfl ?_
        rw [real_eq h.density measurableSet_Iio, setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
          h.zero x (by simpa using hx), mul_zero]
        positivity
  -- the right end
  obtain ⟨x₁, hx₁, hfx₁⟩ := hux
  obtain ⟨r, r1, r2⟩ := h.right_tail ht (max r₀ x₁+1) (show 0 < ε/2 by positivity)
  obtain ⟨v, v1, ⟨y, hyx, hyv, hy0⟩, v3⟩ := exists_end (h.cont (h.upper hx₁.le huJ)) hlim
    h.density.nonneg ⟨x₁, le_rfl, hfx₁⟩ r
  have huy : u < y := hx₁.trans_le hyx
  have hw : 0 < v-u := by linarith
  have huv : u+(v-u) = v := by ring
  refine ⟨u, v-u, huJ, hw, hul, by rwa [huv], ?_, fun x hx hxn => ?_, fun n => ?_⟩
  · rw [huv]
    refine intervalIntegral.integral_pos (by linarith)
      ((h.cont huJ).mono fun x hx => hx.1) (fun x _ => h.density.nonneg x)
      ⟨y, ⟨huy.le, hyv.le⟩, hy0⟩
  · rw [huv] at hxn
    rcases lt_or_ge x u with h1 | h1
    · exact hu1 x hx h1
    · have h2 : v < x := by
        by_contra! h2; exact hxn ⟨h1, h2⟩
      rcases v3 with v3 | v3
      · linarith [le_abs_self x, le_max_left r₀ x₁]
      · exact v3 x h2.le
  · have h1 : MeetBound J f n (Ici v) (ε/2*(n:ℝ)^(2/3:ℝ) + 1) := by
      rcases v3 with v3 | v3
      · exact (r2 n).mono (Ici_subset_Ici.mpr v3) le_rfl
      · refine (MeetBound.tally h.density measurableSet_Ici).mono le_rfl ?_
        rw [real_eq h.density measurableSet_Ici, setIntegral_eq_zero_of_forall_eq_zero v3,
          mul_zero]
        positivity
    refine ((hu2 n).union h1).mono (fun x hx => ?_) (le_of_eq (by ring))
    rw [huv] at hx
    by_contra h2
    simp only [mem_union, mem_Iio, mem_Ici, not_or, not_lt, not_le] at h2
    exact hx ⟨h2.1, h2.2⟩

end OracleCount.LineCount
