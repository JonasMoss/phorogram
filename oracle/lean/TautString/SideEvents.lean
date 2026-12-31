module

public import TautString.Decouple
public import TautString.Majorant
public import TautString.Tube
public import Mathlib.Topology.Semicontinuity.Basic

/-! # The two sides of a point as events of a window

The events `RightUp` and `LeftUp` for the empirical distribution function on [x-h, x+h] are
measurable, and they depend only on the observations in this window. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {n : ℕ} {x h c : ℝ} {X Y : Fin n → ℝ}

theorem upCdf_step (H : SameOn (Icc (x-h) (x+h)) X Y) {y z : ℝ} (hy : y ∈ Icc (x-h) (x+h))
    (hz : z ∈ Icc (x-h) (x+h)) : upCdf X z - upCdf X y = upCdf Y z - upCdf Y y := by
  simp only [upCdf, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases H i with e | ⟨h1, h2⟩
  · rw [e]
  · have key {t : ℝ} (ht : t ∉ Icc (x-h) (x+h)) :
        (if t ≤ z then (1:ℝ) else 0) - (if t ≤ y then (1:ℝ) else 0) = 0 := by
      rcases lt_or_ge t (x-h) with h3 | h3
      · rw [ite_eq_left (h3.le.trans hz.1), ite_eq_left (h3.le.trans hy.1), sub_self]
      · have h4 : x+h < t := not_le.1 fun h4 => ht ⟨h3, h4⟩
        rw [ite_eq_right (hz.2.trans_lt h4).not_ge, ite_eq_right (hy.2.trans_lt h4).not_ge, sub_self]
    rw [key h1, key h2]

theorem side_local (H : SameOn (Icc (x-h) (x+h)) X Y) (c : ℝ) :
    (RightUp (upCdf X) x h c ↔ RightUp (upCdf Y) x h c) ∧
      (LeftUp (upCdf X) x h c ↔ LeftUp (upCdf Y) x h c) := by
  have key {X Y : Fin n → ℝ} (H : SameOn (Icc (x-h) (x+h)) X Y) :
      (RightUp (upCdf X) x h c → RightUp (upCdf Y) x h c) ∧
        (LeftUp (upCdf X) x h c → LeftUp (upCdf Y) x h c) := by
    constructor
    · rintro ⟨z, hz, h1⟩
      refine ⟨z, hz, fun y hy => ?_⟩
      have := upCdf_step H (y := y) (z := z) ⟨hy.1, by linarith [hy.2, hz.1, hz.2]⟩
        ⟨by linarith [hy.1, hy.2, hz.1], hz.2⟩
      linarith [h1 y hy]
    · rintro ⟨y, hy, h1⟩
      refine ⟨y, hy, fun z hz => ?_⟩
      have := upCdf_step H (y := y) (z := z) ⟨hy.1, by linarith [hy.2, hz.1, hz.2]⟩
        ⟨by linarith [hy.1, hy.2, hz.1], hz.2⟩
      linarith [h1 z hz]
  have H' : SameOn (Icc (x-h) (x+h)) Y X := fun i => (H i).imp Eq.symm And.symm
  exact ⟨⟨(key H).1, (key H').1⟩, ⟨(key H).2, (key H').2⟩⟩

theorem upCdf_col (z : ℝ) : Measurable fun X : Fin n → ℝ => upCdf X z := by
  unfold upCdf
  refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
  exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

theorem upCdf_usc (X : Fin n → ℝ) : UpperSemicontinuous (upCdf X) := by
  have h (i : Fin n) : UpperSemicontinuous fun x : ℝ => (if X i ≤ x then (1:ℝ) else 0)/n := by
    have := (isClosed_Ici (a := X i)).upperSemicontinuous_indicator (y := (1:ℝ)/n) (by positivity)
    convert this using 2 with x
    by_cases hx : X i ≤ x
    · rw [ite_eq_left hx, indicator_of_mem hx]
    · rw [ite_eq_right hx, indicator_of_notMem hx, zero_div]
  have e : upCdf X = fun x => ∑ i, (if X i ≤ x then (1:ℝ) else 0)/n := by
    funext x; rw [upCdf, Finset.sum_div]
  rw [e]
  exact upperSemicontinuous_sum fun i _ => h i

/-- D is dense from the right in I. -/
def RightDense (D I : Set ℝ) : Prop := ∀ z ∈ I, ∀ η > 0, ∃ z' ∈ D ∩ I, z ≤ z' ∧ z' < z + η

/-- A comparison of two parts of the line is an event of countably many points. -/
theorem beat_event {D I J : Set ℝ} (hD : D.Countable) (hI : RightDense D I) (hJ : RightDense D J)
    (hc : IsCompact J) (hne : J.Nonempty) (c : ℝ) :
    MeasurableSet {X : Fin n → ℝ | ∃ z ∈ I, ∀ y ∈ J, upCdf X y - c*y < upCdf X z - c*z} := by
  have e : {X : Fin n → ℝ | ∃ z ∈ I, ∀ y ∈ J, upCdf X y - c*y < upCdf X z - c*z} =
      ⋃ z ∈ D ∩ I, ⋃ k : ℕ, ⋂ y ∈ D ∩ J,
        {X | upCdf X y - c*y + 1/((k:ℝ)+1) ≤ upCdf X z - c*z} := by
    ext X
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
    have move (z η : ℝ) (hη : 0 < η) : ∃ δ > 0, ∀ z', z ≤ z' → z' < z + δ → |c*z' - c*z| < η := by
      refine ⟨η/(|c|+1), by positivity, fun z' h1 h2 => ?_⟩
      rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
      have h3 : (z'-z)*(|c|+1) < η := by rw [← lt_div_iff₀ (by positivity)]; linarith
      nlinarith [abs_nonneg c]
    constructor
    · rintro ⟨z, hz, h⟩
      obtain ⟨m, hm, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hc
        (f := fun y => upCdf X y + -(c*y)) (((upCdf_usc X).add
          (by fun_prop : Continuous fun y => -(c*y)).upperSemicontinuous).upperSemicontinuousOn J)
      have hg := sub_pos.2 (h m hm)
      set g := upCdf X z - c*z - (upCdf X m - c*m)
      obtain ⟨δ, hδ, hmv⟩ := move z (g/2) (by positivity)
      obtain ⟨z', hz', h1, h2⟩ := hI z hz δ hδ
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < g/2 by positivity)
      refine ⟨z', hz', k, fun y hy => ?_⟩
      have h3 := (abs_lt.1 (hmv z' h1 h2)).2
      have h4 : upCdf X y + -(c*y) ≤ upCdf X m + -(c*m) := hmax hy.2
      have h5 := upCdf_mono X h1
      simp only [g] at hk h3 ⊢; linarith
    · rintro ⟨z, hz, k, h⟩
      refine ⟨z, hz.2, fun y hy => ?_⟩
      have hk : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
      obtain ⟨δ, hδ, hmv⟩ := move y (1/((k:ℝ)+1)) hk
      obtain ⟨y', hy', h1, h2⟩ := hJ y hy δ hδ
      have h3 := (abs_lt.1 (hmv y' h1 h2)).2
      linarith [h y' hy', upCdf_mono X h1]
  rw [e]
  exact .biUnion (hD.mono inter_subset_left) fun z _ => .iUnion fun k =>
    .biInter (hD.mono inter_subset_left) fun y _ => measurableSet_le
      (((upCdf_col y).sub_const _).add_const _) ((upCdf_col z).sub_const _)

theorem side_measurable (hh : 0 < h) (c : ℝ) :
    MeasurableSet {X : Fin n → ℝ | RightUp (upCdf X) x h c} ∧
      MeasurableSet {X : Fin n → ℝ | LeftUp (upCdf X) x h c} := by
  let D : Set ℝ := range ((↑) : ℚ → ℝ) ∪ {x, x+h}
  have hD : D.Countable := (countable_range _).union (by simp)
  have q {z b η : ℝ} (hb : z < b) (hη : 0 < η) : ∃ z' ∈ D, z < z' ∧ z' < b ∧ z' < z + η := by
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (lt_min hb (lt_add_of_pos_right z hη))
    exact ⟨r, .inl ⟨r, rfl⟩, h1, h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
  have hx : x ∈ D := .inr (by simp)
  have hxh : x+h ∈ D := .inr (by simp)
  have cl {a b : ℝ} (hb : b ∈ D) : RightDense D (Icc a b) := fun z hz η hη => by
    rcases hz.2.eq_or_lt with rfl | h1
    · exact ⟨z, ⟨hb, hz⟩, le_rfl, by linarith⟩
    · obtain ⟨z', a1, a2, a3, a4⟩ := q h1 hη
      exact ⟨z', ⟨a1, hz.1.trans a2.le, a3.le⟩, a2.le, a4⟩
  refine ⟨beat_event hD (fun z hz η hη => ?_) (cl hx) isCompact_Icc ⟨x, by simp [hh.le]⟩ c,
    beat_event hD (fun z hz η hη => ?_) (cl hxh) isCompact_Icc ⟨x, by simp [hh.le]⟩ c⟩
  · rcases hz.2.eq_or_lt with rfl | h1
    · exact ⟨x+h, ⟨hxh, hz⟩, le_rfl, by linarith⟩
    · obtain ⟨z', a1, a2, a3, a4⟩ := q h1 hη
      exact ⟨z', ⟨a1, hz.1.trans a2, a3.le⟩, a2.le, a4⟩
  · obtain ⟨z', a1, a2, a3, a4⟩ := q hz.2 hη
    exact ⟨z', ⟨a1, hz.1.trans a2.le, a3⟩, a2.le, a4⟩

end OracleCount.TautString
