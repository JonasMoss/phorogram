import StringBins.Edges
import TautString.Point
import Mathlib.Tactic

/-! # `PeakAt` is an event of the observations in the window -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.StringBins
open TautString

variable {n : ℕ} {x w ρ : ℝ} {X Y : Fin n → ℝ} {U V : ℝ → ℝ}

/-- Only the increments in the window matter. -/
theorem PeakAt.congr (hρ : ρ ≤ w) (h : PeakAt U x w ρ) (H : ∀ y ∈ Icc (x-w) (x+w),
    ∀ z ∈ Icc (x-w) (x+w), U z - U y = V z - V y) : PeakAt V x w ρ := by
  obtain ⟨c, z, hz, h⟩ := h
  obtain ⟨h1, h2⟩ := abs_lt.1 hz
  exact ⟨c, z, hz, fun y hy hy' => by
    linarith [h y hy hy', H y hy z ⟨by linarith, by linarith⟩]⟩

theorem peakAt_reflect (h : PeakAt U x w ρ) : PeakAt (fun y => U (1-y)) (1-x) w ρ := by
  obtain ⟨c, z, hz, h⟩ := h
  refine ⟨-c, 1-z, by rwa [show 1-z-(1-x) = -(z-x) by ring, abs_neg], fun y hy hy' => ?_⟩
  have := h (1-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (by
    rwa [show 1-y-x = -(y-(1-x)) by ring, abs_neg])
  beta_reduce; rw [sub_sub_cancel]
  linarith

/-- The upper wall of a sample is the lower wall of the reflected sample. -/
theorem peakAt_flip (hn : 0 < n) (X : Fin n → ℝ) (hρ : ρ ≤ w) :
    PeakAt (fun y => -loCdf X y) x w ρ ↔ PeakAt (upCdf fun i => 1 - X i) (1-x) w ρ := by
  have e (y : ℝ) : upCdf (fun i => 1 - X i) y = 1 - loCdf X (1-y) := lo_flip hn X y
  constructor <;> intro h
  · refine (peakAt_reflect h).congr hρ fun y _ z _ => ?_
    rw [e, e]; ring
  · have := peakAt_reflect h
    rw [sub_sub_cancel] at this
    refine this.congr hρ fun y _ z _ => ?_
    rw [e, e, sub_sub_cancel, sub_sub_cancel]; ring

theorem peakAt_measurable (hρ : 0 < ρ) (hw : ρ ≤ w) :
    MeasurableSet {X : Fin n → ℝ | PeakAt (upCdf X) x w ρ} := by
  let J := Icc (x-w) (x-ρ) ∪ Icc (x+ρ) (x+w)
  let I := Ioo (x-ρ) (x+ρ)
  have hJ : IsCompact J := isCompact_Icc.union isCompact_Icc
  have hne : J.Nonempty := ⟨x-ρ, .inl ⟨by linarith, le_rfl⟩⟩
  have mem (y : ℝ) : y ∈ J ↔ y ∈ Icc (x-w) (x+w) ∧ ρ ≤ |y-x| := by
    constructor
    · rintro (h | h)
      · exact ⟨⟨h.1, by linarith [h.2]⟩, le_abs.2 (.inr (by linarith [h.2]))⟩
      · exact ⟨⟨by linarith [h.1], h.2⟩, le_abs.2 (.inl (by linarith [h.1]))⟩
    · rintro ⟨h1, h2⟩
      rcases le_abs.1 h2 with h3 | h3
      · exact .inr ⟨by linarith, h1.2⟩
      · exact .inl ⟨h1.1, by linarith⟩
  let D : Set ℝ := range ((↑) : ℚ → ℝ) ∪ {x-ρ, x+w}
  have hD : D.Countable := (countable_range _).union (by simp)
  have q {z b η : ℝ} (hb : z < b) (hη : 0 < η) : ∃ z' ∈ D, z < z' ∧ z' < b ∧ z' < z + η := by
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (lt_min hb (lt_add_of_pos_right z hη))
    exact ⟨r, .inl ⟨r, rfl⟩, h1, h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
  have cl {a b : ℝ} (hb : b ∈ D) : RightDense D (Icc a b) := fun z hz η hη => by
    rcases hz.2.eq_or_lt with rfl | h1
    · exact ⟨z, ⟨hb, hz⟩, le_rfl, by linarith⟩
    · obtain ⟨z', a1, a2, a3, a4⟩ := q h1 hη
      exact ⟨z', ⟨a1, hz.1.trans a2.le, a3.le⟩, a2.le, a4⟩
  have dI : RightDense D I := fun z hz η hη => by
    obtain ⟨z', a1, a2, a3, a4⟩ := q hz.2 hη
    exact ⟨z', ⟨a1, hz.1.trans a2, a3⟩, a2.le, a4⟩
  have dJ : RightDense D J := fun z hz η hη => by
    rcases hz with hz | hz
    · obtain ⟨z', a, b⟩ := cl (.inr (by simp)) z hz η hη
      exact ⟨z', ⟨a.1, .inl a.2⟩, b⟩
    · obtain ⟨z', a, b⟩ := cl (.inr (by simp)) z hz η hη
      exact ⟨z', ⟨a.1, .inr a.2⟩, b⟩
  have e : {X : Fin n → ℝ | PeakAt (upCdf X) x w ρ} =
      ⋃ c : ℚ, {X | ∃ z ∈ I, ∀ y ∈ J, upCdf X y - c*y < upCdf X z - c*z} := by
    ext X
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨c, z, hz, h⟩
      obtain ⟨z1, z2⟩ := abs_lt.1 hz
      obtain ⟨m, hm, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hJ
        (f := fun y => upCdf X y + -(c*y)) (((upCdf_usc X).add
          (by fun_prop : Continuous fun y => -(c*y)).upperSemicontinuous).upperSemicontinuousOn J)
      have hg := sub_pos.2 (h m ((mem m).1 hm).1 ((mem m).1 hm).2)
      set g := upCdf X z - c*z - (upCdf X m - c*m)
      have hw0 : 0 < w := hρ.trans_le hw
      obtain ⟨c', c1, c2⟩ := exists_rat_btwn (show c < c + g/(4*w) by
        linarith [show 0 < g/(4*w) by positivity])
      refine ⟨c', z, ⟨by linarith, by linarith⟩, fun y hy => ?_⟩
      have h1 : upCdf X y + -(c*y) ≤ upCdf X m + -(c*m) := hmax hy
      have hy' := ((mem y).1 hy).1
      have h2 : (c'-c)*(z-y) ≤ (g/(4*w))*(2*w) :=
        (mul_le_mul_of_nonneg_left (by linarith [hy'.1]) (by linarith)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      have h3 : (g/(4*w))*(2*w) = g/2 := by field_simp; norm_num
      simp only [g] at hg h2 h3
      linarith
    · rintro ⟨c, z, hz, h⟩
      exact ⟨c, z, abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩, fun y hy hy' =>
        h y ((mem y).2 ⟨hy, hy'⟩)⟩
  rw [e]
  exact .iUnion fun c => beat_event hD dI dJ hJ hne c

theorem peakAt_near (hρ : 0 < ρ) (hw : ρ ≤ w) :
    Near (n := n) x w {X | PeakAt (upCdf X) x w ρ} := by
  refine ⟨peakAt_measurable hρ hw, fun X Y H => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact PeakAt.congr hw h fun y hy z hz => upCdf_step H hy hz
  · exact PeakAt.congr hw h fun y hy z hz => (upCdf_step H hy hz).symm

end OracleCount.StringBins
