module

public import TautString.Basic
public import Mathlib.Analysis.Convex.Function

/-! # The slope at a point and two maxima

Step 4 and the switch relation in step 5 of section 5 of the note. S is concave on a window around x
and lies above U - ε, with equality at the ends of its linear piece around x. Then the slope of S
at x exceeds c iff U(z) - cz has larger values right of x than on the left (`slope_iff`). There are
no ties: the events are stated without suprema, and the equivalence is exact. `slope_iff_down` is
the version for a convex path below L + ε. `lo_flip` is the reflection of the line that exchanges
the two. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {n : ℕ} {U L S : ℝ → ℝ} {x h ε v c : ℝ}

/-- Some value of U(z) - cz right of x exceeds all values on the left. -/
def RightUp (U : ℝ → ℝ) (x h c : ℝ) : Prop :=
  ∃ z ∈ Ioc x (x+h), ∀ y ∈ Icc (x-h) x, U y - c*y < U z - c*z

/-- Some value of U(z) - cz left of x exceeds all values on the right. -/
def LeftUp (U : ℝ → ℝ) (x h c : ℝ) : Prop :=
  ∃ y ∈ Ico (x-h) x, ∀ z ∈ Icc x (x+h), U z - c*z < U y - c*y

/-- Near x the path S is concave and above U - ε. It has slope v on an interval around x, and
touches U - ε at the ends of this interval. -/
def Above (U : ℝ → ℝ) (ε x h v : ℝ) (S : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Icc (x-h) (x+h)) S ∧ (∀ z ∈ Icc (x-h) (x+h), U z - ε ≤ S z) ∧
    ∃ a ∈ Ico (x-h) x, ∃ b ∈ Ioc x (x+h), (∀ z ∈ Icc a b, S z = S x + v*(z-x)) ∧
      S a = U a - ε ∧ S b = U b - ε

/-- Near x the path S is convex and below L + ε. It has slope v on an interval around x, and
touches L + ε at the ends of this interval. -/
def Below (L : ℝ → ℝ) (ε x h v : ℝ) (S : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Icc (x-h) (x+h)) S ∧ (∀ z ∈ Icc (x-h) (x+h), S z ≤ L z + ε) ∧
    ∃ a ∈ Ico (x-h) x, ∃ b ∈ Ioc x (x+h), (∀ z ∈ Icc a b, S z = S x + v*(z-x)) ∧
      S a = L a + ε ∧ S b = L b + ε

/-- A concave function is below the line through its linear piece. -/
theorem Above.le_line (H : Above U ε x h v S) : ∀ z ∈ Icc (x-h) (x+h), S z ≤ S x + v*(z-x) := by
  obtain ⟨hS, -, a, ha, b, hb, hl, -, -⟩ := H
  intro z hz
  have hab : a ∈ Icc a b := ⟨le_rfl, (ha.2.trans hb.1).le⟩
  have hbb : b ∈ Icc a b := ⟨(ha.2.trans hb.1).le, le_rfl⟩
  have ha' : a ∈ Icc (x-h) (x+h) := ⟨ha.1, by linarith [ha.2, hb.1, hb.2]⟩
  have hb' : b ∈ Icc (x-h) (x+h) := ⟨by linarith [ha.1, ha.2, hb.1], hb.2⟩
  rcases lt_trichotomy z x with h1 | rfl | h1
  · have h2 := hS.slope_anti_adjacent hz hb' h1 hb.1
    rw [hl b hbb, div_le_div_iff₀ (by linarith [hb.1]) (by linarith)] at h2
    have h3 : 0 < b - x := by linarith [hb.1]
    refine le_of_mul_le_mul_right ?_ h3
    linarith
  · simp
  · have h2 := hS.slope_anti_adjacent ha' hz ha.2 h1
    rw [hl a hab, div_le_div_iff₀ (by linarith) (by linarith [ha.2])] at h2
    have h3 : 0 < x - a := by linarith [ha.2]
    refine le_of_mul_le_mul_right ?_ h3
    linarith

/-- **The switch relation.** The slope at x exceeds c iff the right side wins, and is less than c
iff the left side wins. -/
theorem slope_iff (H : Above U ε x h v S) :
    (c < v ↔ RightUp U x h c) ∧ (v < c ↔ LeftUp U x h c) := by
  have hle := H.le_line
  obtain ⟨-, hU, a, ha, b, hb, hl, ea, eb⟩ := H
  have hab : a ∈ Icc a b := ⟨le_rfl, (ha.2.trans hb.1).le⟩
  have hbb : b ∈ Icc a b := ⟨(ha.2.trans hb.1).le, le_rfl⟩
  have la := hl a hab
  have lb := hl b hbb
  have hxa := ha.2
  have hxb := hb.1
  have hle' (z : ℝ) (hz : z ∈ Icc (x-h) (x+h)) :
      U z - c*z ≤ S x + ε - c*x + (v-c)*(z-x) := by
    linarith [hU z hz, hle z hz]
  have ea' : U a - c*a = S x + ε - c*x + (v-c)*(a-x) := by linarith
  have eb' : U b - c*b = S x + ε - c*x + (v-c)*(b-x) := by linarith
  have hxh : x ≤ x+h := hxb.le.trans hb.2
  refine ⟨⟨fun hv => ⟨b, hb, fun y hy => ?_⟩, ?_⟩, ⟨fun hv => ⟨a, ha, fun z hz => ?_⟩, ?_⟩⟩
  · refine (hle' y ⟨hy.1, hy.2.trans hxh⟩).trans_lt ?_
    rw [eb']
    nlinarith [hy.2]
  · rintro ⟨z, hz, h1⟩
    by_contra! hv
    have h2 := h1 a ⟨ha.1, hxa.le⟩
    have h3 := hle' z ⟨by linarith [hz.1, ha.1], hz.2⟩
    rw [ea'] at h2
    nlinarith [hz.1]
  · refine (hle' z ⟨by linarith [hz.1, ha.1], hz.2⟩).trans_lt ?_
    rw [ea']
    nlinarith [hz.1]
  · rintro ⟨y, hy, h1⟩
    by_contra! hv
    have h2 := h1 b ⟨hxb.le, hb.2⟩
    have h3 := hle' y ⟨hy.1, hy.2.le.trans hxh⟩
    rw [eb'] at h2
    nlinarith [hy.2]

theorem Below.neg (H : Below L ε x h v S) :
    Above (fun z => -L z) ε x h (-v) fun z => -S z := by
  obtain ⟨hS, hU, a, ha, b, hb, hl, ea, eb⟩ := H
  refine ⟨hS.neg, fun z hz => ?_, a, ha, b, hb, fun z hz => ?_, ?_, ?_⟩
  · linarith [hU z hz]
  · linarith [hl z hz]
  · linarith [ea]
  · linarith [eb]

/-- The reflection x ↦ 1-x exchanges the two versions of the empirical distribution function. -/
theorem lo_flip (hn : 0 < n) (X : Fin n → ℝ) (y : ℝ) :
    upCdf (fun i => 1 - X i) y = 1 - loCdf X (1-y) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [upCdf, loCdf, eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib, div_eq_one_iff_eq hn']
  have h1 (i : Fin n) : ((if 1 - X i ≤ y then (1:ℝ) else 0) + if X i < 1 - y then 1 else 0) = 1 := by
    rcases lt_or_ge (X i) (1-y) with h | h
    · rw [ite_eq_right (by linarith), ite_eq_left h, zero_add]
    · rw [ite_eq_left (by linarith), ite_eq_right h.not_gt, add_zero]
  rw [Finset.sum_congr rfl fun i _ => h1 i]; simp

theorem right_flip (hn : 0 < n) (X : Fin n → ℝ) :
    RightUp (upCdf fun i => 1 - X i) (1-x) h c ↔ LeftUp (fun z => -loCdf X z) x h (-c) := by
  simp only [RightUp, LeftUp, lo_flip hn]
  constructor
  · rintro ⟨z, hz, h1⟩
    refine ⟨1-z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, fun y hy => ?_⟩
    have := h1 (1-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [sub_sub_cancel] at this
    linarith
  · rintro ⟨z, hz, h1⟩
    refine ⟨1-z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, fun y hy => ?_⟩
    have := h1 (1-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [sub_sub_cancel]
    linarith

theorem left_flip (hn : 0 < n) (X : Fin n → ℝ) :
    LeftUp (upCdf fun i => 1 - X i) (1-x) h c ↔ RightUp (fun z => -loCdf X z) x h (-c) := by
  simp only [RightUp, LeftUp, lo_flip hn]
  constructor
  · rintro ⟨z, hz, h1⟩
    refine ⟨1-z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, fun y hy => ?_⟩
    have := h1 (1-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [sub_sub_cancel] at this
    linarith
  · rintro ⟨z, hz, h1⟩
    refine ⟨1-z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, fun y hy => ?_⟩
    have := h1 (1-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [sub_sub_cancel]
    linarith

/-- The switch relation for a convex path below the upper wall, in the reflected sample. -/
theorem slope_iff_down (hn : 0 < n) {X : Fin n → ℝ} (H : Below (loCdf X) ε x h v S) :
    (c < v ↔ RightUp (upCdf fun i => 1 - X i) (1-x) h c) ∧
      (v < c ↔ LeftUp (upCdf fun i => 1 - X i) (1-x) h c) := by
  have h1 := slope_iff (c := -c) H.neg
  rw [right_flip hn, left_flip hn, ← h1.1, ← h1.2]
  exact ⟨neg_lt_neg_iff.symm, neg_lt_neg_iff.symm⟩

end OracleCount.TautString
