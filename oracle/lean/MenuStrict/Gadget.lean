module

public import MenuStrict.Trees
import Mathlib.Tactic

/-! # A partition that S cannot make

M and m are the largest and the smallest fraction of S, and p is not in S. The node [x0,x4] is cut
at M, the right part at m, and the left child of that at p. This gives the knots x1 < x2 < x3. If a
tree with fractions in S on a node around [x0,x4] has all its knots there near x1, x2 or x3, it has
none near x2 or none near x3 (`miss`). -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.MenuStrict
open HaarRisk CountGap

variable {S' : Finset ℝ}

/-- The five points, and a distance e that is small against all gaps between them. -/
structure Pts (S : Finset ℝ) (e : ℝ) (x0 x1 x2 x3 x4 : ℝ) : Prop where
  pos : 0 < e
  h01 : x0 + 4*e < x1
  h12 : x1 + 4*e < x2
  h23 : x2 + 4*e < x3
  h34 : x3 + 4*e < x4
  /-- a cut of [x2,x4] is beyond x3 -/
  right : ∀ s ∈ S, x3 + 4*e < x2 + s*(x4-x2)
  /-- a cut of [x0,x3] is before x2 -/
  left : ∀ s ∈ S, x0 + s*(x3-x0) + 4*e < x2
  /-- a cut of [x1,x3] is not at x2 -/
  mid : ∀ s ∈ S, 4*e < |x1 + s*(x3-x1) - x2|
  /-- a cut of [x1,x3] is not at x3 -/
  top : ∀ s ∈ S, x1 + s*(x3-x1) + 4*e < x3

/-- A knot at a point where the path is high. -/
def Bad (e x0 x1 x2 x3 x4 t : ℝ) : Prop :=
  x0 + e ≤ t ∧ t ≤ x4 - e ∧ e ≤ |t-x1| ∧ e ≤ |t-x2| ∧ e ≤ |t-x3|

/-- All fractions are in S. -/
def inMenu (S : Finset ℝ) : ℝ → ℝ → ℝ → Prop := fun s _ _ => s ∈ S

variable {S : Finset ℝ} {e x0 x1 x2 x3 x4 : ℝ}

private theorem far (he : 0 < e) {y w : ℝ} (h : y + e ≤ w) : e ≤ |y-w| := by
  rw [abs_of_neg (by linarith)]; linarith

private theorem far' (he : 0 < e) {y w : ℝ} (h : w + e ≤ y) : e ≤ |y-w| := by
  rw [abs_of_pos (by linarith)]; linarith

section
variable (hP : Pts S e x0 x1 x2 x3 x4) (hs : ∀ p ∈ S', p ∈ Ioo (0:ℝ) 1)
include hP

omit hP in
theorem not_bad {t : ℝ} (h : ¬ Bad e x0 x1 x2 x3 x4 t) :
    t < x0+e ∨ |t-x1| < e ∨ |t-x2| < e ∨ |t-x3| < e ∨ x4-e < t := by
  unfold Bad at h
  by_contra hc
  simp only [not_or, not_lt] at hc
  exact h ⟨hc.1, hc.2.2.2.2, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

include hs

/-- From a knot near x2 one cannot reach x3. -/
private theorem miss_right (T : Shape S') {t b : ℝ} (htb : t < b) (ht : |t-x2| < e) (hb : x4-e ≤ b)
    (ho : Ok (inMenu S) T t b) (hn : All (fun z => ¬ Bad e x0 x1 x2 x3 x4 z) T t b) :
    All (fun z => e ≤ |z-x3|) T t b := by
  induction T generalizing b with
  | leaf => intro z hz; simp [knots] at hz
  | fork s L R ih _ =>
    obtain ⟨h1, h2⟩ := cut_in (hs s s.2) htb
    obtain ⟨o1, o2, o3⟩ := ho
    obtain ⟨a1, a2, a3⟩ := all_fork.1 hn
    have hs1 := (hs s s.2)
    have h3 := hP.right s o1
    have he := hP.pos
    have ht' := abs_lt.1 ht
    set z := t+s.val*(b-t) with hz
    have h4 : x3 + 2*e < z := by
      have e1 : z = (1-s.val)*t + s.val*b := by rw [hz]; ring
      have e2 : x2 + s.val*(x4-x2) = (1-s.val)*x2 + s.val*x4 := by ring
      nlinarith [mul_le_mul_of_nonneg_left hb hs1.1.le,
        mul_le_mul_of_nonneg_left ht'.1.le (sub_nonneg.2 hs1.2.le)]
    have h5 : x4-e ≤ z := by
      have := hP.h12; have := hP.h23; have := hP.h01
      rcases not_bad a2 with h | h | h | h | h
      · linarith
      · linarith [(abs_lt.1 h).2]
      · linarith [(abs_lt.1 h).2]
      · linarith [(abs_lt.1 h).2]
      · exact h.le
    exact all_fork.2 ⟨ih h1 h5 o2 a1, far' he (by linarith),
      fun y hy => far' he (by linarith [(knots_in hs R h2 y hy).1])⟩

/-- With a knot near x3 on the right one cannot reach x2. -/
private theorem miss_left (T : Shape S') {a t : ℝ} (hat : a < t) (ht : |t-x3| < e)
    (ha : a ≤ x0+e ∨ |a-x1| < e)
    (ho : Ok (inMenu S) T a t) (hn : All (fun z => ¬ Bad e x0 x1 x2 x3 x4 z) T a t) :
    All (fun z => e ≤ |z-x2|) T a t := by
  induction T generalizing a with
  | leaf => intro z hz; simp [knots] at hz
  | fork s L R _ jh =>
    obtain ⟨h1, h2⟩ := cut_in (hs s s.2) hat
    obtain ⟨o1, o2, o3⟩ := ho
    obtain ⟨a1, a2, a3⟩ := all_fork.1 hn
    have hs1 := (hs s s.2)
    have he := hP.pos
    have ht' := abs_lt.1 ht
    have k1 := hP.h01; have k2 := hP.h12; have k3 := hP.h23; have k4 := hP.h34
    set z := a+s.val*(t-a) with hz
    have e1 : z = (1-s.val)*a + s.val*t := by rw [hz]; ring
    have h4 : z < x2-e ∧ (z < x0+e ∨ |z-x1| < e) := by
      rcases ha with ha | ha
      · have h3 := hP.left s o1
        have h5 : z < x2-2*e := by
          nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hs1.2.le),
            mul_le_mul_of_nonneg_left ht'.2.le hs1.1.le]
        refine ⟨by linarith, ?_⟩
        rcases not_bad a2 with h | h | h | h | h
        · exact .inl h
        · exact .inr h
        · linarith [(abs_lt.1 h).1]
        · linarith [(abs_lt.1 h).1]
        · linarith
      · have h3 := hP.mid s o1
        have h3' := hP.top s o1
        have ha' := abs_lt.1 ha
        have h5 : |z - (x1+s.val*(x3-x1))| ≤ e := by
          have e2 : z - (x1+s.val*(x3-x1)) = (1-s.val)*(a-x1) + s.val*(t-x3) := by rw [e1]; ring
          rw [e2, abs_le]
          constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha'.1.le (sub_nonneg.2 hs1.2.le),
            mul_le_mul_of_nonneg_left ht'.1.le hs1.1.le,
            mul_le_mul_of_nonneg_left ha'.2.le (sub_nonneg.2 hs1.2.le),
            mul_le_mul_of_nonneg_left ht'.2.le hs1.1.le]
        have h5' := abs_le.1 h5
        rcases not_bad a2 with h | h | h | h | h
        · linarith
        · have := abs_lt.1 h
          exact ⟨by linarith, .inr h⟩
        · exfalso
          have := abs_sub_le (x1+s.val*(x3-x1)) z x2
          rw [abs_sub_comm _ z] at this
          linarith
        · linarith [(abs_lt.1 h).1]
        · linarith
    exact all_fork.2 ⟨fun y hy => far he (by linarith [(knots_in hs L h1 y hy).2, h4.1]),
      far he (by linarith [h4.1]), jh h2 (h4.2.imp_left le_of_lt) o3 a3⟩

/-- No knot near x2, or none near x3. -/
def Miss (e x2 x3 : ℝ) (P : (ℝ → Prop) → Prop) : Prop :=
  P (fun z => e ≤ |z-x2|) ∨ P (fun z => e ≤ |z-x3|)

/-- Two trees that meet at a knot z. -/
theorem miss_join {L R : Shape S'} {a z b : ℝ} (h1 : a < z) (h2 : z < b)
    (ha : a ≤ x0+e ∨ |a-x1| < e) (hb : x4-e ≤ b)
    (o2 : Ok (inMenu S) L a z) (o3 : Ok (inMenu S) R z b)
    (a1 : All (fun z => ¬ Bad e x0 x1 x2 x3 x4 z) L a z) (a2 : ¬ Bad e x0 x1 x2 x3 x4 z)
    (a3 : All (fun z => ¬ Bad e x0 x1 x2 x3 x4 z) R z b)
    (hL : x4-e ≤ z → Miss e x2 x3 fun P => All P L a z)
    (hR : (z ≤ x0+e ∨ |z-x1| < e) → Miss e x2 x3 fun P => All P R z b) :
    Miss e x2 x3 fun P => All P L a z ∧ P z ∧ All P R z b := by
  have he := hP.pos
  have k1 := hP.h01; have k2 := hP.h12; have k3 := hP.h23; have k4 := hP.h34
  have kl := knots_in hs L h1
  have kr := knots_in hs R h2
  have low (hz : z < x1+e) (hz' : z ≤ x0+e ∨ |z-x1| < e) :
      Miss e x2 x3 fun P => All P L a z ∧ P z ∧ All P R z b := by
    rcases hR hz' with h | h
    · exact .inl ⟨fun y hy => far he (by linarith [(kl y hy).2]), far he (by linarith), h⟩
    · exact .inr ⟨fun y hy => far he (by linarith [(kl y hy).2]), far he (by linarith), h⟩
  rcases not_bad a2 with h | h | h | h | h
  · exact low (by linarith) (.inl h.le)
  · exact low (by linarith [(abs_lt.1 h).2]) (.inr h)
  · have h' := abs_lt.1 h
    exact .inr ⟨fun y hy => far he (by linarith [(kl y hy).2]), far he (by linarith),
      miss_right hP hs R h2 h hb o3 a3⟩
  · have h' := abs_lt.1 h
    exact .inl ⟨miss_left hP hs L h1 h ha o2 a1, far' he (by linarith),
      fun y hy => far' he (by linarith [(kr y hy).1])⟩
  · rcases hL h.le with h' | h'
    · exact .inl ⟨h', far' he (by linarith), fun y hy => far' he (by linarith [(kr y hy).1])⟩
    · exact .inr ⟨h', far' he (by linarith), fun y hy => far' he (by linarith [(kr y hy).1])⟩

/-- **S cannot make the partition.** -/
theorem miss (T : Shape S') {a b : ℝ} (hab : a < b)
    (ha : a ≤ x0+e ∨ |a-x1| < e) (hb : x4-e ≤ b) (ho : Ok (inMenu S) T a b)
    (hn : All (fun z => ¬ Bad e x0 x1 x2 x3 x4 z) T a b) : Miss e x2 x3 fun P => All P T a b := by
  induction T generalizing a b with
  | leaf => exact .inl fun z hz => by simp [knots] at hz
  | fork s L R ih jh =>
    obtain ⟨h1, h2⟩ := cut_in (hs s s.2) hab
    obtain ⟨o1, o2, o3⟩ := ho
    obtain ⟨a1, a2, a3⟩ := all_fork.1 hn
    have := miss_join hP hs h1 h2 ha hb o2 o3 a1 a2 a3 (fun h => ih h1 ha h o2 a1)
      (fun h => jh h2 h hb o3 a3)
    unfold Miss at this ⊢
    simpa only [all_fork] using this

end
end OracleCount.MenuStrict
