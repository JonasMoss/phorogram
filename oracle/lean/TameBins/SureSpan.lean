module

public import TameBins.SureView
public import TameBins.SureGood
import Mathlib.Tactic

/-!
# Intervals of shells

`[spanL J k p q, spanR J k p q]` is the union of the shells `p ≤ j < q` of an arm, in the coordinate `t`.
`Img` is its image on the line. Far blocks (`far_one`) are intervals of shells with a common knot near
each end.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open Edge (Slow lam mass Kind)
open Edge.Dense (off)

variable {J : ℤ} {k : Kind} {p q p' q' j n : ℕ} {f g : ℝ → ℝ} {D : Set ℝ} {z σ : ℝ}

/-- The left end of the shells `p ≤ j < q`. -/
def spanL (J : ℤ) : Kind → ℕ → ℕ → ℝ
  | .pole, _, q => 2 ^ (J - q)
  | .tail, p, _ => 2 ^ (J + p)

/-- The right end of the shells `p ≤ j < q`. -/
def spanR (J : ℤ) : Kind → ℕ → ℕ → ℝ
  | .pole, p, _ => 2 ^ (J - p)
  | .tail, _, q => 2 ^ (J + q)

theorem two_le {i j : ℤ} (h : i ≤ j) : (2 : ℝ) ^ i ≤ 2 ^ j := zpow_le_zpow_right₀ one_le_two h

theorem spanL_pos : 0 < spanL J k p q := by cases k <;> simp only [spanL] <;> positivity

theorem span_lt (h : p < q) : spanL J k p q < spanR J k p q := by
  cases k <;> exact zpow_lt_zpow_right₀ one_lt_two (by omega)

theorem span_mono (h1 : p ≤ p') (h2 : q' ≤ q) :
    spanL J k p q ≤ spanL J k p' q' ∧ spanR J k p' q' ≤ spanR J k p q := by
  cases k <;> exact ⟨two_le (by omega), two_le (by omega)⟩

theorem spanL_one : spanL J k j (j + 1) = place J k j := by
  cases k <;> simp only [spanL, place]
  congr 1; push_cast; ring

theorem spanR_one : spanR J k j (j + 1) = 2 * place J k j := by
  cases k <;> simp only [spanR, place] <;> rw [← zpow_one_add₀ two_ne_zero] <;> congr 1
  · ring
  · push_cast; ring

theorem span_sub : Icc (spanL J k p q) (spanR J k p q) ⊆ off (k.arm J) := by
  intro x hx
  refine ⟨?_, spanL_pos.trans_le hx.1⟩
  cases k with
  | pole => exact ⟨spanL_pos.le.trans hx.1, hx.2.trans (two_le (by omega))⟩
  | tail => exact le_trans (two_le (by omega)) hx.1

theorem span_sep (h : q ≤ p') : spanR J k p q ≤ spanL J k p' q' ∨ spanR J k p' q' ≤ spanL J k p q := by
  cases k
  exacts [.inr (two_le (by omega)), .inl (two_le (by omega))]

/-- The mass of the shells. -/
theorem span_mass (hg : Density g) (hs : Slow g (k.arm J)) (h : p ≤ q) :
    mass g n (spanR J k p q) - mass g n (spanL J k p q) ≤
      ∑ j ∈ Finset.Ico p q, lam g n (place J k j) := by
  induction q, h using Nat.le_induction with
  | base => cases k <;> simp [spanL, spanR]
  | succ q h ih =>
    rw [Finset.sum_Ico_succ_top h]
    have h1 := (Edge.Dense.shell_mass (n := n) hg hs (place_mem J k q) (two_place J k q)).2
    rw [← spanR_one] at h1
    rw [← spanL_one] at h1 ⊢
    cases k with
    | pole =>
      have e : spanL J .pole p q = spanR J .pole q (q + 1) := rfl
      have e1 : spanR J .pole p (q + 1) = spanR J .pole p q := rfl
      have e2 : spanL J .pole p (q + 1) = spanL J .pole q (q + 1) := rfl
      rw [e1, e2]; rw [e] at ih; linarith
    | tail =>
      have e : spanR J .tail p q = spanL J .tail q (q + 1) := rfl
      have e1 : spanL J .tail p (q + 1) = spanL J .tail p q := rfl
      have e2 : spanR J .tail p (q + 1) = spanR J .tail q (q + 1) := rfl
      rw [e1, e2]; rw [e] at ih; linarith

/-! ### On the line -/

/-- The image of an interval, open on the right. -/
def Img (z σ a b : ℝ) : Set ℝ := Ico (lft z σ a b) (rgt z σ a b)

theorem img_sub (hσ : σ = 1 ∨ σ = -1) {a b x : ℝ} (h : a ≤ b) (hx : x ∈ Img z σ a b) :
    σ * (x - z) ∈ Icc a b := by
  have h1 : x ∈ Icc (lft z σ a b) (rgt z σ a b) := Ico_subset_Icc_self hx
  rw [← view_Icc hσ h] at h1
  exact h1

theorem img_mem (hσ : σ = 1 ∨ σ = -1) {a b x : ℝ} (h : σ * (x - z) ∈ Ioo a b) : x ∈ Img z σ a b := by
  have hab : a ≤ b := (h.1.trans h.2).le
  rcases hσ with rfl | rfl
  · rw [Img, lft_one hab, rgt_one hab]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [Img, lft_neg hab, rgt_neg hab]; exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem img_disjoint (hσ : σ = 1 ∨ σ = -1) {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') (hb : b ≤ a') :
    Disjoint (Img z σ a b) (Img z σ a' b') := by
  refine disjoint_left.2 fun x hx hy => ?_
  rcases hσ with rfl | rfl
  · rw [Img, lft_one h, rgt_one h] at hx
    rw [Img, lft_one h', rgt_one h'] at hy
    linarith [hx.2, hy.1]
  · rw [Img, lft_neg h, rgt_neg h] at hx
    rw [Img, lft_neg h', rgt_neg h'] at hy
    linarith [hx.1, hy.2]

theorem img_mono (hσ : σ = 1 ∨ σ = -1) {a b a' b' : ℝ} (h : a' ≤ b') (h1 : a ≤ a') (h2 : b' ≤ b) :
    Img z σ a' b' ⊆ Img z σ a b := by
  have h3 : a ≤ b := by linarith
  rcases hσ with rfl | rfl
  · rw [Img, Img, lft_one h, rgt_one h, lft_one h3, rgt_one h3]
    exact Ico_subset_Ico (by linarith) (by linarith)
  · rw [Img, Img, lft_neg h, rgt_neg h, lft_neg h3, rgt_neg h3]
    exact Ico_subset_Ico (by linarith) (by linarith)

/-- The image of the shells `p ≤ j < q`. -/
def Shells (z σ : ℝ) (J : ℤ) (k : Kind) (p q : ℕ) : Set ℝ := Img z σ (spanL J k p q) (spanR J k p q)

theorem shells_disjoint (hσ : σ = 1 ∨ σ = -1) (h : p < q) (h' : p' < q') (hq : q ≤ p') :
    Disjoint (Shells z σ J k p q) (Shells z σ J k p' q') := by
  rcases span_sep (J := J) (k := k) (p := p) (q' := q') hq with h1 | h1
  · exact img_disjoint hσ (span_lt h).le (span_lt h').le h1
  · exact (img_disjoint hσ (span_lt h').le (span_lt h).le h1).symm

theorem shells_mono (hσ : σ = 1 ∨ σ = -1) (h : p' < q') (h1 : p ≤ p') (h2 : q' ≤ q) :
    Shells z σ J k p' q' ⊆ Shells z σ J k p q :=
  img_mono hσ (span_lt h).le (span_mono h1 h2).1 (span_mono h1 h2).2

/-- **A block of shells.** -/
theorem far_one (hσ : σ = 1 ∨ σ = -1) (hf : Density f) (hn : 0 < n) (hs : Slow (vf f z σ) (k.arm J))
    (hD : k.arm J ⊆ vD D z σ) {m R : ℕ} (hR : 0 < R) (hm : 2 * R ≤ m) {l : ℝ} (hl : 1 ≤ l)
    (hlam : ∀ j, p ≤ j → j < p + m → lam (vf f z σ) n (place J k j) ≤ l) {A : Set (Fin n → ℝ)}
    (hA : ∀ X ∈ A, ∀ i, p ≤ i → i + R ≤ p + m → ∃ j, i ≤ j ∧ j < i + R ∧ ∀ a b,
      a ≤ place J k j → 2 * place J k j ≤ b → Icc a b ⊆ k.arm J →
        Cut (vf f z σ) (vD D z σ) (vX X z σ) a b (place J k j) (2 * place J k j)) :
    Fam f D n cutMom A (Shells z σ J k p (p + m)) 1 ((m * l) ^ 2) (2 * (R * l)) 0 := by
  have hg := view_density (z := z) hσ hf
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm1 : (2 : ℝ) * R ≤ m := by exact_mod_cast hm
  have hI := span_sub (J := J) (k := k) (p := p) (q := p + m)
  have M {i w : ℕ} (h1 : p ≤ i) (h2 : i + w ≤ p + m) :
      mass (vf f z σ) n (spanR J k i (i + w)) - mass (vf f z σ) n (spanL J k i (i + w)) ≤ w * l := by
    refine (span_mass hg hs (by omega)).trans ((Finset.sum_le_sum fun j hj => hlam j ?_ ?_).trans ?_)
    · have := Finset.mem_Ico.1 hj; omega
    · have := Finset.mem_Ico.1 hj; omega
    · rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
  have hc : ContinuousOn (vf f z σ) (Icc (spanL J k p (p + m)) (spanR J k p (p + m))) :=
    hs.continuousOn (hI.trans inter_subset_left) spanL_pos
  have e0 := M le_rfl le_rfl
  have hr : 1 ≤ m * l := by nlinarith
  have hr' : 1 ≤ R * l := by nlinarith
  have hbl : 2 * (R * l) ≤ m * l := by nlinarith
  -- the common knots
  have cut (X) (hX : X ∈ A) (i : ℕ) (h1 : p ≤ i) (h2 : i + R ≤ p + m) : ∃ u v,
      spanL J k i (i + R) ≤ u ∧ u ≤ v ∧ v ≤ spanR J k i (i + R) ∧
      Cut (vf f z σ) (vD D z σ) (vX X z σ) (spanL J k p (p + m)) (spanR J k p (p + m)) u v := by
    obtain ⟨j, j1, j2, h⟩ := hA X hX i h1 h2
    have k1 := span_mono (J := J) (k := k) (show p ≤ j by omega) (show j + 1 ≤ p + m by omega)
    have k2 := span_mono (J := J) (k := k) j1 (show j + 1 ≤ i + R by omega)
    rw [spanL_one, spanR_one] at k1 k2
    refine ⟨_, _, k2.1, ?_, k2.2, h _ _ k1.1 k1.2 (hI.trans inter_subset_left)⟩
    linarith [place_pos J k j]
  have fin {a' b' : ℝ} (h1 : spanL J k p (p + m) < a') (h2 : a' ≤ b') (h3 : b' < spanR J k p (p + m))
      (m₁ : mass (vf f z σ) n a' - mass (vf f z σ) n (spanL J k p (p + m)) ≤ R * l)
      (m₂ : mass (vf f z σ) n (spanR J k p (p + m)) - mass (vf f z σ) n b' ≤ R * l)
      (hA' : ∀ X ∈ A, (∃ u h, spanL J k p (p + m) ≤ u ∧ u ≤ h ∧ h ≤ a' ∧
          Cut (vf f z σ) (vD D z σ) (vX X z σ) (spanL J k p (p + m)) (spanR J k p (p + m)) u h) ∧
        ∃ u h, b' ≤ u ∧ u ≤ h ∧ h ≤ spanR J k p (p + m) ∧
          Cut (vf f z σ) (vD D z σ) (vX X z σ) (spanL J k p (p + m)) (spanR J k p (p + m)) u h) :
      Fam f D n cutMom A (Shells z σ J k p (p + m)) 1 ((m * l) ^ 2) (2 * (R * l)) 0 := by
    obtain ⟨Z, Y, h⟩ := far_block hσ hf hn h1 h2 h3 ((hI.trans inter_subset_left).trans hD) hc hr hr' e0
      m₁ m₂ hA'
    have := h.fam hbl
    rwa [measureReal_empty] at this
  have s1 := M (i := p) (w := R) le_rfl (by omega)
  have s2 := M (i := p + m - R) (w := R) (by omega) (by omega)
  have c1 := fun X hX => cut X hX p le_rfl (by omega)
  have c2 := fun X hX => cut X hX (p + m - R) (by omega) (by omega)
  rw [show p + m - R + R = p + m by omega] at s2 c2
  cases k with
  | tail =>
    refine fin (a' := spanR J .tail p (p + R)) (b' := spanL J .tail (p + m - R) (p + m))
      (zpow_lt_zpow_right₀ one_lt_two (by omega)) (two_le (by omega))
      (zpow_lt_zpow_right₀ one_lt_two (by omega)) s1 s2 fun X hX => ⟨c1 X hX, c2 X hX⟩
  | pole =>
    refine fin (a' := spanR J .pole (p + m - R) (p + m)) (b' := spanL J .pole p (p + R))
      (zpow_lt_zpow_right₀ one_lt_two (by omega)) (two_le (by omega))
      (zpow_lt_zpow_right₀ one_lt_two (by omega)) s2 s1 fun X hX => ⟨c2 X hX, c1 X hX⟩

end TameBins.Sure
