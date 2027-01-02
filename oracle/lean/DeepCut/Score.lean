import MiddleCut.Local
import HaarRisk.CartTwo
import Mathlib.Tactic

/-! # What two generations of CART cuts save at most

A block of the best width for two bins is scaled to [0,1]. There the signal of the slope adds to a path V.
`Charged` lists the three savings of oracle/notes/cart-two.md, section 1, for one path, and `charged_pays` shows
that they cover every cut of CART in the middle half and in the middle halves of the two parts. -/
open MeasureTheory Set
noncomputable section
namespace DeepCut
open OracleCount.RandomCuts (arch dev bump bump_dev arch_pos arch_le)
open OracleCount.Cart

/-- The middle half of (l,r). -/
def mid (l r : ℝ) : Set ℝ := Icc (l+(r-l)/4) (l+3*(r-l)/4)

/-- The signal of a cut of (l,r) at x. -/
def signal (l r x : ℝ) : ℝ := √12*(r-l)*√(arch l r x)

/-- The noise of a cut of (l,r) at x. -/
def noise (V : ℝ → ℝ) (l r x : ℝ) : ℝ := dev V l r x/√(arch l r x)

/-- The contrast in the data. CART compares its square. -/
def score (V : ℝ → ℝ) (l r x : ℝ) : ℝ := signal l r x + noise V l r x

/-- The cut x has the largest contrast in absolute value, among the cuts in the middle half. -/
def Best (V : ℝ → ℝ) (l r x : ℝ) : Prop := x ∈ mid l r ∧ ∀ y ∈ mid l r, |score V l r y| ≤ |score V l r x|

/-- The cut x has the largest signed contrast. -/
def Top (V : ℝ → ℝ) (l r x : ℝ) : Prop := x ∈ mid l r ∧ ∀ y ∈ mid l r, score V l r y ≤ score V l r x

/-- The part (l,r) of the block has the bias 4(r-l)³. Of this a cut can save the part above its squared noise.
The saving is counted in 16 steps: a step counts if all contrasts in the middle half are small enough. -/
def tube (V : ℝ → ℝ) (l r : ℝ) (j : ℕ) : Prop :=
  ∀ y ∈ mid l r, |score V l r y| ≤ √12*(r-l)*√(r-l)/2 + √(((j:ℝ)+1)*(4*(r-l)^3/16))

open Classical in
def tubes (V : ℝ → ℝ) (l r : ℝ) : ℝ := ∑ j ∈ Finset.range 16, if tube V l r j then 4*(r-l)^3/16 else 0

/-- S, R and C are at least the three savings for the path V: a small largest contrast, the first cut,
and the cuts of the two parts. -/
structure Charged (V : ℝ → ℝ) (S R C : ℝ) : Prop where
  small0 : 0 ≤ S
  root0 : 0 ≤ R
  parts0 : 0 ≤ C
  small : ∀ p, Top V 0 1 p → score V 0 1 p < 1/2 → 3 ≤ S
  root : ∀ p, Top V 0 1 p → 1/2 ≤ score V 0 1 p → max 0 (12*(p*(1-p)) - noise V 0 1 p^2) ≤ R
  parts : ∀ p, Top V 0 1 p → 1/2 ≤ score V 0 1 p →
    Two.fraction (4*p^3+4*(1-p)^3) (noise V 0 1 p^2)*(tubes V 0 p + tubes V p 1) ≤ C

variable {V : ℝ → ℝ} {l r x p u v : ℝ}

theorem mid_in (hlr : l < r) (hx : x ∈ mid l r) : l < x ∧ x < r := by
  obtain ⟨h1, h2⟩ := hx; constructor <;> linarith

theorem noise_sq (hlr : l < r) (hx : x ∈ mid l r) : noise V l r x^2 = bump V l r x := by
  obtain ⟨h1, h2⟩ := mid_in hlr hx
  rw [bump_dev h1 h2, noise, div_pow, Real.sq_sqrt (arch_pos h1 h2).le]

theorem signal_le (hlr : l < r) (hx : x ∈ mid l r) : |signal l r x| ≤ √12*(r-l)*√(r-l)/2 := by
  obtain ⟨h1, h2⟩ := mid_in hlr hx
  have w := sub_pos.2 hlr
  have h : √(arch l r x) ≤ √(r-l)/2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (arch_le h1 h2).trans_eq ?_⟩
    rw [div_pow, Real.sq_sqrt w.le]; norm_num
  rw [signal, abs_of_nonneg (by positivity)]
  calc _ ≤ √12*(r-l)*(√(r-l)/2) := by gcongr
    _ = _ := by ring

/-- What a cut of a part saves. -/
theorem save_tubes (hlr : l < r) (hx : Best V l r x) : Two.save (4*(r-l)^3) (noise V l r x) ≤ tubes V l r := by
  classical
  have w := sub_pos.2 hlr
  have h := Two.tubes (b := 4*(r-l)^3) (K := 16) (by norm_num) (signal_le hlr hx.1) (z := noise V l r x)
    (fun y : mid l r => score V l r y) (fun y => hx.2 y y.2)
    (fun j => if tube V l r j then 4*(r-l)^3/16 else 0) (fun j _ hj => by
      have : tube V l r j := fun y hy => by simpa using hj ⟨y, hy⟩
      simp [this]) (fun j _ => by split_ifs <;> positivity)
  exact h

theorem arch_unit (p : ℝ) : arch 0 1 p = p*(1-p) := by simp [arch]

theorem signal_unit (hp : p ∈ mid 0 1) : signal 0 1 p^2 = 12*(p*(1-p)) ∧ 1.5 ≤ signal 0 1 p := by
  obtain ⟨h1, h2⟩ := hp
  norm_num at h1 h2
  have a : (3:ℝ)/16 ≤ p*(1-p) := by nlinarith
  have e : signal 0 1 p^2 = 12*(p*(1-p)) := by
    rw [signal, arch_unit, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]; ring
  refine ⟨e, ?_⟩
  have h0 : 0 ≤ signal 0 1 p := by unfold signal; positivity
  nlinarith

/-- The charges cover both generations. The second line holds for free refinement of the four parts. -/
theorem charged_pays {S R C : ℝ} (hc : ContinuousOn (score V 0 1) (mid 0 1)) (h : Charged V S R C)
    (hp : Best V 0 1 p) (hu : Best V 0 p u) (hv : Best V p 1 v) :
    4 - (S+R+C) ≤ noise V 0 1 p^2 + min (4*p^3) (noise V 0 p u^2) + min (4*(1-p)^3) (noise V p 1 v^2) := by
  obtain ⟨p0, p1⟩ := mid_in one_pos hp.1
  have q0 := sub_pos.2 p1
  obtain ⟨sq, big⟩ := signal_unit hp.1
  have b1 : 0 ≤ min (4*p^3) (noise V 0 p u^2) := le_min (by positivity) (sq_nonneg _)
  have b2 : 0 ≤ min (4*(1-p)^3) (noise V p 1 v^2) := le_min (by positivity) (sq_nonneg _)
  have S0 := h.small0
  have R0 := h.root0
  have C0 := h.parts0
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num)) hc
  have ht : Top V 0 1 s := ⟨hs, fun y hy => hmax hy⟩
  have e : score V 0 1 p = signal 0 1 p + noise V 0 1 p := rfl
  rcases lt_or_ge (score V 0 1 s) (1/2) with hm | hm
  · have := h.small s ht hm
    have := Two.exceptional big (z := noise V 0 1 p) (by rw [← e]; have := ht.2 p hp.1; norm_num; linarith)
    linarith
  have h1 : score V 0 1 s ≤ |score V 0 1 p| := (le_abs_self _).trans (hp.2 s hs)
  rcases le_or_gt 0 (score V 0 1 p) with h0 | h0
  · rw [abs_of_nonneg h0] at h1
    have tp : Top V 0 1 p := ⟨hp.1, fun y hy => (ht.2 y hy).trans h1⟩
    have r1 := h.root p tp (hm.trans h1)
    have r2 := h.parts p tp (hm.trans h1)
    have t1 := save_tubes p0 hu
    have t2 := save_tubes p1 hv
    rw [sub_zero] at t1
    have key (b z : ℝ) : min b (z^2) = b - Two.save b z := by
      unfold Two.save
      rcases le_total b (z^2) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    rw [key, key]
    set z := noise V 0 1 p
    set B := 4*p^3+4*(1-p)^3
    have hB : 0 < B := by positivity
    have eB : 4-B = 12*(p*(1-p)) := by simp only [B]; ring
    have s1 (b z : ℝ) (hb : 0 ≤ b) : 0 ≤ Two.save b z ∧ Two.save b z ≤ b :=
      ⟨le_max_left _ _, max_le hb (by linarith [sq_nonneg z])⟩
    obtain ⟨x1, x2⟩ := s1 (4*p^3) (noise V 0 p u) (by positivity)
    obtain ⟨y1, y2⟩ := s1 (4*(1-p)^3) (noise V p 1 v) (by positivity)
    have ch := Two.chord (x := z^2) hB (add_nonneg x1 y1) (add_le_add x2 y2)
    have f0 : 0 ≤ Two.fraction B (z^2) := le_min zero_le_one (le_max_left _ _)
    have r3 := (mul_le_mul_of_nonneg_left (add_le_add t1 t2) f0).trans r2
    have r4 : max 0 (4 - z^2 - B) ≤ R := by
      have : 4 - z^2 - B = 12*(p*(1-p)) - z^2 := by linarith
      rw [this]; exact r1
    have := le_max_right 0 (4 - z^2 - B + (Two.save (4*p^3) (noise V 0 p u) + Two.save (4*(1-p)^3) (noise V p 1 v)))
    simp only [B] at *
    linarith
  · rw [abs_of_neg h0] at h1
    have := Two.negative big (z := noise V 0 1 p) (m := 0.5) (by rw [← e]; norm_num; linarith) (by norm_num)
    linarith
end DeepCut
