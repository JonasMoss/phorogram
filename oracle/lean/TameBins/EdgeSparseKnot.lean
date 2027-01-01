module

public import TameBins.EdgeSparseCost
public import TameBins.ArmPlainCount
import Mathlib.Tactic

/-!
# The knot in a sparse block

`sparseKnot : SparseKnot`, Lemma 6 of `oracle/notes/tame-variance-soft.md`. Suppose that a best list has no knot
just beyond the only observation `τ` of the block. If the last knot `l` before `τ` is far from `τ`, a
cut at `τ` lowers the cost (`Block.cut`). If it is close, all knots between a place `w`, with the mass
`G/2` between `w` and `τ`, and `τ` are replaced by `w` and `τ` (`Block.swap`). Both are finite
exchanges, and only two facts on the mass `V` are used: it increases, and its slope beyond a place `x` of
the block is at most `L/x`.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TameBins.Edge
open FreeCuts (Knot below upto)

variable {V : ℝ → ℝ} {I : Set ℝ} {m b : ℕ} {X : Fin m → ℝ} {p z a l r : Knot} {e : Option Knot}
  {s t u v : List Knot} {L B G A x₁ x₂ τ : ℝ}

/-- What is used of the block. `b` observations are to the left of it, and `τ` is the next one. -/
structure Block (V : ℝ → ℝ) (I : Set ℝ) (X : Fin m → ℝ) (L B G A x₁ x₂ τ : ℝ) (b : ℕ) : Prop where
  mono : Monotone V
  cont : Continuous V
  interval : I.OrdConnected
  nonneg : ∀ x ∈ I, 0 ≤ x
  pos : 0 < x₁
  lt : x₁ < τ
  mem₁ : x₁ ∈ I
  mem₂ : x₂ ∈ I
  slope : ∀ x ∈ Icc x₁ x₂, ∀ y ∈ I, x ≤ y → V y - V x ≤ L / x * (y - x)
  L_pos : 0 < L
  B_nonneg : 0 ≤ B
  G_eq : G = 8 * L + 2 * B + 8
  A_eq : A = 8 * L + 4 * B + 4
  below₁ : below X x₁ = b
  upto₁ : upto X x₁ = b
  belowτ : below X τ = b
  uptoτ : upto X τ = b + 1
  upto₂ : upto X x₂ = b + 1
  mass : G ≤ V τ - V x₁
  far : A * τ ≤ x₂
  left : ∀ x ∈ I, x ≤ x₁ → (below X x₁ : ℝ) - below X x ≤ 3 / 2 * (V x₁ - V x) + B
  right : ∀ x ∈ I, x₂ ≤ x → (upto X x : ℝ) - upto X x₂ ≤ 2 * (V x - V x₂) + B

namespace Block

theorem τ_pos (h : Block V I X L B G A x₁ x₂ τ b) : 0 < τ := h.pos.trans h.lt

theorem lt₂ (h : Block V I X L B G A x₁ x₂ τ b) : τ < x₂ := by
  have h1 := h.far
  have h2 := h.τ_pos
  have h3 : 2 ≤ A := by rw [h.A_eq]; linarith [h.L_pos, h.B_nonneg]
  nlinarith

theorem mem (h : Block V I X L B G A x₁ x₂ τ b) {x : ℝ} (h1 : x₁ ≤ x) (h2 : x ≤ x₂) : x ∈ I :=
  h.interval.out h.mem₁ h.mem₂ ⟨h1, h2⟩

theorem knot_mem (h : Block V I X L B G A x₁ x₂ τ b) : (τ, b + 1) ∈ Gap.knots I X :=
  ⟨h.mem h.lt.le h.lt₂.le, by change below X τ ≤ b + 1; rw [h.belowτ]; omega,
    by change b + 1 ≤ upto X τ; rw [h.uptoτ]⟩

/-- The knots of the block before `τ` have the count `b`. -/
theorem count_eq (h : Block V I X L B G A x₁ x₂ τ b) (hz : z ∈ Gap.knots I X) (h1 : x₁ ≤ z.1)
    (h2 : z.1 < τ) : z.2 = b := by
  have a1 : below X z.1 ≤ z.2 := hz.2.1
  have a2 : z.2 ≤ upto X z.1 := hz.2.2
  have a3 := FreeCuts.upto_le_below X h2
  have a4 := FreeCuts.below_mono X h1
  rw [h.belowτ] at a3
  rw [h.below₁] at a4
  omega

theorem count_le (h : Block V I X L B G A x₁ x₂ τ b) (hz : z ∈ Gap.knots I X) (h2 : z.1 < τ) :
    z.2 ≤ b := by
  have a2 : z.2 ≤ upto X z.1 := hz.2.2
  have a3 := FreeCuts.upto_le_below X h2
  rw [h.belowτ] at a3
  omega

/-- Not too many observations between a knot and `τ`. -/
theorem count_left (h : Block V I X L B G A x₁ x₂ τ b) (hz : z ∈ Gap.knots I X) (h1 : z.1 ≤ x₁) :
    (b : ℝ) - z.2 ≤ 3 / 2 * (V x₁ - V z.1) + B := by
  have a1 : (below X z.1 : ℝ) ≤ z.2 := by exact_mod_cast hz.2.1
  have := h.left z.1 hz.1 h1
  rw [h.below₁] at this
  linarith

/-- (8.3) in the note. -/
theorem count_right (h : Block V I X L B G A x₁ x₂ τ b) (hz : z ∈ Gap.knots I X) (h1 : τ < z.1) :
    b + 1 ≤ z.2 ∧ (z.2 : ℝ) - (b + 1 : ℕ) ≤ (z.1 - τ) / (2 * τ) := by
  have hτ := h.τ_pos
  have hL := h.L_pos
  have hB := h.B_nonneg
  have a1 : below X z.1 ≤ z.2 := hz.2.1
  have a2 : z.2 ≤ upto X z.1 := hz.2.2
  have a3 := FreeCuts.upto_le_below X h1
  rw [h.uptoτ] at a3
  refine ⟨by omega, ?_⟩
  rcases le_total z.1 x₂ with k | k
  · have a4 : upto X z.1 ≤ b + 1 := by
      rcases k.eq_or_lt with k | k
      · rw [k, h.upto₂]
      · rw [← h.upto₂]
        exact (FreeCuts.upto_le_below X k).trans (FreeCuts.below_le_upto X _)
    have a5 : (z.2 : ℝ) ≤ (b + 1 : ℕ) := by exact_mod_cast a2.trans a4
    have : 0 ≤ (z.1 - τ) / (2 * τ) := div_nonneg (by linarith) (by linarith)
    linarith
  have a4 := h.right z.1 hz.1 k
  have a5 := h.slope x₂ ⟨h.lt.le.trans h.lt₂.le, le_rfl⟩ z.1 hz.1 k
  rw [h.upto₂] at a4
  have a6 : (z.2 : ℝ) ≤ upto X z.1 := by exact_mod_cast a2
  have hx₂ : 0 < x₂ := hτ.trans h.lt₂
  have hz0 : 0 < z.1 := hx₂.trans_le k
  have hA : 0 < A := by rw [h.A_eq]; positivity
  have a7 : L / x₂ * (z.1 - x₂) ≤ z.1 / (8 * τ) := by
    have b1 : L / x₂ ≤ 1 / (8 * τ) := by
      rw [div_le_div_iff₀ hx₂ (by positivity)]
      have := h.far
      rw [h.A_eq] at this
      nlinarith
    calc L / x₂ * (z.1 - x₂) ≤ 1 / (8 * τ) * z.1 := by
          apply mul_le_mul b1 (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  have a8 : B + 1 / 2 ≤ z.1 / (4 * τ) := by
    rw [le_div_iff₀ (by positivity)]
    have := h.far.trans k
    rw [h.A_eq] at this
    nlinarith
  have a9 : (z.1 - τ) / (2 * τ) = 2 * (z.1 / (8 * τ)) + z.1 / (4 * τ) - 1 / 2 := by
    field_simp; ring
  rw [a9]; linarith

/-- **Step 1.** The last knot before `τ` is far from `τ`. -/
theorem cut (h : Block V I X L B G A x₁ x₂ τ b) (hs : IsPart I X p e (u ++ l :: v))
    (hl : l.1 < τ) (hv : ∀ z ∈ v, τ < z.1) (he : v = [] → e = none)
    (hfar : (b : ℝ) + 1 - l.2 + 2 * L < 2 * (V τ - V l.1)) :
    ∃ t, IsPart I X l e (l :: t) ∧ total V (l :: t) < total V (l :: v) := by
  have hlk := hs.mem l (by simp)
  have hl0 := h.nonneg _ hlk.1
  have hlb := h.count_le hlk hl
  have hlb' : (l.2 : ℝ) ≤ b := by exact_mod_cast hlb
  have h1 := hs.tail
  refine ⟨(τ, b + 1) :: v, ⟨?_, rfl, fun q hq => ?_, fun z hz => ?_⟩, ?_⟩
  · refine List.isChain_cons_cons.2 ⟨⟨hl, by change l.2 ≤ b + 1; omega⟩, ?_⟩
    cases v with
    | nil => exact List.isChain_singleton _
    | cons r v =>
      exact List.isChain_cons_cons.2 ⟨⟨hv r (by simp),
        (h.count_right (hs.mem r (by simp)) (hv r (by simp))).1⟩,
        (List.isChain_cons_cons.1 h1.chain).2⟩
  · cases v with
    | nil => rw [he rfl] at hq; simp at hq
    | cons r v => simpa using h1.last q hq
  · simp only [List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact hlk
    · exact h.knot_mem
    · exact hs.mem z (by simp [hz])
  cases v with
  | nil =>
    simp only [total, price, add_zero]
    refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ?_ ?_) (by linarith)
    · push_cast; linarith
    · push_cast; linarith [h.L_pos]
  | cons r v =>
    have hrk := hs.mem r (by simp)
    obtain ⟨r1, r2⟩ := h.count_right hrk (hv r (by simp))
    have hr := hv r (by simp)
    have r1' : ((b + 1 : ℕ) : ℝ) ≤ r.2 := by exact_mod_cast r1
    have key := gain_cut (c₁ := ((b + 1 : ℕ) : ℝ) - l.2) (c₂ := (r.2 : ℝ) - (b + 1 : ℕ))
      (v₁ := V τ - V l.1) (v₂ := V r.1 - V τ) (h₁ := τ - l.1) (h₂ := r.1 - τ) (L := L) (τ := τ)
      (by linarith) (by linarith) (by linarith) h.L_pos.le (by push_cast; linarith) r2 (by linarith)
      (h.slope τ ⟨h.lt.le, h.lt₂.le⟩ r.1 hrk.1 hr.le) (by push_cast; linarith)
    have e : price V l r = (((b + 1 : ℕ) : ℝ) - l.2 + (r.2 - (b + 1 : ℕ))) *
        (((b + 1 : ℕ) : ℝ) - l.2 + (r.2 - (b + 1 : ℕ)) - 2 * (V τ - V l.1 + (V r.1 - V τ))) /
          (τ - l.1 + (r.1 - τ)) := by
      rw [price]; congr 1 <;> ring
    simp only [total]
    rw [e]
    simp only [price] at key ⊢
    linarith

/-- The part beyond `τ`, for step 2. -/
theorem rest_le (h : Block V I X L B G A x₁ x₂ τ b) (hs : IsPart I X p e (u ++ l :: v))
    (hl1 : x₁ ≤ l.1) (hl : l.1 ≤ τ) (hlb : l.2 = b) (hv : ∀ z ∈ v, τ < z.1)
    (hnear : V τ - V l.1 ≤ L + 1) :
    total V ((τ, b + 1) :: v) ≤ total V (l :: v) + (7 * L + 6) / τ := by
  have hτ := h.τ_pos
  have hL := h.L_pos
  cases v with
  | nil => simp only [total]; positivity
  | cons r v =>
    have hrk := hs.mem r (by simp)
    have hr := hv r (by simp)
    obtain ⟨r1, r2⟩ := h.count_right hrk hr
    have r1' : ((b + 1 : ℕ) : ℝ) ≤ r.2 := by exact_mod_cast r1
    have k1 := h.slope τ ⟨h.lt.le, h.lt₂.le⟩ r.1 hrk.1 hr.le
    have k2 := h.slope l.1 ⟨hl1, hl.trans h.lt₂.le⟩ τ (h.mem h.lt.le h.lt₂.le) hl
    have k3 := h.pos
    have key := gain_right (c := (r.2 : ℝ) - (b + 1 : ℕ)) (y := V r.1 - V τ) (y' := V τ - V l.1)
      (h := r.1 - τ) (d := τ - l.1) (L := L) (τ := τ) (by linarith) (by linarith) (by linarith)
      hL.le (by linarith) r2 k1 (by linarith [h.mono hr.le]) hnear
      (by rwa [sub_sub_cancel])
    have e : price V l r = (1 + ((r.2 : ℝ) - (b + 1 : ℕ))) * (1 + ((r.2 : ℝ) - (b + 1 : ℕ)) -
        2 * (V τ - V l.1 + (V r.1 - V τ))) / (τ - l.1 + (r.1 - τ)) := by
      rw [price, hlb]; push_cast; congr 1 <;> ring
    simp only [total]
    rw [e]
    simp only [price] at key ⊢
    linarith

/-- **Step 2.** The last knot before `τ` is close to `τ`. -/
theorem swap (h : Block V I X L B G A x₁ x₂ τ b) (hs : IsPart I X p e (u ++ l :: v))
    (hp : p.1 ≤ x₁) (hl1 : x₁ < l.1) (hl : l.1 ≤ τ) (hlb : l.2 = b) (hv : ∀ z ∈ v, τ < z.1)
    (he : v = [] → e = none) (hnear : V τ - V l.1 ≤ L + 1) :
    ∃ s', IsPart I X p e s' ∧ total V s' < total V (u ++ l :: v) := by
  have hτ := h.τ_pos
  have hL := h.L_pos
  have hB := h.B_nonneg
  have hG := h.G_eq
  have hmass := h.mass
  -- the place `w`
  obtain ⟨w, ⟨hw1, hw2⟩, hw⟩ : ∃ w ∈ Icc x₁ τ, V w = V τ - G / 2 :=
    intermediate_value_Icc h.lt.le h.cont.continuousOn ⟨by linarith, by linarith⟩
  have hwl : w < l.1 := by
    by_contra! k; linarith [h.mono k]
  have hwx : x₁ < w := by
    refine lt_of_le_of_ne hw1 fun k => ?_
    rw [← k] at hw; linarith
  have hwτ : w < τ := hwl.trans_le hl
  have hw0 : 0 < w := h.pos.trans hwx
  have hwI : w ∈ I := h.mem hwx.le (hwτ.le.trans h.lt₂.le)
  have hwk : (w, b) ∈ Gap.knots I X := by
    refine ⟨hwI, ?_, ?_⟩
    · have := FreeCuts.below_mono X hwτ.le
      rwa [h.belowτ] at this
    · have := (FreeCuts.upto_le_below X hwx).trans (FreeCuts.below_le_upto X w)
      rwa [h.upto₁] at this
  -- the last knot `a` up to `w`
  have hc := hs.chain
  obtain ⟨u₁, u₂, hu, hu1, hu2⟩ := split_at w u (List.isChain_append.1 hc).1
  have hpu : p ∈ u₁ := by
    have h1 : p ∈ u ++ l :: v := List.mem_of_mem_head? hs.first
    rw [hu] at h1
    simp only [List.mem_append, List.mem_cons] at h1
    rcases h1 with (h1 | h1) | rfl | h1
    · exact h1
    · linarith [hu2 p h1]
    · linarith
    · linarith [hv p h1, h.lt]
  obtain ⟨u₀, a, rfl⟩ : ∃ u₀ a, u₁ = u₀ ++ [a] := by
    rcases List.eq_nil_or_concat u₁ with rfl | ⟨u₀, a, k⟩
    · simp at hpu
    · exact ⟨u₀, a, by simpa using k⟩
  have hs1 : u ++ l :: v = u₀ ++ a :: (u₂ ++ l :: v) := by rw [hu]; simp
  have hs0 := hs.tail
  rw [hs1] at hs hc ⊢
  have ha : a.1 ≤ w := hu1 a (by simp)
  have hak := hs.mem a (by simp)
  have ha0 := h.nonneg _ hak.1
  have hab := h.count_le hak (ha.trans_lt hwτ)
  have hab' : (a.2 : ℝ) ≤ b := by exact_mod_cast hab
  -- the knots between `a` and `l`
  have hpw := FreeCuts.Notch.chain_iff.1 hc
  have hmid : ∀ z ∈ u₂, w < z.1 ∧ z.1 < l.1 := fun z hz => ⟨hu2 z hz, by
    have h1 := List.pairwise_append.1 (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).2
    exact (h1.2.2 z hz l (by simp)).1⟩
  have hzero : total V (u₂ ++ [l]) = 0 := by
    refine total_const (b := b) _ fun z hz => ?_
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · obtain ⟨k1, k2⟩ := hmid z hz
      exact h.count_eq (hs.mem z (by simp [hz])) (by linarith) (by linarith)
    · exact hlb
  -- the first bin
  obtain ⟨k, hkm, hk1, hk2, hk3⟩ : ∃ k : Knot, k.1 ∈ I ∧ w < k.1 ∧ k.2 = b ∧
      total V (a :: (u₂ ++ l :: v)) = price V a k + total V (l :: v) := by
    cases u₂ with
    | nil => exact ⟨l, (hs.mem l (by simp)).1, hwl, hlb, rfl⟩
    | cons k u₂ =>
      obtain ⟨k1, k2⟩ := hmid k (by simp)
      refine ⟨k, (hs.mem k (by simp)).1, k1, h.count_eq (hs.mem k (by simp)) (by linarith) (by linarith), ?_⟩
      rw [List.cons_append, total, ← List.cons_append, total_append, hzero, zero_add]
  have hrest := h.rest_le (u := []) hs0 hl1.le hl hlb hv hnear
  -- the bin between `w` and `τ`
  have hnew (y : ℝ) (hy : y < τ) (hy0 : 0 ≤ y) (hyV : V τ - V y = G / 2) :
      price V (y, b) (τ, b + 1) ≤ -((G - 1) / τ) := by
    simp only [price]
    rw [hyV, ← neg_div]
    push_cast
    rw [show ((b : ℝ) + 1 - b) * (b + 1 - b - 2 * (G / 2)) = -(G - 1) by ring]
    rw [neg_div, neg_div, neg_le_neg_iff]
    have : 0 ≤ G - 1 := by linarith
    gcongr
    linarith
  have hlt : (7 * L + 6) / τ < (G - 1) / τ := by gcongr; linarith
  have chainτ : Steps ((τ, b + 1) :: v) := by
    cases v with
    | nil => exact List.isChain_singleton _
    | cons r v =>
      refine List.isChain_cons_cons.2 ⟨⟨hv r (by simp),
        (h.count_right (hs.mem r (by simp)) (hv r (by simp))).1⟩, ?_⟩
      have : Steps ((u₀ ++ a :: (u₂ ++ [l])) ++ r :: v) := by simpa using hc
      exact (List.isChain_split.1 this).2
  have lastv (q) (hq : q ∈ e) : v.getLast? = some q := by
    have := hs.last q hq
    cases v with
    | nil => rw [he rfl] at hq; simp at hq
    | cons r v =>
      rw [show u₀ ++ a :: (u₂ ++ l :: r :: v) = (u₀ ++ a :: (u₂ ++ [l])) ++ r :: v by simp,
        List.getLast?_append_cons] at this
      exact this
  have memv (z) (hz : z ∈ v) : z ∈ Gap.knots I X := hs.mem z (by simp [hz])
  rcases ha.eq_or_lt with haw | haw
  · -- `w` is a knot
    have hab2 : a.2 = b := h.count_eq hak (by linarith) (by linarith)
    refine ⟨u₀ ++ a :: (τ, b + 1) :: v, hs.splice ⟨List.isChain_cons_cons.2
      ⟨⟨by simp only; linarith, by simp only; omega⟩, chainτ⟩, rfl, fun q hq => ?_, fun z hz => ?_⟩, ?_⟩
    · have := lastv q hq
      cases v with
      | nil => simp at this
      | cons r v => simpa using this
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      exacts [hak, h.knot_mem, memv z hz]
    rw [total_append, total_append V a (u₂ ++ l :: v), hk3, total]
    have e1 : price V a k = 0 := by rw [price, hk2, hab2]; simp
    have e2 := hnew w hwτ hw0.le (by linarith)
    have e3 : a = (w, b) := Prod.ext haw hab2
    rw [e1, e3]
    linarith
  · refine ⟨u₀ ++ a :: (w, b) :: (τ, b + 1) :: v, hs.splice ⟨List.isChain_cons_cons.2
      ⟨⟨haw, hab⟩, List.isChain_cons_cons.2 ⟨⟨hwτ, by simp⟩, chainτ⟩⟩, rfl, fun q hq => ?_,
        fun z hz => ?_⟩, ?_⟩
    · have := lastv q hq
      cases v with
      | nil => simp at this
      | cons r v => simpa using this
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | rfl | hz
      exacts [hak, hwk, h.knot_mem, memv z hz]
    rw [total_append, total_append V a (u₂ ++ l :: v), hk3, total, total]
    have e2 := hnew w hwτ hw0.le (by linarith)
    have hkI := h.slope w ⟨hwx.le, hwτ.le.trans h.lt₂.le⟩ _ hkm hk1.le
    have e1 : price V a (w, b) ≤ price V a k := by
      have g := gain_empty (c := (b : ℝ) - a.2) (v₁ := V w - V a.1) (v₂ := V k.1 - V w)
        (h₁ := w - a.1) (h₂ := k.1 - w) (M := L / w) (by linarith) (by linarith) (by linarith)
        hkI ?_
      · have e : price V a k = ((b : ℝ) - a.2) * (b - a.2 - 2 * (V w - V a.1 + (V k.1 - V w))) /
            (w - a.1 + (k.1 - w)) := by
          rw [price, hk2]; congr 1 <;> ring
        rw [e]; exact g
      · rcases lt_or_ge x₁ a.1 with c | c
        · left; rw [h.count_eq hak c.le (by linarith)]; ring
        · right
          have g1 := h.count_left hak c
          have g2 : L / w * (w - a.1) ≤ L := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hw0]; nlinarith
          have g3 := h.mono c
          linarith
    linarith

/-- **The knot.** -/
theorem knot (h : Block V I X L B G A x₁ x₂ τ b) (hs : Opt V I X p e s) (hp : p.1 ≤ x₁)
    (he : ∀ q ∈ e, x₂ ≤ q.1) : (τ, b + 1) ∈ s := by
  by_contra hno
  have hG := h.G_eq
  have hL := h.L_pos
  have hB := h.B_nonneg
  have hmass := h.mass
  obtain ⟨u', v, rfl, hu, hv⟩ := split_at τ s hs.1.chain
  have hpu : p ∈ u' := by
    rcases List.mem_append.1 (List.mem_of_mem_head? hs.1.first) with k | k
    · exact k
    · linarith [hv p k, h.lt]
  obtain ⟨u, l, rfl⟩ : ∃ u l, u' = u ++ [l] := by
    rcases List.eq_nil_or_concat u' with rfl | ⟨u, l, k⟩
    · simp at hpu
    · exact ⟨u, l, by simpa using k⟩
  have e1 : u ++ [l] ++ v = u ++ l :: v := by simp
  rw [e1] at hs hno
  have hl : l.1 ≤ τ := hu l (by simp)
  have hlk := hs.1.mem l (by simp)
  have hnil : v = [] → e = none := by
    rintro rfl
    cases e with
    | none => rfl
    | some q =>
      have h1 := hs.1.last q rfl
      rw [List.getLast?_append_cons, List.getLast?_singleton, Option.some_inj] at h1
      subst h1
      linarith [he l rfl, h.lt₂]
  have near (hl1 : x₁ < l.1) (hlb : l.2 = b) (hd : V τ - V l.1 ≤ L + 1) : False := by
    obtain ⟨s', a1, a2⟩ := h.swap hs.1 hp hl1 hl hlb hv hnil hd
    exact absurd (hs.2 s' a1) (not_le.2 a2)
  rcases hl.eq_or_lt with hlτ | hlτ
  · refine near (hlτ ▸ h.lt) ?_ (by rw [hlτ]; linarith)
    have a1 : below X l.1 ≤ l.2 := hlk.2.1
    have a2 : l.2 ≤ upto X l.1 := hlk.2.2
    rw [hlτ, h.belowτ] at a1
    rw [hlτ, h.uptoτ] at a2
    by_contra k
    have : l = (τ, b + 1) := Prod.ext hlτ (by simp only; omega)
    exact hno (by simp [this])
  · by_cases hfar : (b : ℝ) + 1 - l.2 + 2 * L < 2 * (V τ - V l.1)
    · obtain ⟨t, a1, a2⟩ := h.cut hs.1 hlτ hv hnil hfar
      exact absurd (hs.tail a1) (not_le.2 a2)
    · have hl1 : x₁ < l.1 := by
        by_contra! k
        have := h.count_left hlk k
        have := h.mono k
        linarith
      have hlb := h.count_eq hlk hl1.le hlτ
      rw [hlb] at hfar
      exact near hl1 hlb (by linarith)

end Block

/-! ## The mass of a density -/

variable {f : ℝ → ℝ} {n : ℕ}

theorem Slow.antitone (h : Slow f I) {x y : ℝ} (hf : Density f) (hx : x ∈ I) (hy : y ∈ I) (h0 : 0 < x)
    (hxy : x ≤ y) : f y ≤ f x := by
  have h1 := h.fall x hx y hy h0 hxy
  have h2 : x ^ (7 / 8 : ℝ) ≤ y ^ (7 / 8 : ℝ) := Real.rpow_le_rpow h0.le hxy (by norm_num)
  have h3 : 0 < x ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos h0 _
  have h4 := mul_le_mul_of_nonneg_left h2 (hf.nonneg y)
  exact le_of_mul_le_mul_right (h4.trans h1) h3

theorem continuous_mass (hf : Density f) (n : ℕ) : Continuous (mass f n) :=
  (intervalIntegral.continuous_primitive (fun _ _ => hf.integrable.intervalIntegrable) 0).const_mul _

theorem Slow.slope (h : Slow f I) (hf : Density f) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (h0 : 0 < x)
    (hxy : x ≤ y) (hl : lam f n x ≤ L) : mass f n y - mass f n x ≤ L / x * (y - x) := by
  have h1 : ∫ t in x..y, f t ≤ f x * (y - x) := by
    have := intervalIntegral.integral_mono_on hxy hf.integrable.intervalIntegrable
      (intervalIntegrable_const (c := f x)) fun t ht =>
        h.antitone hf hx (h.interval.out hx hy ht) h0 ht.1
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have h2 : n * f x ≤ L / x := by
    rw [le_div_iff₀ h0]; rw [lam] at hl; linarith
  rw [mass_sub hf]
  calc (n : ℝ) * ∫ t in x..y, f t ≤ n * (f x * (y - x)) := by gcongr
    _ = n * f x * (y - x) := by ring
    _ ≤ _ := by gcongr

/-- **The knot in a sparse block.** -/
theorem sparseKnot : SparseKnot := by
  intro L B hL hB
  refine ⟨8 * L + 2 * B + 8, 8 * L + 4 * B + 4, by linarith, by linarith,
    fun f I n m X x₁ x₂ i hf hI hX h1 h2 h0 hlam hi hone hG hA hleft hright p e s hs hp he _ => ?_⟩
  have up := Zone.Parts.upto_eq hX i
  have eq₁ : below X x₁ = below X (X i) := by
    refine le_antisymm (FreeCuts.below_mono X hi.1.le) (Finset.card_le_card fun j hj => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra! k
    have := hone j ⟨k, hj.le.trans hi.2.le⟩
    rw [this] at hj
    exact lt_irrefl _ hj
  have eq₂ : upto X x₂ = upto X (X i) := by
    refine le_antisymm (Finset.card_le_card fun j hj => ?_)
      ((FreeCuts.upto_le_below X hi.2).trans (FreeCuts.below_le_upto X _))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra! k
    have := hone j ⟨hi.1.le.trans k.le, hj⟩
    rw [this] at k
    exact lt_irrefl _ k
  have hb : Block (mass f n) I X L B (8 * L + 2 * B + 8) (8 * L + 4 * B + 4) x₁ x₂ (X i)
      (below X (X i)) := by
    refine ⟨mass_mono hf n, continuous_mass hf n, hI.interval, hI.nonneg, h0, hi.1, h1, h2,
      fun x hx y hy hxy => ?_, hL, hB, rfl, rfl, eq₁, ?_, rfl, up, eq₂.trans up, hG, hA, hleft,
      hright⟩
    · exact hI.slope hf (hI.interval.out h1 h2 hx) hy (h0.trans_le hx.1) hxy (hlam x hx)
    · refine le_antisymm (FreeCuts.upto_le_below X hi.1) ?_
      rw [← eq₁]; exact FreeCuts.below_le_upto X x₁
  rw [up]
  exact hb.knot hs hp he

end TameBins.Edge
