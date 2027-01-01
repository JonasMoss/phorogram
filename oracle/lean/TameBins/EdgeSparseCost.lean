module

public import TameBins.EdgeInterface
import Mathlib.Tactic

/-!
# The knot in a sparse block: costs

The comparisons of costs for `SparseKnot` (Lemma 6 of
`oracle/notes/tame-variance-soft.md`), in numbers, and the
tools for lists of knots with the least total price. A bin with `c` observations, the mass `v` and the
length `h` costs `c (c - 2 v) / h`.
-/

open Set
noncomputable section
@[expose] public section
namespace TameBins.Edge
open FreeCuts (Knot below upto)

variable {V : ℝ → ℝ} {I : Set ℝ} {m b : ℕ} {X : Fin m → ℝ} {p q z a : Knot} {e : Option Knot}
  {s t t' u v : List Knot}

/-! ## Numbers -/

/-- The gain of a cut is a product of two factors. -/
theorem cut_eq {c₁ c₂ v₁ v₂ h₁ h₂ : ℝ} (h1 : 0 < h₁) (h2 : 0 < h₂) :
    (c₁ + c₂) * (c₁ + c₂ - 2 * (v₁ + v₂)) / (h₁ + h₂) -
      (c₁ * (c₁ - 2 * v₁) / h₁ + c₂ * (c₂ - 2 * v₂) / h₂) =
    h₁ * h₂ / (h₁ + h₂) * ((c₁ / h₁ - c₂ / h₂) *
      (2 * (v₁ / h₁ - v₂ / h₂) - (c₁ / h₁ - c₂ / h₂))) := by
  field_simp; ring

/-- A cut with a gain: the left part is higher, and the masses differ more than half as much. -/
theorem cut_lt {c₁ c₂ v₁ v₂ h₁ h₂ : ℝ} (h1 : 0 < h₁) (h2 : 0 < h₂) (hc : c₂ / h₂ < c₁ / h₁)
    (hv : c₁ / h₁ - c₂ / h₂ < 2 * (v₁ / h₁ - v₂ / h₂)) :
    c₁ * (c₁ - 2 * v₁) / h₁ + c₂ * (c₂ - 2 * v₂) / h₂ <
      (c₁ + c₂) * (c₁ + c₂ - 2 * (v₁ + v₂)) / (h₁ + h₂) := by
  have := cut_eq (c₁ := c₁) (c₂ := c₂) (v₁ := v₁) (v₂ := v₂) h1 h2
  have h3 : 0 < h₁ * h₂ / (h₁ + h₂) * ((c₁ / h₁ - c₂ / h₂) *
      (2 * (v₁ / h₁ - v₂ / h₂) - (c₁ / h₁ - c₂ / h₂))) :=
    mul_pos (by positivity) (mul_pos (sub_pos.2 hc) (sub_pos.2 hv))
  linarith

/-- Step 1: the cut just beyond the observation at `τ`. The left part has the length `h₁ ≤ τ` and the
right part few observations. -/
theorem gain_cut {c₁ c₂ v₁ v₂ h₁ h₂ L τ : ℝ} (h1 : 0 < h₁) (h2 : 0 < h₂) (hτ : h₁ ≤ τ) (hL : 0 ≤ L)
    (h3 : 1 ≤ c₁) (h4 : c₂ ≤ h₂ / (2 * τ)) (h0 : 0 ≤ c₂) (h5 : v₂ ≤ L / τ * h₂)
    (h6 : c₁ + 2 * L < 2 * v₁) : c₁ * (c₁ - 2 * v₁) / h₁ + c₂ * (c₂ - 2 * v₂) / h₂ <
      (c₁ + c₂) * (c₁ + c₂ - 2 * (v₁ + v₂)) / (h₁ + h₂) := by
  have hτ0 := h1.trans_le hτ
  have a1 : 1 / τ ≤ c₁ / h₁ := by gcongr
  have a2 : c₂ / h₂ ≤ 1 / (2 * τ) := by
    rw [div_le_iff₀ h2]; calc c₂ ≤ h₂ / (2 * τ) := h4
      _ = _ := by ring
  have a3 : 1 / (2 * τ) < 1 / τ := by gcongr; linarith
  have a4 : v₂ / h₂ ≤ L / h₁ := by
    refine ((div_le_iff₀ h2).2 h5).trans ?_
    gcongr
  have a5 : 0 ≤ c₂ / h₂ := by positivity
  refine cut_lt h1 h2 (by linarith) ?_
  have a6 : (c₁ + 2 * L) / h₁ < 2 * v₁ / h₁ := by gcongr
  have a7 : (c₁ + 2 * L) / h₁ = c₁ / h₁ + 2 * (L / h₁) := by ring
  have a8 : 2 * v₁ / h₁ = 2 * (v₁ / h₁) := by ring
  linarith

/-- An empty part can be cut off. -/
theorem gain_empty {c v₁ v₂ h₁ h₂ M : ℝ} (h1 : 0 < h₁) (h2 : 0 < h₂) (hc : 0 ≤ c)
    (h5 : v₂ ≤ M * h₂) (h6 : c = 0 ∨ c + 2 * (M * h₁) ≤ 2 * v₁) :
    c * (c - 2 * v₁) / h₁ ≤ c * (c - 2 * (v₁ + v₂)) / (h₁ + h₂) := by
  rcases h6 with rfl | h6
  · simp
  have e := cut_eq (c₁ := c) (c₂ := 0) (v₁ := v₁) (v₂ := v₂) h1 h2
  have h3 : 0 ≤ h₁ * h₂ / (h₁ + h₂) * ((c / h₁ - 0 / h₂) *
      (2 * (v₁ / h₁ - v₂ / h₂) - (c / h₁ - 0 / h₂))) := by
    have a1 : v₂ / h₂ ≤ M := (div_le_iff₀ h2).2 h5
    have a2 : (c + 2 * (M * h₁)) / h₁ ≤ 2 * v₁ / h₁ := by gcongr
    have a3 : (c + 2 * (M * h₁)) / h₁ = c / h₁ + 2 * M := by field_simp
    have a4 : 2 * v₁ / h₁ = 2 * (v₁ / h₁) := by ring
    have a5 : 0 ≤ c / h₁ := by positivity
    refine mul_nonneg (by positivity) (mul_nonneg (by simpa using a5) ?_)
    rw [zero_div]; linarith
  simp only [zero_mul, zero_div, add_zero] at e h3
  linarith

/-- Step 2: the bin with the observation `τ` at its left end, or close to it, against the bin that
starts just beyond `τ`. Here `d` is the distance of `τ` from the old left end. -/
theorem gain_right {c y y' h d L τ : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hdτ : d < τ) (hL : 0 ≤ L)
    (h0 : 0 ≤ c) (h4 : c ≤ h / (2 * τ)) (h5 : y ≤ L / τ * h) (hy : 0 ≤ y)
    (h6 : y' ≤ L + 1) (h7 : y' ≤ L / (τ - d) * d) :
    c * (c - 2 * y) / h - (1 + c) * (1 + c - 2 * (y' + y)) / (d + h) ≤ (7 * L + 6) / τ := by
  have hτ : 0 < τ := hd.trans_lt hdτ
  have hs : 0 < d + h := by linarith
  have e : c * (c - 2 * y) / h - (1 + c) * (1 + c - 2 * (y' + y)) / (d + h) =
      c ^ 2 * d / (h * (d + h)) - 2 * c * y * d / (h * (d + h)) - (1 + 2 * c) / (d + h) +
        2 * y / (d + h) + 2 * y' / (d + h) + 2 * c * y' / (d + h) := by
    field_simp; ring
  have b1 : c ^ 2 * d / (h * (d + h)) ≤ 1 / τ := by
    rw [div_le_div_iff₀ (by positivity) hτ]
    have k1 : c * (2 * τ) ≤ h := by rwa [le_div_iff₀ (by positivity)] at h4
    have k2 : (c * τ) * (c * d) ≤ h * h := by
      apply mul_le_mul (by nlinarith) (by nlinarith) (by positivity) hh.le
    nlinarith [mul_nonneg hh.le hd]
  have b2 : 0 ≤ 2 * c * y * d / (h * (d + h)) := by positivity
  have b3 : 0 ≤ (1 + 2 * c) / (d + h) := by positivity
  have b4 : 2 * y / (d + h) ≤ 2 * L / τ := by
    rw [div_le_iff₀ hs]
    have : 0 ≤ L / τ * d := by positivity
    calc 2 * y ≤ 2 * (L / τ * h) := by gcongr
      _ ≤ 2 * (L / τ * h) + 2 * (L / τ * d) := by linarith
      _ = _ := by ring
  have b5 : 2 * y' / (d + h) ≤ 4 * (L + 1) / τ := by
    rw [div_le_iff₀ hs]
    rcases le_total (τ / 2) d with k | k
    · calc 2 * y' ≤ 2 * (L + 1) := by gcongr
        _ = 4 * (L + 1) / τ * (τ / 2) := by field_simp; ring
        _ ≤ _ := by gcongr; linarith
    · have k1 : L / (τ - d) ≤ 2 * L / τ := by
        rw [div_le_div_iff₀ (by linarith) hτ]; nlinarith
      calc 2 * y' ≤ 2 * (2 * L / τ * d) := by
            have := h7.trans (mul_le_mul_of_nonneg_right k1 hd); linarith
        _ = 4 * L / τ * d := by ring
        _ ≤ 4 * (L + 1) / τ * (d + h) := by gcongr <;> linarith
  have b6 : 2 * c * y' / (d + h) ≤ (L + 1) / τ := by
    rw [div_le_div_iff₀ hs hτ]
    have k1 : c * (2 * τ) ≤ h := by rwa [le_div_iff₀ (by positivity)] at h4
    calc 2 * c * y' * τ = y' * (c * (2 * τ)) := by ring
      _ ≤ (L + 1) * (d + h) := by gcongr; linarith
  rw [e]
  have : (7 * L + 6) / τ = 1 / τ + 2 * L / τ + 4 * (L + 1) / τ + (L + 1) / τ := by ring
  linarith

/-! ## Lists -/

theorem total_append (V : ℝ → ℝ) (p : Knot) (v : List Knot) : ∀ u : List Knot,
    total V (u ++ p :: v) = total V (u ++ [p]) + total V (p :: v)
  | [] => by simp [total]
  | [a] => by simp [total]
  | a :: b :: u => by
    have := total_append V p v (b :: u)
    simp only [List.cons_append, total] at this ⊢
    linarith

theorem total_const : ∀ s : List Knot, (∀ z ∈ s, z.2 = b) → total V s = 0
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: s, h => by
    rw [total, total_const (q :: s) fun z hz => h z (by simp [hz]), price, h p (by simp),
      h q (by simp)]
    simp

/-- The end of a list can be replaced. -/
theorem IsPart.splice (h : IsPart I X p e (u ++ a :: t)) (h' : IsPart I X a e (a :: t')) :
    IsPart I X p e (u ++ a :: t') := by
  refine ⟨List.isChain_split.2 ⟨(List.isChain_split.1 h.chain).1, h'.chain⟩, ?_, fun q hq => ?_,
    fun z hz => ?_⟩
  · have := h.first; cases u <;> simpa using this
  · have := h'.last q hq
    rwa [List.getLast?_append_cons]
  · rcases List.mem_append.1 hz with hz | hz
    · exact h.mem z (by simp [hz])
    · exact h'.mem z hz

theorem IsPart.tail (h : IsPart I X p e (u ++ a :: t)) : IsPart I X a e (a :: t) :=
  ⟨(List.isChain_split.1 h.chain).2, rfl, fun q hq => by
    rw [← h.last q hq, List.getLast?_append_cons], fun z hz => h.mem z (by simp [hz])⟩

/-- The end of a best list is best. -/
theorem Opt.tail (h : Opt V I X p e (u ++ a :: t)) (h' : IsPart I X a e (a :: t')) :
    total V (a :: t) ≤ total V (a :: t') := by
  have := h.2 _ (h.1.splice h')
  rw [total_append, total_append V a t'] at this
  linarith

/-- The knots up to `x` and those beyond `x`. -/
theorem split_at (x : ℝ) : ∀ s : List Knot, Steps s →
    ∃ u v, s = u ++ v ∧ (∀ z ∈ u, z.1 ≤ x) ∧ ∀ z ∈ v, x < z.1
  | [], _ => ⟨[], [], by simp⟩
  | p :: s, h => by
    by_cases hp : p.1 ≤ x
    · obtain ⟨u, v, rfl, h1, h2⟩ := split_at x s (List.IsChain.of_cons h)
      exact ⟨p :: u, v, rfl, List.forall_mem_cons.2 ⟨hp, h1⟩, h2⟩
    · refine ⟨[], p :: s, rfl, by simp, fun z hz => ?_⟩
      have h1 := List.pairwise_cons.1 (FreeCuts.Notch.chain_iff.1 h)
      rcases List.mem_cons.1 hz with rfl | hz
      · exact not_le.1 hp
      · exact (not_le.1 hp).trans (h1.1 z hz).1

end TameBins.Edge
