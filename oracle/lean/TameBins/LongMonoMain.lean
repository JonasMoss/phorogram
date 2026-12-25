module

public import TameBins.LongMonoProb
import Mathlib.Tactic

/-!
# No long bins for a monotone density

Lemma 4 of `oracle/notes/tame-variance-soft.md`. Let `f` be monotone on the interval `I`, and `[α,β] ⊆ I`
a stretch with the slope `s`. On the event `Tame`, which fails with a probability of at most
`C exp (-c H³)` (`tame`), a bin over `[α,β]` with both ends in `I` can be cut in the middle with a fixed
gain. `Tame.gain` and `Tame.last` (one end is infinite) are for samples of any size, on the scale of
the counts. `Tame.short` is for near histograms of exactly `n` observations.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TameBins.Long
open FreeCuts (Knot below upto loss binLoss)
open FreeCuts.Notch (chain_iff)
open Gap (at' IsCore isCore_iff)
open Rigid (IsSeg)
open OracleCount (Batch draw)

variable {n m : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {w : Batch} {α β φ s θ ε : ℝ} {I D : Set ℝ}
  {y q z p p' : Knot} {s₁ s₂ : List Knot}

/-! ## Samples of any size -/

/-- The numbers for the part of a bin between the middle and a knot. -/
theorem Tame.parts (hw : Tame f n I α β θ w) (h : MonoStretch f I α β φ s) (hf : Density f) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧
      (∀ y : Knot, below w.2 y.1 ≤ y.2 ∧ y.2 ≤ upto w.2 y.1 → y.1 ∈ I → y.1 ≤ α →
        n * bend f (mid α β) y.1 = σ * (n * f (mid α β) * (mid α β - y.1) -
          n * ∫ x in y.1..mid α β, f x) ∧
        n * (s * (β - α) / 8) * (mid α β - y.1) ≤ n * bend f (mid α β) y.1 ∧
        |(below w.2 (mid α β) - y.2 : ℝ) - n * ∫ x in y.1..mid α β, f x| ≤
          θ * (n * bend f (mid α β) y.1)) ∧
      ∀ q : Knot, below w.2 q.1 ≤ q.2 ∧ q.2 ≤ upto w.2 q.1 → q.1 ∈ I → β ≤ q.1 →
        n * bend f (mid α β) q.1 = σ * ((n * ∫ x in mid α β..q.1, f x) -
          n * f (mid α β) * (q.1 - mid α β)) ∧
        n * (s * (β - α) / 8) * (q.1 - mid α β) ≤ n * bend f (mid α β) q.1 ∧
        |(q.2 - below w.2 (mid α β) : ℝ) - n * ∫ x in mid α β..q.1, f x| ≤
          θ * (n * bend f (mid α β) q.1) := by
  obtain ⟨c1, c2⟩ := mid_mem h.lt
  obtain ⟨σ, hσ, hr, hl⟩ := h.mass hf
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨σ, hσ2, fun y hy hyI h1 => ⟨?_, ?_, ?_⟩, fun q hq hqI h2 => ⟨?_, ?_, ?_⟩⟩
  · rw [hl _ hyI (by linarith)]; linear_combination (-(n * bend f (mid α β) y.1)) * hσ2
  · have b := mul_le_mul_of_nonneg_left (h.bend_ge hf hyI (.inl h1)) (n.cast_nonneg (α := ℝ))
    rw [abs_of_nonpos (by linarith)] at b; linarith
  · have k := hw _ hyI (.inl h1) _ hy.1 hy.2
    rw [miss, intervalIntegral.integral_symm, ← abs_neg] at k
    convert k using 2; ring
  · rw [hr _ hqI (by linarith)]; linear_combination (-(n * bend f (mid α β) q.1)) * hσ2
  · have b := mul_le_mul_of_nonneg_left (h.bend_ge hf hqI (.inr h2)) (n.cast_nonneg (α := ℝ))
    rw [abs_of_nonneg (by linarith)] at b; linarith
  · have k := hw _ hqI (.inr h2) _ hq.1 hq.2
    rwa [miss] at k

/-- **The gain of the cut in the middle**, for two knots `y` and `q` with allowed counts. A bin with `c`
observations, the expected count `v` and the length `h` costs `c (c - 2 v) / h`. -/
theorem Tame.gain (hw : Tame f n I α β θ w) (h : MonoStretch f I α β φ s) (hf : Density f)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hy : below w.2 y.1 ≤ y.2 ∧ y.2 ≤ upto w.2 y.1)
    (hq : below w.2 q.1 ≤ q.2 ∧ q.2 ≤ upto w.2 q.1) (hyI : y.1 ∈ I) (hqI : q.1 ∈ I)
    (h1 : y.1 ≤ α) (h2 : β ≤ q.1) :
    ((below w.2 (mid α β) : ℝ) - y.2) * ((below w.2 (mid α β) - y.2) -
        2 * (n * ∫ x in y.1..mid α β, f x)) / (mid α β - y.1) +
      ((q.2 : ℝ) - below w.2 (mid α β)) * ((q.2 - below w.2 (mid α β)) -
        2 * (n * ∫ x in mid α β..q.1, f x)) / (q.1 - mid α β) +
      4 * (1 - θ ^ 2) * (n ^ 2 * room α β s) ≤
    ((q.2 : ℝ) - y.2) * ((q.2 - y.2) - 2 * (n * ∫ x in y.1..q.1, f x)) / (q.1 - y.1) := by
  have hs := h.slope_pos
  have hlt : 0 < β - α := sub_pos.2 h.lt
  obtain ⟨σ, hσ, hl, hr⟩ := hw.parts h hf
  obtain ⟨a1, a2, a3⟩ := hl y hy hyI h1
  obtain ⟨b1, b2, b3⟩ := hr q hq hqI h2
  rw [a1] at a2 a3
  rw [b1] at b2 b3
  have key := cut_gain (x₀ := (β - α) / 2) (by linarith) (by unfold mid; linarith)
    (by unfold mid; linarith) hσ (by positivity) hθ hθ1 a2 b2 a3 b3
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.integrable.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi y.1 (mid α β)) (hi _ q.1)]
  have e1 : 4 * (1 - θ ^ 2) * (n ^ 2 * room α β s) =
      2 * (1 - θ ^ 2) * (n * (s * (β - α) / 8)) ^ 2 * ((β - α) / 2) := by rw [room]; ring
  rw [e1]
  convert key using 2 <;> ring

theorem one_part {c v h k x₀ : ℝ} (h0 : 0 < x₀) (h1 : x₀ ≤ h) (hk : 0 ≤ k) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (a : k * h ≤ v) (b : |c - v| ≤ θ * v) :
    c * (c - 2 * v) / h + (1 - θ ^ 2) * k ^ 2 * x₀ ≤ 0 := by
  have hh := h0.trans_le h1
  have hv : 0 ≤ v := (mul_nonneg hk hh.le).trans a
  have e := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs, mul_pow] at e
  have e2 := pow_le_pow_left₀ (by positivity) a 2
  have hθ2 : 0 ≤ 1 - θ ^ 2 := by nlinarith
  have e3 : c * (c - 2 * v) ≤ -((1 - θ ^ 2) * (k * h) ^ 2) := by
    have := mul_le_mul_of_nonneg_left e2 hθ2
    linarith
  have e4 : c * (c - 2 * v) / h ≤ -((1 - θ ^ 2) * k ^ 2 * h) := by
    rw [div_le_iff₀ hh]; linarith
  have : (1 - θ ^ 2) * k ^ 2 * x₀ ≤ (1 - θ ^ 2) * k ^ 2 * h := by gcongr
  linarith

/-- **An infinite last bin.** If `f` decreases on `I`, the part between a knot and the middle has a cost
below zero, so the bin `[y,∞)`, with the cost zero, can be cut. -/
theorem Tame.last (hw : Tame f n I α β θ w) (h : MonoStretch f I α β φ s) (hf : Density f)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hd : AntitoneOn f I)
    (hy : below w.2 y.1 ≤ y.2 ∧ y.2 ≤ upto w.2 y.1) (hyI : y.1 ∈ I) (h1 : y.1 ≤ α) :
    ((below w.2 (mid α β) : ℝ) - y.2) * ((below w.2 (mid α β) - y.2) -
        2 * (n * ∫ x in y.1..mid α β, f x)) / (mid α β - y.1) +
      2 * (1 - θ ^ 2) * (n ^ 2 * room α β s) ≤ 0 := by
  have hs := h.slope_pos
  have hlt : 0 < β - α := sub_pos.2 h.lt
  obtain ⟨c1, c2⟩ := mid_mem h.lt
  obtain ⟨σ, hσ, hl, -⟩ := hw.parts h hf
  obtain ⟨-, a2, a3⟩ := hl y hy hyI h1
  have hyp : y.1 ≤ mid α β := by linarith
  have hp := h.mem_mid
  have hb : bend f (mid α β) y.1 ≤ ∫ x in y.1..mid α β, f x := by
    rw [bend, intervalIntegral.integral_symm, abs_neg, abs_of_nonneg
      (intervalIntegral.integral_nonneg hyp fun _ _ => abs_nonneg _)]
    refine intervalIntegral.integral_mono_on hyp
      ((hf.integrable.intervalIntegrable.sub intervalIntegrable_const).abs)
      hf.integrable.intervalIntegrable fun x hx => ?_
    have := hd (h.interval.out hyI hp hx) hp hx.2
    rw [abs_of_nonneg (by linarith)]; linarith [hf.nonneg (mid α β)]
  have hb' := mul_le_mul_of_nonneg_left hb (n.cast_nonneg (α := ℝ))
  have key := one_part (x₀ := (β - α) / 2) (by linarith)
    (show (β - α) / 2 ≤ mid α β - y.1 by unfold mid; linarith)
    (show 0 ≤ n * (s * (β - α) / 8) by positivity) hθ hθ1 (a2.trans hb')
    (a3.trans (mul_le_mul_of_nonneg_left hb' hθ))
  have e1 : 2 * (1 - θ ^ 2) * (n ^ 2 * room α β s) =
      (1 - θ ^ 2) * (n * (s * (β - α) / 8)) ^ 2 * ((β - α) / 2) := by rw [room]; ring
  rw [e1]; exact key

/-- **An infinite first bin**, if `f` increases on `I`. -/
theorem Tame.first (hw : Tame f n I α β θ w) (h : MonoStretch f I α β φ s) (hf : Density f)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hd : MonotoneOn f I)
    (hq : below w.2 q.1 ≤ q.2 ∧ q.2 ≤ upto w.2 q.1) (hqI : q.1 ∈ I) (h2 : β ≤ q.1) :
    ((q.2 : ℝ) - below w.2 (mid α β)) * ((q.2 - below w.2 (mid α β)) -
        2 * (n * ∫ x in mid α β..q.1, f x)) / (q.1 - mid α β) +
      2 * (1 - θ ^ 2) * (n ^ 2 * room α β s) ≤ 0 := by
  have hs := h.slope_pos
  have hlt : 0 < β - α := sub_pos.2 h.lt
  obtain ⟨c1, c2⟩ := mid_mem h.lt
  obtain ⟨σ, hσ, -, hr⟩ := hw.parts h hf
  obtain ⟨-, a2, a3⟩ := hr q hq hqI h2
  have hyp : mid α β ≤ q.1 := by linarith
  have hp := h.mem_mid
  have hb : bend f (mid α β) q.1 ≤ ∫ x in mid α β..q.1, f x := by
    rw [bend, abs_of_nonneg (intervalIntegral.integral_nonneg hyp fun _ _ => abs_nonneg _)]
    refine intervalIntegral.integral_mono_on hyp
      ((hf.integrable.intervalIntegrable.sub intervalIntegrable_const).abs)
      hf.integrable.intervalIntegrable fun x hx => ?_
    have := hd hp (h.interval.out hp hqI hx) hx.1
    rw [abs_of_nonneg (by linarith)]; linarith [hf.nonneg (mid α β)]
  have hb' := mul_le_mul_of_nonneg_left hb (n.cast_nonneg (α := ℝ))
  have key := one_part (x₀ := (β - α) / 2) (by linarith)
    (show (β - α) / 2 ≤ q.1 - mid α β by unfold mid; linarith)
    (show 0 ≤ n * (s * (β - α) / 8) by positivity) hθ hθ1 (a2.trans hb')
    (a3.trans (mul_le_mul_of_nonneg_left hb' hθ))
  have e1 : 2 * (1 - θ ^ 2) * (n ^ 2 * room α β s) =
      (1 - θ ^ 2) * (n * (s * (β - α) / 8)) ^ 2 * ((β - α) / 2) := by rw [room]; ring
  rw [e1]; exact key

/-! ## Exactly `n` observations -/

theorem bin_cost (f : ℝ → ℝ) (hn : 0 < n) (h : y.1 < q.1) : (n:ℝ) ^ 2 * binLoss f n y q =
    ((q.2 : ℝ) - y.2) * ((q.2 - y.2) - 2 * (n * ∫ x in y.1..q.1, f x)) / (q.1 - y.1) := by
  have : (0:ℝ) < n := by exact_mod_cast hn
  have := sub_pos.2 h
  rw [binLoss, FreeCuts.height]; field_simp

theorem Tame.bin (hw : Tame f n I α β (1 / 2) (draw n X)) (h : MonoStretch f I α β φ s)
    (hf : Density f) (hn : 0 < n) (hy : below X y.1 ≤ y.2 ∧ y.2 ≤ upto X y.1)
    (hq : below X q.1 ≤ q.2 ∧ q.2 ≤ upto X q.1) (hyI : y.1 ∈ I) (hqI : q.1 ∈ I)
    (h1 : y.1 ≤ α) (h2 : β ≤ q.1) :
    binLoss f n y (at' X (mid α β)) + binLoss f n (at' X (mid α β)) q + room α β s ≤
      binLoss f n y q := by
  obtain ⟨c1, c2⟩ := mid_mem h.lt
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have key := hw.gain h hf (by norm_num) (by norm_num) hy hq hyI hqI h1 h2
  refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < n ^ 2 by positivity)
  rw [mul_add, mul_add, bin_cost f hn (show y.1 < (at' X (mid α β)).1 by simp only [at']; linarith),
    bin_cost f hn (show (at' X (mid α β)).1 < q.1 by simp only [at']; linarith),
    bin_cost f hn (show y.1 < q.1 by linarith [h.lt])]
  have hr : 0 ≤ (n:ℝ) ^ 2 * room α β s := by
    have := h.slope_pos; have := sub_pos.2 h.lt; unfold room; positivity
  simp only [at', draw] at key ⊢
  linarith

/-- One more knot between two neighbours. -/
theorem steps_insert {v : ℝ} (hc : Steps (s₁ ++ y :: q :: s₂))
    (hX : ∀ z ∈ s₁ ++ y :: q :: s₂, below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) (h1 : y.1 < v)
    (h2 : v < q.1) : Steps (s₁ ++ y :: at' X v :: q :: s₂) := by
  have a := List.isChain_append.1 hc
  refine List.isChain_append.2 ⟨a.1, ?_, a.2.2⟩
  have b := List.isChain_cons_cons.1 a.2.1
  exact List.isChain_cons_cons.2 ⟨⟨h1, (hX y (by simp)).2.trans (FreeCuts.upto_le_below X h1)⟩,
    List.isChain_cons_cons.2 ⟨⟨h2, (FreeCuts.below_le_upto X v).trans
      ((FreeCuts.upto_le_below X h2).trans (hX q (by simp)).1)⟩, b.2⟩⟩

theorem loss_insert (f : ℝ → ℝ) (n : ℕ) : loss f n (s₁ ++ y :: z :: q :: s₂) =
    loss f n (s₁ ++ y :: q :: s₂) - binLoss f n y q + (binLoss f n y z + binLoss f n z q) := by
  rw [FreeCuts.loss_append, FreeCuts.loss_append s₁ y (q :: s₂)]
  simp only [loss]; ring

/-- **No long bins between knots in `I`**, for all kinds of near histograms: `γ` is the distance to the
least loss at which this ends. -/
structure ShortIn (f : ℝ → ℝ) (X : Fin n → ℝ) (I : Set ℝ) (α β γ : ℝ) : Prop where
  /-- Cores: histograms with end bins that may be infinite. -/
  core : ∀ D : Set ℝ, (α + β) / 2 ∈ D → ∀ ε s₁ s₂ y q, ε < γ → IsCore D X (s₁ ++ y :: q :: s₂) →
    (∀ s', IsCore D X s' → loss f n (s₁ ++ y :: q :: s₂) ≤ loss f n s' + ε) → y.1 ∈ I → q.1 ∈ I →
    ¬(y.1 ≤ α ∧ β ≤ q.1)
  /-- Parts of histograms between two knots. -/
  seg : ∀ (p p' : Knot) (D : Set ℝ), (α + β) / 2 ∈ D → ∀ ε s₁ s₂ y q, ε < γ →
    IsSeg (Gap.knots D X) p p' (s₁ ++ y :: q :: s₂) →
    (∀ s', IsSeg (Gap.knots D X) p p' s' → loss f n (s₁ ++ y :: q :: s₂) ≤ loss f n s' + ε) →
    y.1 ∈ I → q.1 ∈ I → ¬(y.1 ≤ α ∧ β ≤ q.1)
  /-- Fits, with left counts. -/
  fit : ∀ D : Set ℝ, D.OrdConnected → ∀ τ B, τ < γ → NearD D f X τ B →
    ∀ e ∈ B, e.1 ∈ I → e.2 ∈ I → ¬(e.1 ≤ α ∧ β ≤ e.2)
  /-- An infinite last bin. -/
  last : AntitoneOn f I → ∀ D : Set ℝ, (α + β) / 2 ∈ D → ¬BddAbove D → ∀ ε s₁ y, ε < γ →
    IsCore D X (s₁ ++ [y]) → (∀ s', IsCore D X s' → loss f n (s₁ ++ [y]) ≤ loss f n s' + ε) →
    y.1 ∈ I → ¬y.1 ≤ α
  /-- An infinite first bin. -/
  first : MonotoneOn f I → ∀ D : Set ℝ, (α + β) / 2 ∈ D → ¬BddBelow D → ∀ ε s₂ q, ε < γ →
    IsCore D X (q :: s₂) → (∀ s', IsCore D X s' → loss f n (q :: s₂) ≤ loss f n s' + ε) →
    q.1 ∈ I → ¬β ≤ q.1

theorem at_ok (X : Fin n → ℝ) (v : ℝ) :
    below X (at' X v).1 ≤ (at' X v).2 ∧ (at' X v).2 ≤ upto X (at' X v).1 :=
  ⟨le_rfl, FreeCuts.below_le_upto X v⟩

/-- **Lemma 4, deterministic part.** -/
theorem Tame.short (hw : Tame f n I α β (1 / 2) (draw n X)) (h : MonoStretch f I α β φ s)
    (hf : Density f) (hn : 0 < n) : ShortIn f X I α β (room α β s) := by
  obtain ⟨c1, c2⟩ := mid_mem h.lt
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ (n:ℝ) ^ 2 * room α β s := by
    have := h.slope_pos; have := sub_pos.2 h.lt; unfold room; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro D hD ε s₁ s₂ y q hε hs hle hyI hqI ⟨h1, h2⟩
    obtain ⟨-, a1, a2, a3, a4, a5⟩ := isCore_iff.1 hs
    have key := hw.bin h hf hn (a5 y (by simp)) (a5 q (by simp)) hyI hqI h1 h2
    have hc := steps_insert a1 a5 (show y.1 < mid α β by linarith) (show mid α β < q.1 by linarith)
    have := hle (s₁ ++ y :: at' X (mid α β) :: q :: s₂) (isCore_iff.2 ⟨by simp, hc,
      fun p hp => a2 p (by cases s₁ <;> simpa using hp),
      fun p hp => a3 p (by simpa [List.getLast?_append, List.getLast?_cons] using hp),
      fun z hz => ?_, fun z hz => ?_⟩)
    · rw [loss_insert] at this; linarith
    · simp only [List.mem_append, List.mem_cons] at hz a4
      rcases hz with hz | rfl | rfl | hz
      · exact a4 z (.inl hz)
      · exact a4 z (.inr (.inl rfl))
      · exact hD
      · exact a4 z (.inr (.inr hz))
    · simp only [List.mem_append, List.mem_cons] at hz a5
      rcases hz with hz | rfl | rfl | hz
      · exact a5 z (.inl hz)
      · exact a5 z (.inr (.inl rfl))
      · exact at_ok X _
      · exact a5 z (.inr (.inr hz))
  · rintro p p' D hD ε s₁ s₂ y q hε hs hle hyI hqI ⟨h1, h2⟩
    have a4 := hs.mem
    have key := hw.bin h hf hn (a4 y (by simp)).2 (a4 q (by simp)).2 hyI hqI h1 h2
    have hc := steps_insert hs.chain (fun z hz => (a4 z hz).2) (show y.1 < mid α β by linarith)
      (show mid α β < q.1 by linarith)
    have := hle (s₁ ++ y :: at' X (mid α β) :: q :: s₂) ⟨hc,
      by have := hs.first; cases s₁ <;> simpa using this,
      by have := hs.last; simpa [List.getLast?_append, List.getLast?_cons] using this,
      fun z hz => ?_⟩
    · rw [loss_insert] at this; linarith
    · simp only [List.mem_append, List.mem_cons] at hz a4
      rcases hz with hz | rfl | rfl | hz
      · exact a4 z (.inl hz)
      · exact a4 z (.inr (.inl rfl))
      · exact ⟨hD, at_ok X _⟩
      · exact a4 z (.inr (.inr hz))
  · rintro D hD τ B hτ hB ⟨l, r⟩ he hlI hrI ⟨h1, h2⟩
    dsimp only at hlI hrI h1 h2
    have b3 := hB.2 _ (Profile.Tails.Cross.fit_split hB.1 hD he (show l < mid α β by linarith)
      (show mid α β < r by linarith))
    rw [split_sum hB.1.1 he (by linarith) (by linarith)] at b3
    have key := hw.bin h hf hn (at_ok X l) (at_ok X r) hlI hrI h1 h2
    have bv {x y : ℝ} (hxy : x < y) :
        binLoss f n (at' X x) (at' X y) = OracleCount.binValue f X x y := binLoss_left f X hxy
    rw [bv (show l < mid α β by linarith), bv (show mid α β < r by linarith),
      bv (show l < r by linarith)] at key
    linarith
  · intro hd D hD hDb ε s₁ y hε hs hle hyI h1
    obtain ⟨-, a1, a2, a3, a4, a5⟩ := isCore_iff.1 hs
    have hym : y.1 < mid α β := by linarith
    have g := hw.last h hf (by norm_num) (by norm_num) hd (a5 y (by simp)) hyI h1
    have key : binLoss f n y (at' X (mid α β)) + room α β s ≤ 0 := by
      refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < n ^ 2 by positivity)
      rw [mul_add, bin_cost f hn (show y.1 < (at' X (mid α β)).1 from hym)]
      simp only [at', draw] at g ⊢
      linarith
    have hc : Steps (s₁ ++ [y, at' X (mid α β)]) := by
      have a := List.isChain_append.1 a1
      exact List.isChain_append.2 ⟨a.1, List.isChain_cons_cons.2
        ⟨⟨hym, (a5 y (by simp)).2.trans (FreeCuts.upto_le_below X hym)⟩, List.isChain_singleton _⟩,
        a.2.2⟩
    have := hle (s₁ ++ [y, at' X (mid α β)]) (isCore_iff.2 ⟨by simp, hc,
      fun p hp => a2 p (by cases s₁ <;> simpa using hp), fun _ _ => .inr hDb,
      fun z hz => ?_, fun z hz => ?_⟩)
    · rw [FreeCuts.loss_append s₁ y [at' X (mid α β)], show loss f n [y, at' X (mid α β)] =
        binLoss f n y (at' X (mid α β)) by simp [loss]] at this
      linarith
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz a4
      rcases hz with hz | rfl | rfl
      · exact a4 z (.inl hz)
      · exact a4 z (.inr rfl)
      · exact hD
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz a5
      rcases hz with hz | rfl | rfl
      · exact a5 z (.inl hz)
      · exact a5 z (.inr rfl)
      · exact at_ok X _
  · intro hd D hD hDb ε s₂ q hε hs hle hqI h2
    obtain ⟨-, a1, a2, a3, a4, a5⟩ := isCore_iff.1 hs
    have hqm : mid α β < q.1 := by linarith
    have g := hw.first h hf (by norm_num) (by norm_num) hd (a5 q (by simp)) hqI h2
    have key : binLoss f n (at' X (mid α β)) q + room α β s ≤ 0 := by
      refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < n ^ 2 by positivity)
      rw [mul_add, bin_cost f hn (show (at' X (mid α β)).1 < q.1 from hqm)]
      simp only [at', draw] at g ⊢
      linarith
    have := hle (at' X (mid α β) :: q :: s₂) (isCore_iff.2 ⟨by simp, List.isChain_cons_cons.2
        ⟨⟨hqm, (FreeCuts.below_le_upto X _).trans
          ((FreeCuts.upto_le_below X hqm).trans (a5 q (by simp)).1)⟩, a1⟩,
      fun _ _ => .inr hDb, fun p hp => a3 p (by simpa [List.getLast?_cons] using hp),
      fun z hz => ?_, fun z hz => ?_⟩)
    · simp only [loss] at this
      linarith
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact hD
      · exact a4 z hz
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact at_ok X _
      · exact a5 z hz

/-- **Lemma 4 for exactly `n` observations**: no long bins between knots in an interval where the density
is monotone, off an event with a small probability. There is no logarithm. -/
theorem noLongBin_mono : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (f : ℝ → ℝ) (I : Set ℝ) (α β φ s : ℝ),
    Density f → MonoStretch f I α β φ s → ∀ n : ℕ, ∃ Bad : Set (Fin n → ℝ), MeasurableSet Bad ∧
      samples f n Bad ≤ ENNReal.ofReal (C * Real.exp (-(c * cube n α β φ s))) ∧
      ∀ X ∉ Bad, ShortIn f X I α β (room α β s) := by
  obtain ⟨C, c, hC, hc, h⟩ := tame
  refine ⟨C + 1, c / 4, by positivity, by positivity, fun f I α β φ s hf hm n => ?_⟩
  have := hf.prob_samples n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨univ, .univ, prob_le_one.trans ?_, fun X hX => (hX (mem_univ _)).elim⟩
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [cube, Nat.cast_zero, zero_mul, zero_div, mul_zero, neg_zero, Real.exp_zero]; linarith
  refine ⟨{X | ¬Tame f n I α β (1 / 2) (draw n X)}, ?_, ?_, fun X hX => ?_⟩
  · have h1 := OracleCount.CLT.countField_le I _
      (Tame.measurable (n := n) (θ := 1 / 2) hf hm.interval hm.lt hm.sub)
    exact (OracleCount.measurable_draw n h1).compl
  · refine (h f I α β φ s (1 / 2) hf hm (by norm_num) (by norm_num) n).2.trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [show c * (1 / 2) ^ 2 * cube n α β φ s = c / 4 * cube n α β φ s by ring]
    gcongr; linarith
  · exact Tame.short (not_not.1 hX) hm hf hn

end TameBins.Long
