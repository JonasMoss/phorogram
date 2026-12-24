import Greedy.Displacement
import Greedy.Starts

/-!
# Addressing a nominal cell of a forest by a root and a split word

The index i runs over the entire nominal grid. Division by the number
of descendants of each root gives its root index and its local index.
Both are independent of any sample or actual cut choices.
-/

namespace GreedyDisplacement

/-- Every midpoint of a nominal grid is addressed by a word, using
zero-based left-to-right indices within the root. -/
theorem target_at_index (L x : ℝ) {d i : ℕ} (hi : i < 2^d) :
    ∃ w : List Bool, w.length = d ∧ target L x w = x + ((i : ℝ) + 1/2) * L := by
  induction d generalizing i x with
  | zero =>
    have : i = 0 := by rw [pow_zero] at hi; omega
    refine ⟨[],rfl,?_⟩
    rw [target, this, Nat.cast_zero]
    grind
  | succ d ih =>
    rw [pow_succ] at hi
    by_cases h : i < 2^d
    · obtain ⟨w,hw,ht⟩ := ih x h
      exact ⟨false :: w, by simp [hw], by rw [target,ht]⟩
    · have hh : 2^d ≤ i := by omega
      obtain ⟨w,hw,ht⟩ := ih (x + 2^d*L) (i := i-2^d) (by omega)
      refine ⟨true :: w, by simp [hw], ?_⟩
      rw [target, span_eq, hw, ht, Nat.cast_sub hh, Nat.cast_pow, Nat.cast_ofNat]
      grind

/-- The cell with zero-based global index i in the last nominal generation
with at most B cells corresponds to a root k and a fixed finite word. -/
theorem word_for_cell {B j i : ℕ} (_hj : 0 < j) (_hb : j ≤ B)
    (hi : i < GreedyStarts.bandCount B j) (T : ℝ) :
    let m := GreedyStarts.bandCount B j
    ∃ (k : ℕ) (word : List Bool), k < j ∧
      2^word.length * (T/m) = T/j ∧
      target (T/m) ((k:ℝ)*T/j) word = ((i:ℝ)+1/2) * (T/m) := by
  let d := (B / j).log2
  let m := GreedyStarts.bandCount B j
  let k := i / (2^d)
  let r := i % (2^d)
  have hd : 0 < 2^d := Nat.pow_pos (by decide)
  have hk : k < j := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.mul_comm]
    exact hi
  have hr : r < 2^d := Nat.mod_lt i hd
  obtain ⟨w,hw,ht⟩ := target_at_index (T/m) ((k:ℝ)*T/j) hr
  have hm : (m:ℝ) = 2^d * (j:ℝ) := by
    change ((2^d * j : ℕ) : ℝ) = _
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hlen : (2:ℝ)^d * (T/m) = T/j := by
    rw [hm, ← mul_div_assoc, mul_div_mul_left T (j:ℝ)
      (pow_ne_zero d (show (2:ℝ) ≠ 0 by grind))]
  have hidx : (r:ℝ) + (2:ℝ)^d * (k:ℝ) = (i:ℝ) := by
    have h : r + 2^d * k = i := Nat.mod_add_div i (2^d)
    have h' := congrArg (fun x : ℕ => (x:ℝ)) h
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h'
  refine ⟨k,w,hk,?_,?_⟩
  · rw [hw]
    exact hlen
  · change target (T/m) ((k:ℝ)*T/j) w = _
    rw [ht, mul_div_assoc, ← hlen, ← hidx]
    grind

open MeasureTheory

/-- Increasing the lower length cutoff restricts the set of required tests. -/
theorem WindowMoments.mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → Rule} {bad : Set Ω} {p : ℕ} {C L l : ℝ}
    (m : WindowMoments μ g bad p C L) (hle : L ≤ l) :
    WindowMoments μ g bad p C l :=
  fun x a h => m x a (hle.trans h)

/-- A single deterministic global index can be used before looking at the
sample. Thus no union bound over roots or split words is needed. -/
theorem cell_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → Rule} {bad : Set Ω} {p : ℕ} {C : ℝ}
    (m : WindowMoments μ g bad p C 512) (hp : 1 ≤ p) (hC : 0 ≤ C)
    {B j i : ℕ} (hj : 0 < j) (hb : j ≤ B) (hi : i < GreedyStarts.bandCount B j)
    (T : ℝ) (hL : 512 ≤ T / GreedyStarts.bandCount B j)
    (a b : ℕ → Ω → Knot)
    (hroot : ∀ k < j, ∀ ω, ω ∉ bad → (g ω).valid (a k ω) ∧ (g ω).valid (b k ω) ∧
      (a k ω).t = (k:ℝ)*T/j ∧ (b k ω).t - (a k ω).t = T/j) :
    let L := T / GreedyStarts.bandCount B j
    ∃ (k : ℕ) (word : List Bool), k < j ∧ 2^word.length * L = T/j ∧
      μ.real {ω | ¬∃ c, run (g ω) (a k ω) (b k ω) word = some c ∧
        (g ω).valid c ∧ |c.t - ((i:ℝ)+1/2)*L| ≤ 64 / √(√L)} ≤
        μ.real bad + 2*C/L^p := by
  obtain ⟨k,w,hk,hlen,ht⟩ := word_for_cell hj hb hi T
  refine ⟨k,w,hk,hlen,?_⟩
  have h := chain_probability_fourth_root (m.mono hL) hp hC hL w ((k:ℝ)*T/j) (a k) (b k)
    (by rw [hlen]; exact hroot k hk)
  simp only [ht] at h
  exact h

#print axioms cell_probability
#print axioms target_at_index
#print axioms word_for_cell
#print axioms WindowMoments.mono

end GreedyDisplacement
