module
public import GridCounts.StableDetourMark
import Mathlib.Tactic

/-! # Count differences and unmatched knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The open intervals between consecutive midpoints are disjoint. Each
one containing a knot of the second route uses a distinct interior
knot. An empty interval fits inside a single bin of that route.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset
open scoped Classical

/-- Index i corresponds to the interior knot x (i+1). -/
def unmatched (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range (j-1)).filter fun i => ¬ ∃ n : ℕ, n ≤ m ∧
    (x i + x (i+1))/2 < y n ∧ y n < (x (i+1)+x (i+2))/2

variable {S : Set ℝ} {l r : ℝ} {x y : ℕ → ℝ} {j m i : ℕ}

private theorem midpoint_bounds (hx : Route S l r x j) (hy : Route S l r y m)
    (hi : i < j-1) :
    y 0 < (x i + x (i+1))/2 ∧ (x i + x (i+1))/2 < y m ∧ (x (i+1)+x (i+2))/2 < y m := by
  have hl := (hx.site (show i ≤ j by omega)).2.1
  have hr := (hx.site (show i+2 ≤ j by omega)).2.2
  have h₁ := hx.inc i (by omega)
  have h₂ := hx.inc (i+1) (by omega)
  rw [hy.left,hy.right]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem Route.count_unmatched (hx : Route S l r x j) (hy : Route S l r y m) (hm : 0 < m) :
    (j:ℝ) - m ≤ ((unmatched x j y m).card:ℝ) := by
  let P (i : ℕ) := ∃ n : ℕ, n ≤ m ∧ (x i + x (i+1))/2 < y n ∧ y n < (x (i+1)+x (i+2))/2
  let K := (range (j-1)).filter P
  have h (i) (hi : i ∈ K) : P i := (mem_filter.mp hi).2
  unfold P at h
  choose! f hf hL hR using h
  have hidx (i) (hi : i ∈ K) : i < j-1 := mem_range.mp (mem_filter.mp hi).1
  have hi' (i) (hi : i ∈ K) : f i ∈ Ioo 0 m := by
    obtain ⟨hl,_,hr⟩ := midpoint_bounds hx hy (hidx i hi)
    exact mem_Ioo.mpr ⟨(hy.mono.lt_iff_lt (Nat.zero_le m) (hf i hi)).mp (hl.trans (hL i hi)),
      (hy.mono.lt_iff_lt (hf i hi) (le_refl m)).mp ((hR i hi).trans hr)⟩
  have hmono : StrictMonoOn f (K : Set ℕ) := by
    intro i hi k hk hik
    have hk' := hidx k hk
    have h₁ := hx.mono.monotoneOn (show i+1 ≤ j by omega) (show k ≤ j by omega) hik
    have h₂ := hx.mono.monotoneOn (show i+2 ≤ j by omega) (show k+1 ≤ j by omega)
      (show i+2 ≤ k+1 by omega)
    apply (hy.mono.lt_iff_lt (hf i hi) (hf k hk)).mp
    linarith only [h₁,h₂,hR i hi,hL k hk]
  have hc := card_le_card_of_injOn f hi' hmono.injOn
  have he : K.card + (unmatched x j y m).card = j-1 :=
    (card_filter_add_card_filter_not (s := range (j-1)) P).trans (card_range _)
  rw [Nat.card_Ioo] at hc
  rw [sub_le_iff_le_add]
  exact_mod_cast (show j ≤ (unmatched x j y m).card + m by omega)

theorem Route.unmatched_cover (hx : Route S l r x j) (hy : Route S l r y m)
    (hi : i ∈ unmatched x j y m) :
    ∃ n < m, y n ≤ (x i + x (i+1))/2 ∧ (x (i+1)+x (i+2))/2 ≤ y (n+1) := by
  obtain ⟨hi',h⟩ := mem_filter.mp hi
  obtain ⟨hl,hr,_⟩ := midpoint_bounds hx hy (mem_range.mp hi')
  let J := (Iic m).filter fun n => y n ≤ (x i + x (i+1))/2
  have hJ : J.Nonempty := ⟨0,mem_filter.mpr ⟨mem_Iic.mpr (Nat.zero_le m),hl.le⟩⟩
  let n := J.max' hJ
  obtain ⟨hn,hn'⟩ := mem_filter.mp (J.max'_mem hJ)
  have hnm : n < m := lt_of_le_of_ne (mem_Iic.mp hn) (fun he => hr.not_ge (he ▸ hn'))
  refine ⟨n,hnm,hn',?_⟩
  have hnext : (x i + x (i+1))/2 < y (n+1) := by
    by_contra! hle
    exact (Nat.lt_succ_self n).not_ge (J.le_max' _ (mem_filter.mpr ⟨mem_Iic.mpr hnm,hle⟩))
  exact le_of_not_gt fun hlt => h ⟨n+1,hnm,hnext,hlt⟩

end OracleCount.GridCone
