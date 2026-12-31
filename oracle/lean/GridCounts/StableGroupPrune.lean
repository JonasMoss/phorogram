module
public import GridCounts.StablePrune
public import GridCounts.StableMark
import Mathlib.Tactic

/-! # Removing adjacent tiny bins from a rival route

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Minimize the cost with price b³ on the original knots. Merging two
bins shorter than b loses at most b³/2 in bias. The positive price
also guarantees optimality at zero among the retained knots.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ} {l r b γ p : ℝ} {j : ℕ}

theorem BestPath.zero_on_knots (hx : BestPath S (fee W id p) x j) (hp : 0 ≤ p) :
    BestPath (x '' Iic j) (fee W id 0) x j := by
  refine ⟨fun i hi => ⟨i,hi,rfl⟩,hx.inc,?_⟩
  intro y m hy₀ hym hm hi
  have hy : Route S (x 0) (x j) y m := by
    refine ⟨hy₀,hym,?_,hi⟩
    intro i h
    obtain ⟨k,hk,he⟩ := hm i h
    exact he ▸ hx.mem k hk
  have hcount := (hx.route rfl rfl).subcount hy hm
  have h := hx.best y m hy₀ hym hy.mem hi
  rw [fee_path_price W id p x,fee_path_price W id p y] at h
  exact le_of_add_le_add_right (h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) hp)))

theorem BestPath.no_adjacent_tiny (hx : BestPath S (fee W id (b^3)) x j) (hb : 0 < b)
    (i : ℕ) (hi : i+2 ≤ j) :
    b ≤ x (i+1)-x i ∨ b ≤ x (i+2)-x (i+1) := by
  have he : linePrice 1 (b^3) = b^3 := by simp [linePrice]
  rw [← he] at hx
  have hg := hx.mark_split hi
  rw [he,splitGain] at hg
  have hA := sub_pos.mpr (hx.inc i (by omega))
  have hB := sub_pos.mpr (hx.inc (i+1) hi)
  by_contra! h
  have h₁ : b^3 ≤ ((x (i+1)-x i)+(x (i+2)-x (i+1))) *
      (x (i+1)-x i) * (x (i+2)-x (i+1)) / 4 := hg.trans (sub_le_self _ (by positivity))
  have h₂ : b^3 ≤ (b+b)*b*b/4 :=
    h₁.trans (by have := h.1.le; have := h.2.le; gcongr)
  linarith only [h₂,pow_pos hb 3]

theorem turnNear.prune_tiny (hx : turnNear S l r γ W x j) (hb : 0 < b) :
    ∃ y m, turnNear S l r (γ+j*b^3) W y m ∧ BestPath (y '' Iic m) (fee W id 0) y m ∧
      m ≤ j ∧ (∀ i ≤ m, y i ∈ x '' Iic j) ∧
      (∀ i, i+2 ≤ m → b ≤ y (i+1)-y i ∨ b ≤ y (i+2)-y (i+1)) := by
  obtain ⟨y,m,hy,ho,hm,hc⟩ := hx.1.best_on_sites (fee W id (b^3))
  refine ⟨y,m,⟨hy,?_⟩,ho.zero_on_knots (by positivity),hm,ho.mem,ho.no_adjacent_tiny hb⟩
  rw [fee_path_price W id (b^3) y,fee_path_price W id (b^3) x] at hc
  rw [← add_assoc]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ (m:ℝ)*b^3)).trans
    (hc.trans (add_le_add hx.2 le_rfl))

end OracleCount.GridCone
