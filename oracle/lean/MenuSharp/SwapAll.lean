module

public import MenuSharp.Swap
import Mathlib.Tactic

/-! # Replacements at many places

`swap_all`: replacements at disjoint places add up. `swap_gain`: so the cost of a partition is at
least the least cost plus the sum of the gains. `twoBins_gain` is the gain at one place in terms of
the kink and the missed height. -/

open Finset
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpCount.Mesh PhiFinite

variable {δ : ℝ} {W : ℕ → ℝ} {m : ℕ} {ι : Type*}

theorem Place.congr {Λ : ℝ} {P P' : Finset ℕ} {μ μ' : ℕ → ℝ} {l t r q D : ℕ}
    (h : Place δ Λ P μ m l t r q D)
    (e : ∀ x, l ≤ x → x ≤ r → (x ∈ P' ↔ x ∈ P) ∧ μ' x = μ x) : Place δ Λ P' μ' m l t r q D where
  low := h.low
  high := h.high
  end_le := h.end_le
  mem := (e q h.left.le h.right.le).1.2 h.mem
  left := h.left
  right := h.right
  near k hk h1 h2 := h.near k ((e k h1 h2).1.1 hk) h1 h2
  widl x h1 h2 := by
    rw [(e l le_rfl (h.left.trans h.right).le).2]; exact h.widl x h1 h2
  widr x h1 h2 := by
    rw [(e r (h.left.trans h.right).le le_rfl).2]; exact h.widr x h1 h2

/-- **Replacements at disjoint places.** -/
theorem swap_all [DecidableEq ι] (hδ : 0 < δ) {Λ : ℝ} {K : Finset ℕ} {u₀ μ₀ : ℕ → ℝ}
    (h : Frame W m K u₀ μ₀) {l t r q D : ι → ℕ} (I : Finset ι)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → r i < l j ∨ r j < l i)
    (hp : ∀ i ∈ I, Place δ Λ K μ₀ m (l i) (t i) (r i) (q i) (D i)) :
    ∃ (P : Finset ℕ) (u μ : ℕ → ℝ), Frame W m P u μ ∧
      (∀ x, (∀ i ∈ I, ¬ (l i ≤ x ∧ x ≤ r i)) → (x ∈ P ↔ x ∈ K) ∧ u x = u₀ x ∧ μ x = μ₀ x) ∧
      ∑ x ∈ Ico 0 m, cellF δ u μ x + ∑ i ∈ I, (twoBins δ W (l i) (r i) (u₀ (l i)) (u₀ (r i)) (q i) -
        twoBins δ W (l i) (r i) (u₀ (l i)) (u₀ (r i)) (t i) - 2*D i*δ*Λ^2) ≤
      ∑ x ∈ Ico 0 m, cellF δ u₀ μ₀ x := by
  induction I using Finset.induction_on with
  | empty => exact ⟨K, u₀, μ₀, h, fun _ _ => ⟨Iff.rfl, rfl, rfl⟩, by simp⟩
  | insert i I hi ih =>
    obtain ⟨P, u, μ, hF, hx, hs⟩ := ih
      (fun a ha b hb => hd a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
      (fun a ha => hp a (mem_insert_of_mem ha))
    have hpi := hp i (mem_insert_self _ _)
    have hlr : l i ≤ r i := (hpi.left.trans hpi.right).le
    have e (x : ℕ) (h1 : l i ≤ x) (h2 : x ≤ r i) := hx x fun j hj h3 => by
      have := hd i (mem_insert_self _ _) j (mem_insert_of_mem hj) fun h4 => hi (h4 ▸ hj)
      omega
    obtain ⟨h1, h2⟩ := hF.swap hδ (hpi.congr fun x h1 h2 => ⟨(e x h1 h2).1, (e x h1 h2).2.2⟩)
    refine ⟨_, _, _, h1, fun x h3 => ?_, ?_⟩
    · have h4 := h3 i (mem_insert_self _ _)
      obtain ⟨e1, e2, e3⟩ := hx x fun j hj => h3 j (mem_insert_of_mem hj)
      refine ⟨?_, ?_, ?_⟩
      · rw [← e1, swapP, mem_insert, mem_filter]
        have : x ≠ t i := by
          rintro rfl
          have := hpi.low; have := hpi.high
          omega
        tauto
      · rw [swapU, ite_eq_right h4, e2]
      · rw [swapM, ite_eq_right h4, e3]
    · rw [(e _ le_rfl hlr).2.1, (e _ hlr le_rfl).2.1] at h2
      rw [sum_insert hi]
      linarith

/-- **The cost of a partition and the gains.** -/
theorem swap_gain [DecidableEq ι] (hδ : 0 < δ) {Λ : ℝ} {K : Finset ℕ} (h : Part K m)
    {l t r q D : ι → ℕ} (I : Finset ι)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → r i < l j ∨ r j < l i)
    (hp : ∀ i ∈ I, Place δ Λ K (midp δ K) m (l i) (t i) (r i) (q i) (D i)) :
    best (cst δ W) 0 m + ∑ i ∈ I,
      (twoBins δ W (l i) (r i) (Itp δ W K (l i)) (Itp δ W K (r i)) (q i) -
        twoBins δ W (l i) (r i) (Itp δ W K (l i)) (Itp δ W K (r i)) (t i) - 2*D i*δ*Λ^2) ≤
      tot (cst δ W) K 0 m := by
  obtain ⟨h1, h2⟩ := frame_self (W := W) hδ h
  obtain ⟨P, u, μ, hF, -, hs⟩ := swap_all hδ h1 I hd hp
  rw [h2]
  have h3 := best_le_tot (G := cst δ W) hF.part.1 hF.part.2.1 (Nat.zero_le m)
  linarith [tot_le_frame hδ hF]

/-- **The gain at one place.** α and β are the new slopes on the two sides. -/
theorem twoBins_gain (hδ : 0 < δ) {l t r q : ℕ} (hlt : l < t) (htr : t < r) (hlq : l < q)
    (hqr : q < r) {A B α β : ℝ} (hα : α = (W t - A)/(((t:ℝ)-l)*δ))
    (hβ : β = (B - W t)/(((r:ℝ)-t)*δ)) :
    2*(β-α)*(W t - W q) - |β^2-α^2| * (|(q:ℝ)-t| * δ) ≤
      twoBins δ W l r A B q - twoBins δ W l r A B t := by
  have t1 : (0:ℝ) < (t:ℝ) - l := sub_pos.2 (by exact_mod_cast hlt)
  have t2 : (0:ℝ) < (r:ℝ) - t := sub_pos.2 (by exact_mod_cast htr)
  have t3 : (0:ℝ) < (q:ℝ) - l := sub_pos.2 (by exact_mod_cast hlq)
  have t4 : (0:ℝ) < (r:ℝ) - q := sub_pos.2 (by exact_mod_cast hqr)
  have key (z L s : ℝ) (hL : 0 < L) : 2*s*z - s^2*L ≤ z^2/L := by
    rw [le_div_iff₀ hL]; nlinarith [sq_nonneg (z - s*L)]
  have k1 := key (W q - A) (((q:ℝ)-l)*δ) α (by positivity)
  have k2 := key (B - W q) (((r:ℝ)-q)*δ) β (by positivity)
  have e1 : W t - A = α*(((t:ℝ)-l)*δ) := by rw [hα]; field_simp
  have e2 : B - W t = β*(((r:ℝ)-t)*δ) := by rw [hβ]; field_simp
  have e3 : twoBins δ W l r A B t = α^2*(((t:ℝ)-l)*δ) + β^2*(((r:ℝ)-t)*δ) := by
    rw [twoBins, e1, e2]; field_simp
  have h1 : -(|β^2-α^2| * (|(q:ℝ)-t| * δ)) ≤ (β^2-α^2)*(((q:ℝ)-t)*δ) := by
    have h2 := neg_abs_le ((β^2-α^2)*(((q:ℝ)-t)*δ))
    rwa [abs_mul, abs_mul, abs_of_pos hδ] at h2
  rw [e3]
  have e4 : twoBins δ W l r A B q = (W q-A)^2/(((q:ℝ)-l)*δ) + (B-W q)^2/(((r:ℝ)-q)*δ) := rfl
  rw [e4]
  have e5 : A = W t - α*(((t:ℝ)-l)*δ) := by linarith
  have e6 : B = W t + β*(((r:ℝ)-t)*δ) := by linarith
  have e7 : 2*α*(W q - A) - α^2*(((q:ℝ)-l)*δ) + (2*β*(B - W q) - β^2*(((r:ℝ)-q)*δ)) =
      α^2*(((t:ℝ)-l)*δ) + β^2*(((r:ℝ)-t)*δ) + 2*(β-α)*(W t - W q) +
        (β^2-α^2)*(((q:ℝ)-t)*δ) := by
    rw [e5, e6]; ring
  linarith

end OracleCount.MenuSharp
