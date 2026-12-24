module

public import Count.Grid
import Mathlib.Tactic

/-! Deterministic geometry of overlapping grid windows. A separated family
of left endpoints uses each window at most once, and a nondecreasing
primitive pays for each part of its increase at most three times. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

/-- Charge the two ends of each interval to the window of its left endpoint.
It suffices to control oscillations on the finite set of candidate endpoints. -/
theorem window_charge {s : ℝ} {N : ℕ} {J : Bins} (X : ℝ → ℝ) (M : ℕ → ℝ)
    (S : Finset ℝ) (hs : 0 < s) (hN : 1 ≤ (N:ℝ)*s)
    (hp : ∀ e ∈ J, 0 ≤ e.1 ∧ e.2 ≤ 1 ∧ s ≤ e.2-e.1 ∧ e.2-e.1 ≤ 2*s)
    (hd : ∀ e ∈ J, ∀ f ∈ J, e = f ∨ e.2 ≤ f.1 ∨ f.2 ≤ e.1)
    (hS : ∀ e ∈ J, e.1 ∈ S ∧ e.2 ∈ S)
    (hM : ∀ j ∈ Finset.range N, ∀ t ∈ S,
      t ∈ Icc ((j:ℝ)*s) (min 1 (((j:ℝ)+3)*s)) → |X t-X ((j:ℝ)*s)| ≤ M j) :
    ∑ e ∈ J, (X e.2-X e.1)^2/(e.2-e.1) ≤ (4/s)*∑ j ∈ Finset.range N, (M j)^2 := by
  let idx := fun e : ℝ × ℝ => ⌊e.1/s⌋₊
  have ix (e) (he : e ∈ J) :
      idx e ∈ Finset.range N ∧ (idx e:ℝ)*s ≤ e.1 ∧ e.1 < ((idx e:ℝ)+1)*s := by
    obtain ⟨hl,hr,hw,_⟩ := hp e he
    have hn := div_nonneg hl hs.le
    exact ⟨Finset.mem_range.mpr ((Nat.floor_lt hn).mpr ((div_lt_iff₀ hs).mpr (by linarith))),
      (le_div_iff₀ hs).mp (Nat.floor_le hn),
      (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)⟩
  have hinj : InjOn idx ↑J := by
    intro e he f hf h
    obtain ⟨_,h₁,h₂⟩ := ix e he
    obtain ⟨_,h₃,h₄⟩ := ix f hf
    rw [h] at h₁ h₂
    rcases hd e he f hf with h|h|h
    · exact h
    · linarith [(hp e he).2.2.1]
    · linarith [(hp f hf).2.2.1]
  have hsub : J.image idx ⊆ Finset.range N := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hj
    exact (ix e he).1
  have hsum : ∑ e ∈ J, (M (idx e))^2 ≤ ∑ j ∈ Finset.range N, (M j)^2 := by
    rw [← Finset.sum_image (f := fun j => (M j)^2) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 4/s))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨h₀,h₁,h₂⟩ := ix e he
  obtain ⟨_,hr,hw,hw'⟩ := hp e he
  have hL := hM _ h₀ _ (hS e he).1 ⟨h₁,le_min (by linarith) (by linarith)⟩
  have hR := hM _ h₀ _ (hS e he).2 ⟨by linarith,le_min hr (by linarith)⟩
  have h : |X e.2-X e.1| ≤ 2*M (idx e) := by
    rw [two_mul, ← sub_sub_sub_cancel_right (X e.2) (X e.1) (X ((idx e:ℝ)*s))]
    exact (abs_sub _ _).trans (add_le_add hR hL)
  have hsq : (X e.2-X e.1)^2 ≤ (2*M (idx e))^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  calc
    (X e.2-X e.1)^2/(e.2-e.1) ≤ (2*M (idx e))^2/s :=
      (div_le_div_of_nonneg_right hsq (hs.le.trans hw)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hs hw)
    _ = (4/s)*(M (idx e))^2 := by ring

/-- The three successive increments of a clipped grid primitive telescope
separately. No monotonicity outside the unit interval is needed. -/
theorem window_energy {A : ℝ → ℝ} {s : ℝ} (hA : MonotoneOn A (Icc 0 1))
    (hs : 0 < s) (N : ℕ) :
    ∑ j ∈ Finset.range N, (A (min 1 (((j:ℝ)+3)*s)) - A (min 1 ((j:ℝ)*s))) ≤
      3*(A 1-A 0) := by
  let p := fun j : ℕ => min 1 ((j:ℝ)*s)
  let F := fun j : ℕ => A (p j) + A (p (j+1)) + A (p (j+2))
  have hp (j) : p j ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩
  have lo (j) := hA (left_mem_Icc.mpr zero_le_one) (hp j) (hp j).1
  have hi (j) := hA (hp j) (right_mem_Icc.mpr zero_le_one) (hp j).2
  have step (j : ℕ) : A (min 1 (((j:ℝ)+3)*s)) - A (min 1 ((j:ℝ)*s)) = F (j+1)-F j := by
    unfold F
    rw [show j+1+1 = j+2 by omega,show j+1+2 = j+3 by omega]
    have h : p (j+3) = min 1 (((j:ℝ)+3)*s) := by unfold p; push_cast; rfl
    rw [h]
    change _ - A (p j) = _
    ring
  simp_rw [step]
  rw [Finset.sum_range_sub]
  unfold F
  linarith only [lo 0,lo 1,lo 2,hi N,hi (N+1),hi (N+2)]

end OracleCount.HaarRisk
