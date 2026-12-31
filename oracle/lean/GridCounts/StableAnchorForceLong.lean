module
public import GridCounts.StableAnchorForceCost
import Mathlib.Tactic

/-! # A cost drop forces a long incident edge

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Moving the height back and deleting the knot are two tests against
the old minimum. Together they control the quadratic correction
without a lower bound for the new incident lengths.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


variable {S : Set ℝ} {l r A B p T σ z v : ℝ} {W V : ℝ → ℝ}
  {x : ℕ → ℝ} {i j : ℕ}

private theorem anchor_long (hA : 0 < A) (hB : 0 < B) (hT : 0 < T)
    (hz : 0 < z) (hσ : |σ| = 1)
    (hmove : T*z ≤ 2*(σ*v)*z + (1/A+1/B)*z^2)
    (hdel : T*z ≤ splitGain A B |v|) :
    T/10 < A ∨ T/10 < B := by
  have hm : T ≤ 2*(σ*v) + (1/A+1/B)*z :=
    le_of_mul_le_mul_right (by linarith only [hmove]) hz
  have he : (1/A+1/B)*splitGain A B |v| = (A+B)^2/4-v^2 := by
    rw [splitGain,sq_abs]
    field_simp
    ring
  have hi := (mul_le_mul_of_nonneg_left hdel (by positivity : 0 ≤ 1/A+1/B)).trans_eq he
  have hv : (σ*v)^2 = v^2 := by rw [mul_pow,← sq_abs σ,hσ,one_pow,one_mul]
  by_contra! h
  have hq := pow_le_pow_left₀ (add_pos hA hB).le (add_le_add h.1 h.2) 2
  linarith only [mul_le_mul_of_nonneg_left hm hT.le,hi,hv,hq,sq_nonneg (σ*v-T/2),
    mul_nonneg (by positivity : 0 ≤ 1/A+1/B) (mul_pos hT hz).le,
    sq_nonneg (σ*v),sq_pos_of_pos hT]

private theorem anchor_delete (hs : (S ∩ Icc l r).Finite)
    (hx : Route S l r x j) (hi : i+2 ≤ j) (W : ℝ → ℝ) :
    segmentValue S l r (fee W id 0) ≤ pathCost (fee W id 0) x 0 j +
      splitGain (x (i+1)-x i) (x (i+2)-x (i+1)) |edgeTurn W (x i) (x (i+1)) (x (i+2))| := by
  have h₁ := hx.inc i (by omega)
  have h₂ := hx.inc (i+1) hi
  have he := hx.edgeExcess_bound hs (fee W id 0) (I := {i,i+1}) (by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    omega)
  have hd := edgeExcess_nonneg hs (hx.left ▸ hx.mem 0 (Nat.zero_le _))
    (hx.site (show i ≤ j by omega)) (hx.site hi) (h₁.trans h₂) (fee W id 0)
  rw [Finset.sum_pair (by omega : i ≠ i+1)] at he
  unfold edgeExcess at he hd
  rw [← fee_splitGain W h₁ h₂]
  linarith only [he,hd]

theorem Route.anchor_long_of_drop (hs : (S ∩ Icc l r).Finite)
    (hx : Route S l r x j) (hi : i+2 ≤ j) (hp : x (i+1) = p)
    (hσ : |σ| = 1) (hT : 0 < T) (hz : 0 < z)
    (hV : ∀ a ∈ S ∩ Icc l r, V a = W a + if a=p then σ*z else 0)
    (hd : pathCost (fee V id 0) x 0 j + T*z ≤ segmentValue S l r (fee W id 0)) :
    T/10 < x (i+1)-x i ∨ T/10 < x (i+2)-x (i+1) := by
  subst p
  have hi' : i < j := by omega
  have h₁ := hx.inc i hi'
  have h₂ := hx.inc (i+1) hi
  have he : ∀ a ∈ S ∩ Icc l r, W a = V a + if a=x (i+1) then -σ*z else 0 := by
    intro a ha
    rw [hV a ha]
    split <;> ring
  have hm := hx.anchor_cost_difference hi rfl (by rw [abs_neg,hσ] : |-σ| = 1) he
  have hmin : segmentValue S l r (fee W id 0) ≤ pathCost (fee W id 0) x 0 j :=
    (hx.minimum (P := fun _ _ => True) trivial hs _).2
      (mem_routeCosts.mpr ⟨x,j,hx,trivial,rfl⟩)
  have ha : V (x i) = W (x i) := by
    rw [hV _ (hx.site hi'.le),ite_eq_right h₁.ne,add_zero]
  have hb : V (x (i+2)) = W (x (i+2)) := by
    rw [hV _ (hx.site hi),ite_eq_right h₂.ne',add_zero]
  have hc : fee V id 0 (x i) (x (i+2)) = fee W id 0 (x i) (x (i+2)) := by
    simp only [fee,energy,ha,hb]
  have hdel := anchor_delete hs hx hi W
  rw [← fee_splitGain W h₁ h₂] at hdel
  have hdiff := anchor_edge_difference h₁ h₂ hσ ha hb
    (show V (x (i+1)) = W (x (i+1)) + σ*z by rw [hV _ (hx.site hi'),ite_eq_left rfl])
  refine anchor_long (v := edgeTurn V (x i) (x (i+1)) (x (i+2))) (sub_pos.mpr h₁)
    (sub_pos.mpr h₂) hT hz hσ ?_ ?_
  · linarith only [hd,hmin,hm]
  · rw [← fee_splitGain V h₁ h₂,hc]
    linarith only [hd,hdel,hdiff,hx.anchor_cost_difference hi rfl hσ hV]

end OracleCount.GridCone
