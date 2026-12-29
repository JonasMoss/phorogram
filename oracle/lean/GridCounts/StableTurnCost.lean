module
public import GridCounts.StableTurnDef
import Mathlib.Tactic

/-! # Lowering a route cost at a disputed turn

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
A height shift towards the chord affects only the two incident
edges. Their drop in cost is controlled by the shorter width.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r a b p s R σ γ z : ℝ} {W V : ℝ → ℝ}
  {x : ℕ → ℝ} {i j : ℕ}

theorem turn_fee_drop (hl : a < p) (hr : p < b) (hw : p-a ≤ s)
    (hσ : |σ| = 1) (hz : 0 < z) (hzR : z ≤ R)
    (ha : V a = W a) (hb : V b = W b) (hp : V p = W p + -(σ*z))
    (he : R ≤ σ*(W p - splitChord W p a b)) :
    z*R/s ≤ (fee W id 0 a p + fee W id 0 p b) -
      (fee V id 0 a p + fee V id 0 p b) := by
  have hm : fee V id 0 a b = fee W id 0 a b := by simp [fee,energy,ha,hb]
  have hc : splitChord V p a b = splitChord W p a b := by simp [splitChord,ha,hb]
  have hsq : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  have h₁ := split_fee_identity W hl hr
  have h₂ := split_fee_identity V hl hr
  rw [hc,hp,hm] at h₂
  have hbnd :
      z*R ≤ (W p-splitChord W p a b)^2 - (W p + -(σ*z) - splitChord W p a b)^2 := by
    have hzz := mul_le_mul_of_nonneg_left hzR hz.le
    have hze := mul_le_mul_of_nonneg_left he hz.le
    have hs : σ^2*z^2 = z^2 := by rw [hsq,one_mul]
    linarith only [hzz,hze,hs]
  have hd := sub_pos.mpr hl
  have hd' := sub_pos.mpr hr
  have hlow : 1/s ≤ (b-a)/((p-a)*(b-p)) := by
    refine (one_div_le_one_div_of_le hd hw).trans ?_
    rw [div_le_div_iff₀ hd (by positivity)]
    nlinarith only [mul_nonneg hd.le hd.le]
  rw [div_eq_mul_one_div, mul_comm (z*R)]
  refine (mul_le_mul hlow hbnd (mul_nonneg hz.le (hz.le.trans hzR))
    (by have := hl.trans hr; exact div_nonneg (sub_nonneg.mpr this.le) (by positivity))).trans ?_
  linarith only [h₁,h₂]

theorem Route.turn_cost_same (hx : Route S l r x j) (h₁ h₂ : ℕ) (hj : h₂ ≤ j)
    (he : ∀ k, h₁ ≤ k → k ≤ h₂ → x k ≠ p)
    (hV : ∀ a ∈ S ∩ Icc l r, V a = W a + if a=p then -(σ*z) else 0) :
    pathCost (fee V id 0) x h₁ h₂ = pathCost (fee W id 0) x h₁ h₂ := by
  refine Finset.sum_congr rfl ?_
  intro k hk
  obtain ⟨h₀,hk⟩ := Finset.mem_Ico.mp hk
  simp only [fee,energy,hV _ (hx.site (hk.le.trans hj)),hV _ (hx.site (show k+1 ≤ j by omega)),
    ite_eq_right (he k h₀ hk.le),ite_eq_right (he (k+1) (by omega) hk),add_zero]

theorem Route.turn_cost_drop (hx : Route S l r x j) (hi : i+2 ≤ j) (hp : x (i+1) = p)
    (hw : p - x i ≤ s) (hσ : |σ| = 1) (hz : 0 < z) (hzR : z ≤ R)
    (hV : ∀ a ∈ S ∩ Icc l r, V a = W a + if a=p then -(σ*z) else 0)
    (he : R ≤ σ*(W p - splitChord W p (x i) (x (i+2)))) :
    z*R/s ≤ pathCost (fee W id 0) x 0 j - pathCost (fee V id 0) x 0 j := by
  have hi' : i < j := by omega
  have hl : x i < p := (hx.inc i hi').trans_eq hp
  have hr : p < x (i+2) := hp.symm.trans_lt (hx.inc (i+1) hi)
  have ha : V (x i) = W (x i) := by rw [hV _ (hx.site hi'.le),ite_eq_right hl.ne,add_zero]
  have hb : V (x (i+2)) = W (x (i+2)) := by rw [hV _ (hx.site hi),ite_eq_right hr.ne',add_zero]
  have hp' : V p = W p + -(σ*z) := by rw [hV _ (hp ▸ hx.site hi'),ite_eq_left rfl]
  have hm := turn_fee_drop hl hr hw hσ hz hzR ha hb hp' he
  have hf (Y : ℝ → ℝ) : pathCost (fee Y id 0) x 0 j =
      pathCost (fee Y id 0) x 0 i + fee Y id 0 (x i) p + fee Y id 0 p (x (i+2)) +
      pathCost (fee Y id 0) x (i+2) j := by
    rw [← pathCost_add _ _ (Nat.zero_le (i+2)) hi,
      ← pathCost_add _ _ (Nat.zero_le (i+1)) (Nat.le_succ _),pathCost_single,
      ← pathCost_add _ _ (Nat.zero_le i) (Nat.le_succ _),pathCost_single,hp]
  have hleft : ∀ k, 0 ≤ k → k ≤ i → x k ≠ p := fun k _ hk =>
    ((hx.mono.monotoneOn (show k ≤ j by omega) hi'.le hk).trans_lt hl).ne
  have hright : ∀ k, i+2 ≤ k → k ≤ j → x k ≠ p := fun k hk hj =>
    (hr.trans_le (hx.mono.monotoneOn hi hj hk)).ne'
  rw [hf W,hf V,hx.turn_cost_same 0 i hi'.le hleft hV,
    hx.turn_cost_same (i+2) j le_rfl hright hV]
  linarith only [hm]

end OracleCount.GridCone
