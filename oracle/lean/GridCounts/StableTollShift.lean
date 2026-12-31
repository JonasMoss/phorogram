module
public import GridCounts.StableVisitSwitch
public import GridCounts.StableFar
import Mathlib.Tactic

/-! # Moving an optimal knot by at most its split radius

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The cost increase is at most three times the height displacement bound times
the larger incident width. This estimate works for shifts in both directions.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r a b z e f s R σ γ v d c : ℝ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {i j m n : ℕ}

theorem BestPath.toll_radius (ox : BestPath S (fee W id 0) x j) (hi : i+2 ≤ j) :
    |W (x (i+1)) - splitChord W (x (i+1)) (x i) (x (i+2))| ≤
      splitRadius (x (i+1)) (x i) (x (i+2)) := by
  have hl := ox.inc i (show i < j by omega)
  have hr := ox.inc (i+1) hi
  have hm := sub_nonpos.mpr (ox.no_merge hi)
  rw [split_fee_identity W hl hr] at hm
  have h₁ := sub_pos.mpr hl
  have h₂ := sub_pos.mpr hr
  have h₃ := sub_pos.mpr (hl.trans hr)
  apply le_of_sq_le_sq _ (by unfold splitRadius; positivity)
  rw [sq_abs]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hm (by positivity))

private theorem toll_fee_change (hl : a < z) (hr : z < b) (hw : z-a ≤ s) (hw' : b-z ≤ s)
    (ha : V a = W a) (hb : V b = W b) (hp : V z = W z + d) (hd : |d| ≤ R)
    (hR : R ≤ splitRadius z a b) (he : |W z - splitChord W z a b| ≤ splitRadius z a b) :
    (fee V id 0 a z + fee V id 0 z b) - (fee W id 0 a z + fee W id 0 z b) ≤ 3*s*R := by
  have hm : fee V id 0 a b = fee W id 0 a b := by simp [fee,energy,ha,hb]
  have hc : splitChord V z a b = splitChord W z a b := by simp [splitChord,ha,hb]
  have h₁ := split_fee_identity W hl hr
  have h₂ := split_fee_identity V hl hr
  rw [hc,hp,hm] at h₂
  have hR' := (abs_nonneg d).trans hd
  have ht : (W z + d - splitChord W z a b)^2 - (W z - splitChord W z a b)^2 ≤
      3 * splitRadius z a b * R := by
    have h := (le_abs_self _).trans (show |(W z - splitChord W z a b)*d| ≤
        splitRadius z a b * R by rw [abs_mul]; exact mul_le_mul he hd (abs_nonneg _) (hR'.trans hR))
    have hh := mul_le_mul (hd.trans hR) hd (abs_nonneg d) (hR'.trans hR)
    rw [← sq,sq_abs] at hh
    linarith only [hh,h]
  have hl' := sub_pos.mpr hl
  have hr' := sub_pos.mpr hr
  have hlr := sub_pos.mpr (hl.trans hr)
  have hp' := mul_le_mul_of_nonneg_left ht (show 0 ≤ (b-a)/((z-a)*(b-z)) by positivity)
  rw [show (b-a)/((z-a)*(b-z)) * (3 * splitRadius z a b * R) = 3*((b-a)/2)*R by
    unfold splitRadius; field_simp] at hp'
  linarith only [hp',h₁,h₂,mul_le_mul_of_nonneg_right (show (b-a)/2 ≤ s by linarith) hR']

theorem Route.toll_change (hx : Route S l r x j) (ox : BestPath S (fee W id 0) x j)
    (hi : i+2 ≤ j) (hp : x (i+1) = z) (hw : z - x i ≤ s) (hw' : x (i+2) - z ≤ s)
    (hd : |d| ≤ R) (hR : R ≤ splitRadius z (x i) (x (i+2)))
    (hV : ∀ a ∈ S ∩ Icc l r, V a = W a + if a=z then d else 0) :
    pathCost (fee V id 0) x 0 j - pathCost (fee W id 0) x 0 j ≤ 3*s*R := by
  have hi' : i < j := by omega
  have hl : x i < z := (hx.inc i hi').trans_eq hp
  have hr : z < x (i+2) := hp.symm.trans_lt (hx.inc (i+1) hi)
  have ha : V (x i) = W (x i) := by rw [hV _ (hx.site hi'.le),ite_eq_right hl.ne,add_zero]
  have hb : V (x (i+2)) = W (x (i+2)) := by rw [hV _ (hx.site hi),ite_eq_right hr.ne',add_zero]
  have hp' : V z = W z + d := by rw [hV _ (hp ▸ hx.site hi'),ite_eq_left rfl]
  have he := ox.toll_radius hi
  rw [hp] at he
  have hm := toll_fee_change hl hr hw hw' ha hb hp' hd hR he
  have hf (Y : ℝ → ℝ) : pathCost (fee Y id 0) x 0 j =
      pathCost (fee Y id 0) x 0 i + fee Y id 0 (x i) z + fee Y id 0 z (x (i+2)) +
      pathCost (fee Y id 0) x (i+2) j := by
    rw [← pathCost_add _ _ (Nat.zero_le (i+2)) hi,
      ← pathCost_add _ _ (Nat.zero_le (i+1)) (Nat.le_succ _),pathCost_single,
      ← pathCost_add _ _ (Nat.zero_le i) (Nat.le_succ _),pathCost_single,hp]
  have hleft : ∀ k, 0 ≤ k → k ≤ i → x k ≠ z := fun k _ hk =>
    ((hx.mono.monotoneOn (show k ≤ j by omega) hi'.le hk).trans_lt hl).ne
  have hright : ∀ k, i+2 ≤ k → k ≤ j → x k ≠ z := fun k hk hj =>
    (hr.trans_le (hx.mono.monotoneOn hi hj hk)).ne'
  have hv (a) (h : a ∈ S ∩ Icc l r) :
      V a = W a + if a=z then -((-1:ℝ)*d) else 0 := by simpa using hV a h
  rw [hf W,hf V,hx.turn_cost_same 0 i hi'.le hleft hv,
    hx.turn_cost_same (i+2) j le_rfl hright hv]
  linarith only [hm]

end OracleCount.GridCone
