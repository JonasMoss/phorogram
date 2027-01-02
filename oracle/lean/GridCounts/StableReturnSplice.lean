module
public import GridCounts.StableReturn
public import GridCounts.StableTurnDef
import Mathlib.Tactic

/-! # Splicing through two returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A piece of the rival can replace a piece of the optimum without
sharing a knot at either end. Only the reduced costs inside the
piece and those of the two connecting edges appear in the loss.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r H s γ : ℝ} {F : ℝ → ℝ → ℝ} {W : ℝ → ℝ}
  {x y : ℕ → ℝ} {j m a b c d : ℕ}

theorem splice_connect (hs : (S ∩ Icc l r).Finite) (hx : Route S l r x j)
    (hb : BestPath S F x j) (hy : Route S l r y m) (hab : a ≤ b) (hbj : b ≤ j)
    (hcd : c ≤ d) (hdm : d ≤ m) (hl : x a < y c) (hr : y d < x b) :
    ∃ z : ℕ → ℝ, Route S l r z (a+(d-c+2)+(j-b)) ∧
      (∀ i ≤ d-c, z (a+1+i) = y (c+i)) ∧
      (∀ i ≤ a, z i = x i) ∧ (∀ i ≤ j-b, z (a+(d-c+2)+i) = x (b+i)) ∧
      pathCost F z 0 (a+(d-c+2)+(j-b)) - segmentValue S l r F =
        edgeExcess S l F (x a) (y c) +
        (∑ t ∈ Finset.Ico c d, edgeExcess S l F (y t) (y (t+1))) +
        edgeExcess S l F (y d) (x b) := by
  let v (i : ℕ) := if i = 0 then x a else if i ≤ d-c+1 then y (c+(i-1)) else x b
  have h₀ : v 0 = x a := by simp [v]
  have h₁ : v (d-c+2) = x b := by simp [v]
  have hv (i) (hi : i ≤ d-c) : v (1+i) = y (c+i) := by
    rw [add_comm 1]
    simp [v,hi]
  have hd : v (d-c+1) = y d := by
    rw [add_comm,hv _ le_rfl,Nat.add_sub_of_le hcd]
  have hmem (i : ℕ) (hi : i ≤ d-c+2) : v i ∈ S := by
    unfold v
    split
    · exact hx.mem _ (hab.trans hbj)
    split
    · exact hy.mem _ (by omega)
    exact hx.mem _ hbj
  have hinc (i : ℕ) (hi : i < d-c+2) : v i < v (i+1) := by
    by_cases h : i = 0
    · rw [h,h₀,show 0+1 = 1+0 by rfl,hv _ (Nat.zero_le _)]
      exact hl
    by_cases h' : i = d-c+1
    · rwa [h',hd,h₁]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [show i.succ = 1+i by omega,Nat.add_assoc 1 i 1,
      hv _ (by omega),hv _ (by omega),← Nat.add_assoc c i 1]
    exact hy.inc _ (by omega)
  obtain ⟨z,hz₀,hz₁,hzm,hzi,hleft,hz,hright,he⟩ :=
    hb.splice_path hab hbj v (d-c+2) h₀ h₁ hmem hinc
  refine ⟨z,⟨hz₀.trans hx.left,hz₁.trans hx.right,hzm,hzi⟩,?_,hleft,hright,?_⟩
  · intro i hi
    rw [Nat.add_assoc,hz _ (by omega),hv _ hi]
  have hp : pathCost F v 1 (d-c+1) = pathCost F y c d := by
    simpa only [Nat.add_sub_of_le hcd,add_comm 1 (d-c)] using
      pathCost_shift F (x := v) (y := y) (a := 1) (b := c) (m := d-c) hv
  have hf : pathCost F v 0 (d-c+2) = F (x a) (y c) + pathCost F y c d + F (y d) (x b) := by
    rw [← pathCost_add F v (Nat.zero_le (d-c+1)) (Nat.le_succ _),
      ← pathCost_add F v (Nat.zero_le 1) (by omega : 1 ≤ d-c+1),hp,
      pathCost_single F v (d-c+1),hd,h₁]
    have hhead := pathCost_single F v 0
    have hone : v 1 = y c := hv 0 (Nat.zero_le _)
    rw [hhead,h₀,hone]
  rw [he,hf,edgeExcess_segment S l F y hcd,← hx.optimum_cost hs hb]
  unfold edgeExcess
  linarith only [hx.optimum_segment hs hb hab hbj,pathCost_add F x (Nat.zero_le a) hab,
    pathCost_add F x (Nat.zero_le b) hbj]

theorem splice_returns (hf : (S ∩ Icc l r).Finite) (hx : Route S l r x j)
    (ho : BestPath S (fee W id 0) x j) (hy : Route S l r y m)
    (hab : a ≤ b) (hb : b < j) (hcd : c ≤ d) (hd : d ≤ m) (hs : 0 < s)
    (hl : closeReturn W H s (x a) (y c) (x (a+1)))
    (hr : closeReturn W H s (x b) (y d) (x (b+1)))
    (hg : (∑ i ∈ Finset.Ico c d, edgeExcess S l (fee W id 0) (y i) (y (i+1))) ≤ γ) :
    ∃ z : ℕ → ℝ, turnNear S l r (γ+4*H^2/s) W z (a+(d-c+2)+(j-(b+1))) ∧
      (∀ i ≤ d-c, z (a+1+i) = y (c+i)) ∧
      (∀ i ≤ a, z i = x i) ∧ (∀ i ≤ j-(b+1), z (a+(d-c+2)+i) = x (b+1+i)) := by
  have ha := hab.trans_lt hb
  have h₀ : l ∈ S := hx.left ▸ hx.mem 0 (Nat.zero_le _)
  have h₁ := (hl.excess hs hf h₀ (hx.site ha.le) (hy.site (hcd.trans hd)) (hx.site ha)).1
  have h₂ := (hr.excess hs hf h₀ (hx.site hb.le) (hy.site hd) (hx.site hb)).2
  rw [hx.edgeExcess_zero hf ho ha] at h₁
  rw [hx.edgeExcess_zero hf ho hb] at h₂
  obtain ⟨z,hz,hzy,hzl,hzr,he⟩ := splice_connect hf hx ho hy (by omega : a ≤ b+1) hb
    hcd hd (sub_pos.mp (hs.trans_le hl.1)) (sub_pos.mp (hs.trans_le hr.2.1))
  refine ⟨z,⟨hz,?_⟩,hzy,hzl,hzr⟩
  change pathCost _ _ _ _ ≤ segmentValue S l r (fee W id 0) + _
  rw [show 4*H^2/s = 2*H^2/s + 2*H^2/s by ring]
  linarith only [he,hg,h₁,h₂]

end OracleCount.GridCone
