module
public import Penalised.FastSlopeSumOffer
import Mathlib.Tactic

/-! Merging any touching pair containing a short interval saves at least one fee, including a pair at the very edge. See oracle/notes/response-pressure.md, Terminal comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumTerminalPair
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumBounds
  SlopeSumMarked SlopeSumTrial SlopeSumTileBound SlopeSumOffer ShapeResidual ScanPower
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B D S : Bins}
  {a b c u w h L p m U l r x y z α K M T R γ q v s J : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ} {e d : ℝ × ℝ}


theorem neighbour (hB : Piece x y B) (he : (a,b) ∈ B)
    (hs : b-a ≤ u) (ht : u < y-x) :
    ∃ l t r, (l,t) ∈ B ∧ (t,r) ∈ B ∧ (t-l ≤ u ∨ r-t ≤ u) := by
  obtain ⟨ha,hab,hb⟩ := hB.proper (a,b) he
  change x ≤ a at ha
  change a < b at hab
  change b ≤ y at hb
  rcases hb.lt_or_eq with h|h
  · obtain ⟨⟨t,c⟩,hd,hz⟩ := hB.covers b ⟨by linarith,h⟩
    change t ≤ b ∧ b < c at hz
    have ht' : b = t := by
      rcases hB.sep (a,b) he (t,c) hd with ha'|hb'|hc'
      · exact (hz.2.ne (congrArg Prod.snd ha')).elim
      · exact hb'.antisymm hz.1
      exact ((hab.trans hz.2).not_ge hc').elim
    subst t
    exact ⟨a,b,c,he,hd,.inl hs⟩
  have ha' : x < a := by linarith
  let F := fun t : ℝ => if t = a then (1:ℝ) else 0
  have hu := ShapePatch.sum_sub hB (by linarith) F
  rw [Finset.sum_sub_distrib,show F y = 0 by simp [F,show y ≠ a by linarith],
    show F x = 0 by simp [F,ha'.ne],sub_zero] at hu
  have ht' : 1 ≤ ∑ e ∈ B, F e.1 :=
    (show 1 = F (a,b).1 by simp [F]).trans_le
      (Finset.single_le_sum (f := fun e : ℝ × ℝ => F e.1)
        (fun _ _ => by unfold F; split <;> norm_num) he)
  by_contra hn
  have hz : ∑ e ∈ B, F e.2 = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨l,t⟩ hl
    exact ite_eq_right (fun hta : t = a => hn ⟨l,a,b,hta ▸ hl,he,.inr hs⟩)
  linarith

theorem trial_merge {H : ℝ × ℝ → ℝ} (hfit : Trial w x y 1 H B)
    (hw : 0 < w) (ha : (a,b) ∈ B) (hb : (b,c) ∈ B) :
    H (a,c) ≤ H (a,b) + H (b,c) + 1 := by
  have h₁ : w ≤ b-a := hfit.feasible.2 _ ha
  have h₂ : w ≤ c-b := hfit.feasible.2 _ hb
  have hd := (Feasible.singleton hw h₁).append (Feasible.singleton hw h₂)
    (by linarith) (by linarith)
  have hm := hfit.patch (Finset.union_subset (Finset.singleton_subset_iff.mpr ha)
    (Finset.singleton_subset_iff.mpr hb)) hd.1
    (Feasible.singleton hw (by linarith)) (hfit.feasible.1.proper _ ha).1
    (hfit.feasible.1.proper _ hb).2.2
  rwa [Finset.sum_union ((Feasible.singleton hw h₁).1.disjoint (Feasible.singleton hw h₂).1),
    Finset.sum_singleton,Finset.sum_singleton,Finset.sum_singleton] at hm

theorem saving (hab : a < b) (hbc : b < c) (hq : 0 ≤ q)
    (hs : b-a ≤ h/L^6 ∨ c-b ≤ h/L^6) :
    q + fee h L q (a,c) ≤ fee h L q (a,b) + fee h L q (b,c) := by
  simp only [fee]
  split_ifs <;> rcases hs with hs|hs <;> linarith

theorem allowance (hfit : Trial w x y 1 (marked α p Y (reward γ f h L K v q Y)) B)
    (hw : 0 < w) (ha : (a,b) ∈ B) (hb : (b,c) ∈ B) (hv : |v| ≤ 1)
    (hK : 0 ≤ K) (hq : 0 ≤ q) (hs : b-a ≤ h/L^6 ∨ c-b ≤ h/L^6) :
    q ≤ criterion α p Y {(a,b)} + criterion α p Y {(b,c)} - criterion α p Y {(a,c)} +
      3*K + 1 := by
  have h₁ := trial_merge hfit hw ha hb
  have h₂ := saving (show a < b from (hfit.feasible.1.proper _ ha).2.1)
    (show b < c from (hfit.feasible.1.proper _ hb).2.1) hq hs
  unfold marked reward at h₁
  linarith only [h₁,h₂,(abs_le.mp (SlopeSumOffer.weight hK hv γ f h L Y (a,b))).2,
    (abs_le.mp (SlopeSumOffer.weight hK hv γ f h L Y (b,c))).2,
    (abs_le.mp (SlopeSumOffer.weight hK hv γ f h L Y (a,c))).1]

end OracleCount.Penalised.Extreme.Fast.SlopeSumTerminalPair
