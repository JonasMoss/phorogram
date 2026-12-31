module
public import GridCounts.StablePrune
public import GridCounts.StableRefineCharge
public import GridCounts.StableSplice
public import GridCounts.StableTurnDef
import Mathlib.Tactic

/-! # A fine edge and the coarse bin containing it

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A best subsequence at zero price excludes profitable insertions at
every original site. The total excess also bounds the loss on each
segment compared with its chord.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r γ : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m i a b n : ℕ}

theorem turnNear.chord_cost (hy : turnNear S l r γ W y m) (hs : (S ∩ Icc l r).Finite)
    (hab : a < b) (hb : b ≤ m) :
    pathCost (fee W id 0) y a b - fee W id 0 (y a) (y b) ≤ γ := by
  let F := fee W id 0
  have he := hy.1.edgeExcess_bound hs F (I:=Finset.Ico a b)
    (fun i hi => (Finset.mem_Ico.mp hi).2.trans_le hb)
  rw [edgeExcess_segment _ _ _ _ hab.le] at he
  have hn := edgeExcess_nonneg hs (show l ∈ S from hy.1.left ▸ hy.1.mem 0 (Nat.zero_le _))
    (hy.1.site (hab.le.trans hb)) (hy.1.site hb) (hy.1.mono (hab.le.trans hb) hb hab) F
  have hv : pathCost F y 0 m ≤ segmentValue S l r F + γ := hy.2
  unfold edgeExcess at hn
  change pathCost F y a b - F (y a) (y b) ≤ γ
  linarith only [he,hn,hv]

theorem Route.coarse_cover (hx : Route S l r x j) (hy : Route S l r y m)
    (hsub : ∀ i ≤ j, x i ∈ y '' Iic m) (hn : n < m) :
    ∃ i < j, ∃ a b, a ≤ n ∧ n < b ∧ b ≤ m ∧ y a = x i ∧ y b = x (i+1) := by
  have hr : y n < x j := by
    rw [hx.right,← hy.right]
    exact hy.inc n hn |>.trans_le (hy.mono.monotoneOn hn (le_refl m) hn)
  have h : ∃ k, y n < x k := ⟨j,hr⟩
  have hj := Nat.find_min' h hr
  have h₁ := Nat.find_spec h
  generalize hi : Nat.find h = t at hj h₁
  cases t with
  | zero =>
    rw [hx.left,← hy.left] at h₁
    exact (h₁.not_ge (hy.mono.monotoneOn (Nat.zero_le _) hn.le (Nat.zero_le n))).elim
  | succ t =>
    have h₀ := le_of_not_gt (Nat.find_min h (show t < Nat.find h by omega))
    obtain ⟨a,ha,he⟩ := hsub t (by omega)
    obtain ⟨b,hb,hf⟩ := hsub (t+1) hj
    refine ⟨t,hj,a,b,?_,?_,hb,he,hf⟩
    · by_contra! hna
      exact h₀.not_gt ((hy.mono hn.le ha hna).trans_eq he)
    · by_contra! hbn
      exact h₁.not_ge (hf.symm.trans_le (hy.mono.monotoneOn hb hn.le hbn))

theorem Route.coarse_interior (hx : Route S l r x j) (hy : Route S l r y m)
    (hi : i < j) (hb : b ≤ m) (hl : y a = x i) (hr : y b = x (i+1))
    (ha' : a < n) (hb' : n < b) : ¬UsesSite x j (y n) := by
  rintro ⟨k,hk,h⟩
  rcases le_or_gt k i with he|he
  · have h₁ := hx.mono.monotoneOn hk hi.le he
    have h₂ := hy.mono (ha'.le.trans (hb'.le.trans hb)) (hb'.le.trans hb) ha'
    exact h₂.not_ge (h.symm.trans_le (h₁.trans_eq hl.symm))
  · have h₁ := hx.mono.monotoneOn hi hk he
    have h₂ := hy.mono (hb'.le.trans hb) hb hb'
    exact h₂.not_ge (hr.trans_le (h₁.trans_eq h))

theorem Route.coarse_surplus (hy : Route S l r y m)
    (hx : BestPath (y '' Iic m) (fee W id 0) x j) (hi : i < j)
    (hb : b ≤ m) (hl : y a = x i) (hr : y b = x (i+1))
    (n : ℕ) (hn : n ∈ Finset.Icc a b) : 0 ≤ splitSurplus W (y a) (y b) (y n) := by
  obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
  rw [hl,hr]
  exact hx.splitSurplus_nonneg hi ⟨n,hn₂.trans hb,rfl⟩
    (hl.symm.trans_le (hy.mono.monotoneOn (hn₁.trans (hn₂.trans hb)) (hn₂.trans hb) hn₁))
    ((hy.mono.monotoneOn (hn₂.trans hb) hb hn₂).trans_eq hr)

end OracleCount.GridCone
