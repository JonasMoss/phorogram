module
public import GridCounts.StableTollOverlap
import Mathlib.Tactic

/-! # Height closeness controls splitting on an interior edge

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Apply the midpoint exchange to a signed optimum between two fixed
reference knots, even if its optimal prefix does not start at zero.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}
variable {H : ℝ} {K i : ℕ}

/-- The competing interval may sit anywhere in the path. Its interpolant
is evaluated on a whole route z that agrees with y on this interval. -/
theorem Route.toll_overlap_close {P : ℝ} (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (ox : BestPath S (fee W id 0) x j)
    (ha : a ≤ i) (hi : i < b) (hb : b ≤ j)
    (hy : Route S (x a) (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hz : Route S 0 r z n) (hn : a+m ≤ n) (he : ∀ d ≤ m, z (a+d) = y d)
    (hp : 0 < P) (hv : v ≤ P/2) (hh : 16*H^2 ≤ P*(x (i+1)-x i))
    (hf : ∀ t ∈ Icc (x i) (x (i+1)), |rampHeight W x j t - rampHeight W z n t| ≤ H) :
    tollOverlap S W x a i b v ≤ P := by
  by_contra! h
  have hij := hi.trans_le hb
  have hxi := hx.inc i hij
  let t := (x i+x (i+1))/2
  have ht : t ∈ Icc (x i) (x (i+1)) := by
    unfold t
    exact ⟨by linarith only [hxi],by linarith only [hxi]⟩
  have hta := (hx.mono.monotoneOn (ha.trans hij.le) hij.le ha).trans ht.1
  have htb : t < x b := lt_of_lt_of_le (show t < x (i+1) by unfold t; linarith only [hxi])
    (hx.mono.monotoneOn hij hb hi)
  have ht' : t < y m := htb.trans_eq hy.right.symm
  have hm : ∃ k, t < y k := ⟨m,ht'⟩
  obtain ⟨k,hk,hl,hr⟩ : ∃ k < m, y k ≤ t ∧ t < y (k+1) := by
    have hj := Nat.find_min' hm ht'
    have hk := Nat.find_spec hm
    generalize he : Nat.find hm = k at hj hk
    cases k with
    | zero => exact (hk.not_ge (hy.left.trans_le hta)).elim
    | succ k => exact ⟨k,hj,le_of_not_gt (Nat.find_min hm (show k < Nat.find hm by omega)),hk⟩
  have hxy := ht.1.trans_lt hr
  have hyx : y k < x (i+1) := hl.trans_lt (by unfold t; linarith only [hxi])
  have hc (p : ℝ) (hp₁ : y k ≤ p) (hp₂ : p ≤ y (k+1)) :
      rampHeight W z n p = splitChord W p (y k) (y (k+1)) := by
    have h₁ : z (a+k) = y k := he k hk.le
    have h₂ : z (a+k+1) = y (k+1) := by rw [add_assoc,he _ hk]
    rw [hz.rampHeight_chord W (by omega : a+k < n) (by rwa [h₁]) (by rwa [h₂]),h₁,h₂]
  apply (h.trans_le (hx.toll_overlap_cross hs ha hi hb hy oy hk hxy hyx)).not_ge
  apply toll_mid_bound hxi (hy.inc k hk) hl hr.le hp hh
  · intro p hpe hp₁ hp₂
    obtain ⟨d,hd,rfl⟩ : ∃ d ≤ m, y d = p := by
      rcases hpe with rfl|rfl
      · exact ⟨k,hk.le,rfl⟩
      exact ⟨k+1,hk,rfl⟩
    have h₁ := ox.splitSurplus_nonneg hij (hy.mem _ hd) hp₁ hp₂
    have h₂ := hf _ ⟨hp₁,hp₂⟩
    have hp' : rampHeight W z n (y d) = W (y d) := by
      rw [← he d hd,hz.rampHeight_knot W (by omega : a+d ≤ n)]
    rw [hx.rampHeight_chord W hij hp₁ hp₂,hp',abs_sub_comm] at h₂
    exact (sub_nonneg.mp h₁).trans h₂
  · intro p hpe hp₁ hp₂
    obtain ⟨d,hd,hd',rfl⟩ : ∃ d, i ≤ d ∧ d ≤ i+1 ∧ x d = p := by
      rcases hpe with rfl|rfl
      · exact ⟨i,le_rfl,i.le_succ,rfl⟩
      · exact ⟨_,i.le_succ,le_rfl,rfl⟩
    have hdj := hd'.trans hij
    have h₁ := hx.toll_overlap_insert hs ox ha hi hb hd hd' hy oy hk hp₁ hp₂
    have h₂ := hf _ ⟨hx.mono.monotoneOn hij.le hdj hd,hx.mono.monotoneOn hdj hij hd'⟩
    rw [hx.rampHeight_knot W hdj,hc _ hp₁.le hp₂.le] at h₂
    exact ⟨by linarith only [h,h₁,hv],h₂⟩
  · have h₁ := hf t ht
    rw [hx.rampHeight_chord W hij ht.1 ht.2,hc t hl hr.le] at h₁
    exact h₁

end OracleCount.GridCone
