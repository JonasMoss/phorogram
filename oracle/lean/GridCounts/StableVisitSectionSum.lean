module
public import GridCounts.StableVisitSectionRecord
import Mathlib.Tactic

/-! # Adding up changes between shared knots across disjoint groups

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Bound the count discrepancy remaining after trimming both sections
to any two shared knots. The trimmed pieces are paid for separately
and only the difference between their counts matters.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {l r D v : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ}
    {a b j m : ℕ}
variable {G : ℕ → ℝ} {p : ℝ}

theorem visitSectionBudget.sum (hg : visitSectionBudget S W D x j v G)
    {ι : Type*} [Fintype ι] {A B : ι → ℕ} (ha : ∀ i, A i ≤ B i) (hb : ∀ i, B i ≤ j)
    (hd : Pairwise (fun i h => Disjoint (Ico (A i) (B i)) (Ico (A h) (B h)))) :
    ∑ i, (G (B i) - G (A i)) ≤ G j := by
  let f := fun n => G (n+1) - G n
  have hs : univ.biUnion (fun i => Ico (A i) (B i)) ⊆ range j := by
    intro i hi
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hi
    exact mem_range.mpr ((mem_Ico.mp hw).2.trans_le (hb w))
  have h := sum_le_sum_of_subset_of_nonneg (f:=f) hs (fun i hi _ =>
    sub_nonneg.mpr (hg.2.1 (mem_range.mp hi).le (mem_range.mp hi) (Nat.le_succ i)))
  rw [sum_biUnion (fun _ _ _ _ h => hd h)] at h
  unfold f at h
  rw [sum_range_sub,hg.1,sub_zero] at h
  exact le_trans (sum_le_sum fun i _ => (sum_Ico_sub G (ha i)).symm.le) h

/-- The part of the signed gap outside the chosen pair. In particular
an unmatched rival need only be charged its full signed gap. -/
def visitRim (σ H : ℝ) (x : ℕ → ℝ) (a b : ℕ) (y : ℕ → ℝ) (m : ℕ) : Prop :=
  σ*(((b-a:ℕ):ℝ)-m) ≤ H ∨
    ∃ e f s t : ℕ, a ≤ e ∧ e ≤ f ∧ f ≤ b ∧ s ≤ t ∧ t ≤ m ∧ y s = x e ∧ y t = x f ∧
      σ*((((b-a:ℕ):ℝ)-((f-e:ℕ):ℝ)) - (m-((t-s:ℕ):ℝ))) ≤ H

theorem visitSectionBudget.rim (hg : visitSectionBudget S W D x j v G) (hv : 0 < v)
    (hx : Route S l r x j) (hab : a ≤ b) (hb : b ≤ j) (hD : x b - x a ≤ D)
    {T : Set ℝ} {V : ℝ → ℝ} {c d H σ : ℝ}
    (hs : T ⊆ S) (hm : ∀ i, a ≤ i → i ≤ b → x i ∈ T)
    (he : ∀ z ∈ T, V z = W z - (c + d*z))
    (hp : |p| ≤ v) (hy : BestPath T (fee V id p) y m)
    (hσ : |σ| ≤ 1) (hr : visitRim σ H x a b y m) :
    σ*(((b-a:ℕ):ℝ)-m) ≤ H + (G b - G a) := by
  rcases hr with h|⟨e,f,s,t,hae,hef,hfb,hst,ht,hl,hu,h⟩
  · exact h.trans (le_add_of_nonneg_right (sub_nonneg.mpr (hg.2.1 (hab.trans hb) hb hab)))
  have hi := hg.record hv hx hab hb hD hs hm he hp hy hae hef hfb hst ht hl hu
  have hh := le_abs_self (σ*(((f-e:ℕ):ℝ)-((t-s:ℕ):ℝ)))
  rw [abs_mul] at hh
  have hz := hh.trans ((mul_le_of_le_one_left (abs_nonneg _) hσ).trans hi)
  linarith only [h,hz]

end OracleCount.GridCone
