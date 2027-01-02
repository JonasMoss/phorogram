module
public import GridCounts.WindowMoment
import Mathlib.Tactic

/-! # Distances from the ends of a window

For oracle/notes/ratio-one-general.md, §3, Corollary 3. At most two
cells are at any given distance from the nearer end. Omitting k cells
of clearance on each side, for instance to leave a strict gap, raises
the maximum multiplicity to at most 2(k+1).
-/

open MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {n : ℕ}

def windowDepth (i : Fin n) := min i.val (n-1-i.val)

theorem windowDepth_sub_card (n k r : ℕ) :
    (Finset.univ.filter fun i : Fin n => windowDepth i - k = r).card ≤ 2*(k+1) := by
  let code (i : Fin n) : Bool × Fin (k+1) :=
    (decide (i.val ≤ n-1-i.val), ⟨min k (windowDepth i),by omega⟩)
  rw [show 2*(k+1) = (Finset.univ : Finset (Bool × Fin (k+1))).card by simp]
  apply Finset.card_le_card_of_injOn code (fun _ _ => Finset.mem_univ _)
  intro i hi j hj h
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have hside : (i.val ≤ n-1-i.val) ↔ (j.val ≤ n-1-j.val) := by
    simpa [code] using congrArg Prod.fst h
  have hsmall : min k (windowDepth i) = min k (windowDepth j) :=
    congrArg (fun x => x.2.val) h
  unfold windowDepth at hi' hj' hsmall
  exact Fin.ext (by omega)

theorem windowDepth_card (n r : ℕ) :
    (Finset.univ.filter fun i : Fin n => windowDepth i = r).card ≤ 2 := by
  simpa using windowDepth_sub_card n 0 r

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B C c : ℝ}

/-- The cells nearest to the ends may be charged unconditionally.
For the others, one of the two flanks must have failed. -/
theorem flanks_moment {L R : Fin n → Set Ω} {K : Fin n → Ω → ℝ} (k : ℕ)
    (hc : 0 < c) (hB : 0 ≤ B)
    (hL : ∀ i, MeasurableSet (L i)) (hR : ∀ i, MeasurableSet (R i))
    (hp : ∀ i, k < windowDepth i →
      μ.real (L i) ≤ C*exp (-c*√((windowDepth i - k:ℕ):ℝ)) ∧
      μ.real (R i) ≤ C*exp (-c*√((windowDepth i - k:ℕ):ℝ)))
    (hk : ∀ i, MemLp (K i) 2 μ) (h₂ : ∀ i, (∫ ω, (K i ω)^2 ∂μ) ≤ B^2) :
    Integrable (windowCharge (fun i => L i ∪ R i) K) μ ∧
      (∫ ω, windowCharge (fun i => L i ∪ R i) K ω ∂μ) ≤
        windowConstant (max 1 (2*C)) c (2*(k+1)) * B := by
  refine window_moment (d := fun i => windowDepth i - k) hc (by positivity) hB
    (windowDepth_sub_card n k) (fun i => (hL i).union (hR i)) ?_ hk h₂
  intro i
  rcases le_or_gt (windowDepth i) k with h|h
  · rw [Nat.sub_eq_zero_of_le h]
    simp only [Nat.cast_zero,sqrt_zero,mul_zero,exp_zero,mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans
      (probReal_univ.le.trans (le_max_left _ _))
  · obtain ⟨hl,hr⟩ := hp i h
    refine (measureReal_union_le _ _).trans ((add_le_add hl hr).trans ?_)
    rw [← add_mul,← two_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

end OracleCount.GridCone
