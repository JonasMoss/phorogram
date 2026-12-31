module
public import GridCounts.StableRegionalLeaves
import Mathlib.Tactic

/-! # Uniform control of exceptional visit factors on occupied blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Pay for a block only when it contains a contact with the curve.
The curve and every tested set of blocks can depend on the sample.
-/

open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Dyadic
open scoped NNReal ENNReal Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset

def regionalTail (w : Batch) (h m k : ℕ) (D T η : ℝ) :=
  ∃ U : ℕ → ℝ, (∀ l < 2^(1+h), BlockVisits w (1+h) l m (U l)) ∧
    ∀ A : Finset ℕ, (∀ l ∈ A, l/2^h = k) → (∀ l ∈ A, T ≤ U l) →
      ∀ (v : ℝ → ℝ) (E : ℝ), HasEnergyOn v 0 1 E → 1+E ≤ D →
      (∀ l ∈ A, ∃ y > (0:ℝ), cellOf (1+h) y = l ∧ VisitContact w v y) →
      ∑ l ∈ A, U l ≤ η*√((2:ℝ)^h)

theorem regional_tail {D η q : ℝ} (hD : 0 < D) (hη : 0 < η) (hq : 0 < q) :
    ∃ T > (0:ℝ), ∀ {n h m k : ℕ}, 1 ≤ n → k < 2 → 1 ≤ (n:ℝ)*width (1+h+m) →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {Z : Ω → Fin n → ℝ}, MeasurePreserving Z μ (iidLaw linearLaw n) →
        ∃ G : Set Ω, μ.real G ≤ q ∧
          ∀ᵐ ω ∂μ, ω ∉ G → regionalTail (sampleTimes n (Z ω)) h m k D T η := by
  obtain ⟨T,hT,hf⟩ := regional_leaves (half_pos hq)
  let C := T*regionalRatio*(log 3/regionalLoss)
  have hr := regionalRatio_pos
  have hl := regionalLoss_pos
  have hC : 0 < C := by unfold C; have := log_pos (by norm_num : (1:ℝ) < 3); positivity
  obtain ⟨L,hL,hg⟩ := regional_bills hD (div_pos hη hC) (half_pos hq)
  refine ⟨T*regionalRatio^L,by positivity,?_⟩
  intro n h m k hn hk hm Ω _ μ _ Z hZ
  have hm' : 1 ≤ (n:ℝ)*width (1+h) :=
    hm.trans (mul_le_mul_of_nonneg_left (width_anti.antitone (by omega)) (Nat.cast_nonneg n))
  obtain ⟨F,hF,ha⟩ := hf hn hk hm hZ
  obtain ⟨G,hG,hb⟩ := hg hn hk hm' hZ
  refine ⟨F ∪ G,(measureReal_union_le _ _).trans
    ((add_le_add hF hG).trans_eq (add_halves q)),?_⟩
  filter_upwards [ha,hb] with ω hω hω' hp
  obtain ⟨U,hu,ht⟩ := hω (fun hf => hp (Or.inl hf))
  obtain ⟨V,hv,hc⟩ := hω' (fun hg => hp (Or.inr hg))
  refine ⟨U,hu,?_⟩
  intro A hA hhigh v E he hd hy
  refine (regional_sum (V:=V) hL hT ?_
    (fun p S hs => ht p S (fun l hl => hA l (hs hl))) hhigh).trans
    ((mul_le_mul_of_nonneg_left hv hC.le).trans_eq ?_)
  · choose! y hy' using hy
    have h₁ (l) (hl : l ∈ A) : y l ∈ Ioc (left 1 k) (right 1 k) := by
      have hs : cellOf (1+h) (y l) ∈ descendants k h :=
        mem_descendants.mpr (by rw [(hy' l hl).2.1,hA l hl])
      exact ancestor_mem (cellOf_mem (hy' l hl).1) hs
    intro j hj
    refine le_trans ?_ (hc j hj (A.image y) v E he hd ?_ ?_)
    · rw [Finset.image_image]
      refine Nat.cast_le.mpr (Finset.card_le_card ?_)
      intro a ha
      obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
      refine mem_image.mpr ⟨l,hl,?_⟩
      rw [Function.comp_apply,← (hy' l hl).2.1,cellOf_div (by omega) (hy' l hl).1,
        show 1+h-(h-j) = 1+j by omega,(hy' l hl).2.1]
    · intro z hz
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
      exact h₁ _ hl
    · intro z hz
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
      exact (hy' _ hl).2.2
  · rw [← mul_assoc,mul_div_cancel₀ _ hC.ne']

end OracleCount.GridCone
