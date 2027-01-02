module
public import GridCounts.PriceBins
import Mathlib.Tactic

/-! # Exact expectation on a closed stationary window

For oracle/notes/ratio-one-general.md §3, (3.2).
Linearity of the integral suffices even for dependent knot decisions.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u : ℝ} {k : ℕ}

theorem lineTotal_eq (hu : 0 < u) (k : ℕ) (β : ℝ) :
    lineTotal k u β = fun p => ∑ i ∈ Finset.range (k+1),
      (priceKnot u β (u*i)).indicator (fun _ => (1:ℝ)) p := by
  funext p
  let s := (Finset.range (k+1)).filter fun i : ℕ => p ∈ priceKnot u β (u*i)
  have he : priceKnots 0 u β p ∩ Icc 0 (u*k) = (fun i : ℕ => u*i) '' (s : Set ℕ) := by
    ext z
    constructor
    · rintro ⟨⟨⟨j,rfl⟩,hj⟩,hl,hr⟩
      simp only [zero_add] at hj hl hr ⊢
      have hj₀ : 0 ≤ j := by exact_mod_cast nonneg_of_mul_nonneg_right hl hu
      have hjk : j ≤ k := by exact_mod_cast (mul_le_mul_iff_right₀ hu).mp hr
      lift j to ℕ using hj₀
      simp only [Int.cast_natCast] at hj ⊢
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hj⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
      have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact ⟨⟨⟨i,by simp⟩,hp⟩,by positivity,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hu.le⟩
  have hinj : Function.Injective (fun i : ℕ => u*i) :=
    fun _ _ h => Nat.cast_injective (mul_left_cancel₀ hu.ne' h)
  rw [lineTotal,he,hinj.injOn.ncard_image,ncard_coe_finset]
  simp only [Set.indicator,Finset.sum_boole,s]

theorem lineTotal_mean (hu : 0 < u) (k : ℕ) (β : ℝ) :
    Integrable (lineTotal k u β) lineLaw ∧
      (∫ p, lineTotal k u β p ∂lineLaw) = ((k:ℝ)+1) * latticePsi (u^3) β := by
  rw [lineTotal_eq hu]
  have hi (i : ℕ) (_ : i ∈ Finset.range (k+1)) :=
    (integrable_const (μ := lineLaw) (1:ℝ)).indicator (measurableSet_priceKnot hu β (u*i))
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  refine Eq.trans (b := ∑ _i ∈ Finset.range (k+1), latticePsi (u^3) β)
    (Finset.sum_congr rfl fun i _ => ?_) (by simp)
  exact (integral_indicator_one (measurableSet_priceKnot hu β (u*i))).trans
    (priceKnot_prob hu β (u*i))

end OracleCount.GridCone
