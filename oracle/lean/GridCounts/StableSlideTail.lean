module
public import GridCounts.StableSlideFlag
public import GridCounts.StableSlideHitSum
import Mathlib.Tactic

/-! # A tail bound for the number of flagged intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Sum the comparison with the forced visits before applying Markov's
inequality. The flags need not be independent.
-/

open Finset Real MeasureTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_slide_tail {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ {L γ : ℝ} {n : ℕ}, 0 < L → L ≤ 1 → 0 ≤ γ → 0 < n →
        ∀ (J : Finset ℕ) (E : ℕ → Set (Path × Path)),
          (∀ i ∈ J, MeasurableSet (E i)) →
          (∀ i ∈ J, n*lineLaw.real (E i) ≤ 2*exp 1*
            lineLaw.real {w | slideHit (latticeSites 0 u) (u*k) (i*L) (i*L+L) γ w}) →
          ∃ F : Set (Path × Path), lineLaw.real F ≤ q ∧ ∀ w ∉ F,
            ((J.filter fun i => w ∈ E i).card : ℝ) ≤ K/(n*√L) := by
  obtain ⟨C,hC,h⟩ := stable_slide_hit hR
  refine ⟨2*exp 1*C/q,by positivity,?_⟩
  filter_upwards [h] with u h k hk hl hr L γ n hL hL' hγ hn J E hE he
  let f (i : ℕ) := (E i).indicator fun _ => (1:ℝ)
  let N (w : Path × Path) := ∑ i ∈ J, f i w
  have hi (i : ℕ) (hi : i ∈ J) : Integrable (f i) lineLaw :=
    (integrable_const _).indicator (hE i hi)
  have hN (w) : N w = ((J.filter fun i => w ∈ E i).card : ℝ) := by
    simp only [N,f,Set.indicator,sum_boole]
  have hm : (n:ℝ)*(∫ w, N w ∂lineLaw) ≤ 2*exp 1*(C/√L) := by
    unfold N
    have heq : (∑ i ∈ J, ∫ w, f i w ∂lineLaw) = ∑ i ∈ J, lineLaw.real (E i) :=
      sum_congr rfl fun i hi => integral_indicator_one (μ := lineLaw) (hE i hi)
    rw [integral_finsetSum _ hi,heq]
    have hs := sum_le_sum he
    rw [← mul_sum,← mul_sum] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (h k hk hl hr L hL hL' γ hγ J) (by positivity))
  let B := (2*exp 1*C/q)/(n*√L)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨{w | B ≤ N w},?_,fun w hw => (hN w).symm.trans_le (not_le.mp hw).le⟩
  have hp : ∀ᵐ w ∂lineLaw, 0 ≤ N w :=
    ae_of_all _ fun w => (Nat.cast_nonneg _).trans_eq (hN w).symm
  apply le_of_mul_le_mul_left _ hB
  refine (mul_meas_ge_le_integral_of_nonneg hp (integrable_finsetSum _ hi) B).trans ?_
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
  refine hm.trans_eq ?_
  unfold B
  field_simp

end OracleCount.GridCone
