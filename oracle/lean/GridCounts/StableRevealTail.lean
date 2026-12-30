module
public import GridCounts.StableRevealBudget
import Mathlib.Tactic

/-! # Tail bound on adaptive missed visits

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Markov's inequality after summing the cell costs.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {L a b c s g v r η u A B e : ℝ} {N i j m : ℕ}
    {x y : ℕ → ℝ} {W V : ℝ → ℝ} {rule : ℝ → Finset ℝ → ℝ} {p : Path × Path}

theorem stable_reveal_tail {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ D : ℝ, 0 < D → 2*D ≤ 1 → ∀ J : Finset ℕ, (∀ i ∈ J, 0 < (i:ℝ)*D ∧ i*D+2*D ≤ u*k) →
      ∀ s g r η v : ℝ, 0 < s → 0 < g → 0 ≤ r → 0 < η → η ≤ 1/2 →
      ∀ N : ℕ, 0 < N → √(2*π*u) ≤ 2*η*r*√N →
      ∀ rule : ℝ → Finset ℝ → ℝ,
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ((J.filter fun i : ℕ => p ∈ revealCell (latticeSites 0 u) (u*k)
            (i*D) (i*D+2*D) s g u r η v N rule).card:ℝ) ≤ C*η*(s^3/2/g)/√D := by
  obtain ⟨K,hK,ht⟩ := stable_reveal_budget hR
  refine ⟨8*K/q,by positivity,?_⟩
  filter_upwards [ht,self_mem_nhdsWithin] with u ht hu k hk hl hr D hD hd J hJ s g r η v
    hs hg hr' hη hη' N hn hc rule
  change 0 < u at hu
  let U (i : ℕ) := revealCell (latticeSites 0 u) (u*k) (i*D) (i*D+2*D) s g u r η v N rule
  have h (i : ℕ) (hi : i ∈ J) := reveal_cell_bound (sampleSites_finite 0 0 (u*k) hu)
    ⟨0,by simp⟩ ⟨k,by simp⟩ (hJ i hi).1 (hJ i hi).2 hs.le hg hu hr' hη hη' hn hc v rule
  let A := 8*K/q*η*(s^3/2/g)/√D
  have ha : 0 < A := by unfold A; positivity
  let f (i : ℕ) := (U i).indicator fun _ => (1:ℝ)
  let count (p : Path × Path) := ∑ i ∈ J, f i p
  have hi (i : ℕ) (hi : i ∈ J) : Integrable (f i) lineLaw :=
    (integrable_const _).indicator (h i hi).1
  have he (p) : count p = ((J.filter fun i => p ∈ U i).card:ℝ) := by
    simp only [count,f,Set.indicator,sum_boole]
  refine ⟨{p | A ≤ count p},?_,fun p hp => (he p).symm.trans_le (not_le.mp hp).le⟩
  have hp : ∀ᵐ p ∂lineLaw, 0 ≤ count p :=
    ae_of_all _ fun p => (Nat.cast_nonneg _).trans_eq (he p).symm
  apply le_of_mul_le_mul_left _ ha
  refine (mul_meas_ge_le_integral_of_nonneg hp (integrable_finsetSum _ hi) A).trans ?_
  have hsum : (∑ i ∈ J, ∫ p, f i p ∂lineLaw) = ∑ i ∈ J, lineLaw.real (U i) :=
    sum_congr rfl fun i h₀ => integral_indicator_one (μ := lineLaw) (h i h₀).1
  rw [integral_finsetSum _ hi,hsum]
  refine (ht k hk hl hr D hD hd J hJ s g r η v hs.le hg hr' hη hη' N hn hc (fun _ => rule)).trans_eq ?_
  unfold A
  field_simp

end OracleCount.GridCone
