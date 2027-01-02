module
public import GridCounts.StableSignedContact
public import GridCounts.StableSignedHitBudget
import Mathlib.Tactic

/-! # Predicted contacts missed by signed optima

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At each fixed reference price sum the relative probabilities before
using Markov's inequality. The constants work for every such price.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_signed_visit_budget {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ C > (0:ℝ), ∀ η > (0:ℝ), η ≤ 1/2 →
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ β : ℝ, |β| ≤ 1 → ∀ {D : ℝ} {N : ℕ}, 0 < D → 2*D ≤ 1 → 0 < N →
        √(2*π*u) ≤ 2*η*(D^2/4)*√N → ∀ J : Finset ℕ,
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ((J.filter fun i : ℕ => p ∈ signedCell (latticeSites 0 u) (u*k)
            (i*D) (i*D+2*D) u (D^2/4) η (linePrice u β) N).card:ℝ) ≤ C*η/√D := by
  obtain ⟨K,hK,ht⟩ := stable_signed_hit_budget hR
  refine ⟨8*K/q,by positivity,?_⟩
  intro η hη hη'
  filter_upwards [ht,self_mem_nhdsWithin] with u ht hu k hk hl hr β hβ D N hD hd hn hc J
  change 0 < u at hu
  let U (i : ℕ) := signedCell (latticeSites 0 u) (u*k) (i*D) (i*D+2*D) u (D^2/4) η (linePrice u β) N
  have h (i : ℕ) := signed_cell_bound (v:=linePrice u β) (sampleSites_finite 0 0 (u*k) hu)
    (show 0 ≤ (i:ℝ)*D by positivity) (c:=i*D+2*D) hu (by positivity : 0 ≤ D^2/4) hη hη' hn hc
  let A := 8*K/q*η/√D
  have ha : 0 < A := by unfold A; positivity
  let f (i : ℕ) := (U i).indicator fun _ => (1:ℝ)
  let count (p : Path × Path) := ∑ i ∈ J, f i p
  have hi (i : ℕ) (_ : i ∈ J) : Integrable (f i) lineLaw :=
    (integrable_const _).indicator (h i).1
  have he (p) : count p = ((J.filter fun i => p ∈ U i).card:ℝ) := by
    simp only [count,f,Set.indicator,sum_boole]
  refine ⟨{p | A ≤ count p},?_,fun p hp => (he p).symm.trans_le (not_le.mp hp).le⟩
  have hp : ∀ᵐ p ∂lineLaw, 0 ≤ count p :=
    ae_of_all _ fun p => (Nat.cast_nonneg _).trans_eq (he p).symm
  apply le_of_mul_le_mul_left _ ha
  refine (mul_meas_ge_le_integral_of_nonneg hp (integrable_finsetSum _ hi) A).trans ?_
  have hsum : (∑ i ∈ J, ∫ p, f i p ∂lineLaw) = ∑ i ∈ J, lineLaw.real (U i) :=
    sum_congr rfl fun i _ => integral_indicator_one (μ := lineLaw) (h i).1
  rw [integral_finsetSum _ hi,hsum]
  refine (sum_le_sum (fun i (_ : i ∈ J) => (h i).2)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (ht k hk hl hr β hβ D hD hd J) (by positivity)).trans_eq ?_
  unfold A
  field_simp

end OracleCount.GridCone
