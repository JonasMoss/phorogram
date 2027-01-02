module
public import GridCounts.WindowChainPoisson
public import GridCounts.WindowChainLabels
public import GridCounts.WindowChainStart
public import GridCounts.WindowChainTransfer
import Mathlib.Tactic

/-! # Chains of bins in the fixed sample

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Test the first
count as well as every continuation. The prefactor pays for the
possible first intervals once, irrespective of the count range.
-/

open MeasureTheory ProbabilityTheory Real Filter Asymptotics Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.CLT

namespace ChainBins

variable {α : Type} {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {n : ℕ} {L T m S : ℝ} (g : ChainBins α μ n L T m S)

def realized (c M β : ℝ) (a : α) {s d : ℕ} (v : LevelChain α s d) :=
  g.hitEvent a ∩ chainEvent g.left g.right g.hits (g.allowed c M β) a v

omit [IsProbabilityMeasure μ] in
theorem realized_countField {I : Set ℝ} (hsub : ∀ a, g.region a ⊆ I)
    (c M β : ℝ) (a : α) {s d : ℕ} (v : LevelChain α s d) :
    MeasurableSet[countField I] (g.realized c M β a v) := by
  let _ : MeasurableSpace Batch := countField I
  exact ((countIn_field measurableSet_Ioc (hsub a)) (measurableSet_singleton _)).inter
    (chainEvent_countField hsub g.hits (g.allowed c M β) a v)

theorem realized_poisson (c M β : ℝ) (a : α) {s d : ℕ} (v : LevelChain α s d) :
    (poissonSample μ n).real (g.realized c M β a v) =
      (poissonSample μ n).real (g.hitEvent a) *
        (poissonSample μ n).real (chainEvent g.left g.right g.hits (g.allowed c M β) a v) :=
  poisson_chain_start μ n g.left g.right g.hits (g.allowed c M β) g.ordered
    (fun _ _ _ h => h.1) a v

/-- Expected number of realized labelled chains with d+1 bins and total
level at most s. All constants are independent of the finite state
space, interval, price, d and s. For Lemma 2(ii), the constants
are fixed before the choice of law and of length and height sequences. -/
theorem iid_chains_uniform
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (B : ℝ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ {L T : ℕ → ℝ}, Tendsto L atTop atTop →
      (∀ᶠ n in atTop, 0 < T n) →
      ((fun n => (L n)^((4:ℝ)/5)*log (L n)) =o[atTop] T) → ∀ᶠ n in atTop,
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : Type} [Fintype α] {S β : ℝ} {I : Set ℝ} (g : ChainBins α μ n (L n) (T n) m S),
        |β| ≤ B → MeasurableSet I → μ.real I ≤ 1/2 → (∀ a, g.region a ⊆ I) →
        ∀ (s d : ℕ),
          (∑ a, ∑ v : LevelChain α s d with chainLevel v ≤ s,
            (iidLaw μ n).real (draw n ⁻¹' g.realized c M β a v)) ≤
              C * (g.starts * ⌊L n*S⌋₊ : ℝ) * (√(L n*S) * exp (log 16 * s - 2*d)) := by
  obtain ⟨C,hC,htr⟩ := countField_iid_uniform
  obtain ⟨c,hc,hc1,hp⟩ := poisson_chains_uniform hm hM B
  refine ⟨C,c,hC,hc,hc1,?_⟩
  intro L T hL hT hsmall
  filter_upwards [hp hL hT hsmall,hL.eventually_gt_atTop 0,eventually_gt_atTop 0] with n h hl hn
  intro μ _ α _ S β I g hβ hI hmass hsub s d
  let R := √(L n*S) * exp (log 16 * s - 2*d)
  let P := poissonSample μ n
  have hC' : 0 ≤ C := zero_le_one.trans hC
  calc
    _ ≤ ∑ a, C * P.real (g.hitEvent a) * R := by
      refine Finset.sum_le_sum fun a _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h g hβ a s d)
        (mul_nonneg hC' (measureReal_nonneg (μ := P) (s := g.hitEvent a))))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ =>
        (htr μ n hn hI hmass _ (g.realized_countField hsub c M β a v)).trans ?_
      rw [g.realized_poisson,← mul_assoc]
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g.first_labels hl P) hC')
        (by unfold R; positivity)

/-- Specialization to a given pair of grid sequences. -/
theorem iid_chains {L T : ℕ → ℝ}
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hL : Tendsto L atTop atTop) (hT : ∀ᶠ n in atTop, 0 < T n)
    (hsmall : (fun n => (L n)^((4:ℝ)/5)*log (L n)) =o[atTop] T)
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (B : ℝ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n in atTop,
      ∀ {α : Type} [Fintype α] {S β : ℝ} {I : Set ℝ} (g : ChainBins α μ n (L n) (T n) m S),
        |β| ≤ B → MeasurableSet I → μ.real I ≤ 1/2 → (∀ a, g.region a ⊆ I) →
        ∀ (s d : ℕ),
          (∑ a, ∑ v : LevelChain α s d with chainLevel v ≤ s,
            (iidLaw μ n).real (draw n ⁻¹' g.realized c M β a v)) ≤
              C * (g.starts * ⌊L n*S⌋₊ : ℝ) * (√(L n*S) * exp (log 16 * s - 2*d)) := by
  obtain ⟨C,c,hC,hc,hc1,h⟩ := iid_chains_uniform hm hM B
  refine ⟨C,c,hC,hc,hc1,?_⟩
  filter_upwards [h hL hT hsmall] with n hn
  exact hn μ

end ChainBins
end OracleCount.GridCone
