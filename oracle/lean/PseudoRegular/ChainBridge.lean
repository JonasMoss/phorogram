module

public import PseudoRegular.ChainChildren
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "Path" => C(unitInterval, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {k M : ℕ}

def tupleHit (M : ℕ) (a b : ChainRow k → ℝ) (y : ChainRow k → ℤ) :
    Set (ChainRow k → Path) :=
  Set.univ.pi fun i => childHit M (y i) (a i) (b i)

theorem tupleHit_meas (M : ℕ) (a b : ChainRow k → ℝ) (y : ChainRow k → ℤ) :
    MeasurableSet (tupleHit M a b y) :=
  MeasurableSet.univ_pi fun _ => childHit_meas _ _ _ _

theorem tupleHit_lower (h : IsBrownianReal W P) (hm : 1 ≤ M)
    {a b : ChainRow k → ℝ} (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    {x : Fin (k+1) → ℤ} (hx : x ∈ chainLattice k M) :
    ((bridgeFloor^2/4/√128)/√M)^(2*k+1) ≤
    (Measure.pi fun _ : ChainRow k => P.map (windowMk h 0 1)).real
      (tupleHit M a b (doubledRow x)) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  rw [Measure.real,tupleHit,Measure.pi_pi,ENNReal.toReal_prod, ← chainRow_card k,
    ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
    childHit_lower h hm (doubledRow_mem hx i) (ha i) (hb i)

theorem tupleHit_joint (h : IsBrownianReal W P) (hm : 1 ≤ M)
    (a b : ChainRow k → ℝ) {x y : Fin (k+1) → ℤ}
    (hx : x ∈ chainLattice k M) (hy : y ∈ chainLattice k M) :
    (Measure.pi fun _ : ChainRow k => P.map (windowMk h 0 1)).real
      (tupleHit M a b (doubledRow x) ∩ tupleHit M a b (doubledRow y)) ≤
      (32/√M)^(2*k+1)*chainWeight (x-y) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  rw [Measure.real,tupleHit,tupleHit, ← Set.pi_inter_distrib,Measure.pi_pi,
    ENNReal.toReal_prod, ← chainRow_card k, ← Finset.card_univ, ← Finset.prod_const,
    chainWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) ?_
  intro i _
  refine (childHit_joint h hm (doubledRow_mem hx i) (doubledRow_mem hy i) (a i) (b i)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by positivity) ?_ (by norm_num)) (by positivity)
  rw [← doubledRow_sub]
  gcongr
  exact chainRow_le_doubled _ _

/-- Uniform positive probability of many disjoint trials for the product
of independent Brownian bridges with arbitrary endpoints in [-1,1]. Each
chosen trial has both child endpoints within half the child standard
deviation of zero, simultaneously across all rows. -/
theorem bridge_disjoint (h : IsBrownianReal W P) (k : ℕ) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ M : ℕ in atTop, ∀ a b : ChainRow k → ℝ,
      (∀ i, |a i| ≤ 1) → (∀ i, |b i| ≤ 1) →
      ∃ E, MeasurableSet E ∧
        p ≤ (Measure.pi fun _ : ChainRow k => P.map (windowMk h 0 1)).real E ∧
        ∀ ω ∈ E, ∃ S ⊆ chainTrials k M, (∀ y ∈ S, ω ∈ tupleHit M a b y) ∧
          (∀ i, Set.InjOn (fun x : ChainRow k → ℤ => x i) S) ∧ (M:ℝ)^(1/3:ℝ) ≤ S.card := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hc := bridgeFloor_pos
  obtain ⟨p,hp,he⟩ := chain_disjoint
    (P := Measure.pi fun _ : ChainRow k => P.map (windowMk h 0 1))
    (show 0 < bridgeFloor^2/4/√128 by positivity) (show (0:ℝ) < 32 by norm_num) k
  refine ⟨p,hp,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with M H hm a b ha hb
  exact H (tupleHit M a b) (fun y _ => tupleHit_meas M a b y)
    (fun _ hx => tupleHit_lower h hm ha hb hx)
    (fun _ hx _ hy => tupleHit_joint h hm a b hx hy)

end OracleCount.PseudoRegular
