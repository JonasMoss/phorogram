module

public import PseudoRegular.ChainTuples
public import PseudoRegular.TrialEvents
import Mathlib.Tactic

open Finset Real Filter MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {k M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def chainTrials (k M : ℕ) : Finset (ChainRow k → ℤ) :=
  (chainLattice k M).image doubledRow

theorem chainTrials_card (k M : ℕ) : (chainTrials k M).card = (M+1)^(k+1) := by
  rw [chainTrials,card_image_of_injective _ doubledRow_injective,chainLattice_card]

def chainTrialFactor (k : ℕ) : ℝ := ((2*k+1:ℕ):ℝ) *
  (2 * (2 * (2*k+2:ℝ))^(k+1)) * 2 + ((2*k+1:ℕ):ℝ) * (2 * (8:ℝ)^(k+1))

private theorem chainTrialFactor_pos (k : ℕ) : 0 < chainTrialFactor k := by
  unfold chainTrialFactor
  positivity

private theorem weighted_diff {x : Fin (k+1) → ℤ} (hx : x ∈ chainLattice k M) (hM : 1 ≤ M) :
    (∑ y ∈ chainLattice k M, chainWeight (x-y)) ≤ chainTrialFactor k * √M := by
  let D := (chainLattice k M).image (fun y => x-y)
  have hb : ∀ d ∈ D, ∀ r, (chainRow d r).natAbs ≤ 2*M := by
    intro d hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    exact chainLattice_diff hx hy
  have he := chain_weight_bound D (2*M) hb
  unfold D at he
  rw [sum_image (show Function.Injective (fun y => x-y) from sub_right_injective).injOn] at he
  apply he.trans
  have hs : √((↑(2*M:ℕ):ℝ)+1) ≤ 2 * √M := by
    rw [sqrt_le_iff]
    have hh : (1:ℝ) ≤ M := by exact_mod_cast hM
    rw [mul_pow,sq_sqrt (by positivity)]
    push_cast
    constructor <;> first | positivity | linarith
  unfold chainTrialFactor
  rw [add_mul,mul_assoc _ 2]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  gcongr

private theorem weighted_collision {x : Fin (k+1) → ℤ}
    (hx : x ∈ chainLattice k M) (hM : 1 ≤ M) :
    (∑ y ∈ chainLattice k M with ∃ i, doubledRow x i = doubledRow y i, chainWeight (x-y))
      ≤ chainTrialFactor k * (1+log M)^(k+1) := by
  let C := (chainLattice k M).filter (fun y => ∃ i, doubledRow x i = doubledRow y i)
  let D := C.image (fun y => x-y)
  have hb : ∀ d ∈ D, ∀ r, (chainRow d r).natAbs ≤ 2*M := by
    intro d hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    exact chainLattice_diff hx (mem_filter.mp hy).1
  have hz : ∀ d ∈ D, ∃ r, chainRow d r = 0 := by
    intro d hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    obtain ⟨i,he⟩ := (mem_filter.mp hy).2
    exact ⟨i, (doubledRow_zero _ _).mp (by rw [doubledRow_sub,he,sub_self])⟩
  have he := chain_conflict_bound D (2*M) hb hz
  unfold D at he
  rw [sum_image (show Function.Injective (fun y => x-y) from sub_right_injective).injOn] at he
  apply he.trans
  have hh : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hl := Real.log_nonneg hh
  have hs : 2 * (1+log ((↑(2*M:ℕ):ℝ)+1)) ≤ 8 * (1+log M) := by
    have h' : log ((↑(2*M:ℕ):ℝ)+1) ≤ log (3*M) := by
      apply Real.log_le_log (by positivity)
      push_cast
      linarith
    rw [Real.log_mul (by norm_num) (by positivity)] at h'
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
  have hl' := Real.log_nonneg (show 1 ≤ (↑(2*M:ℕ):ℝ)+1 by simp)
  unfold chainTrialFactor
  rw [add_mul]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [mul_assoc,mul_assoc, ← mul_pow]
  gcongr

private theorem scale_mass (k : ℕ) {c : ℝ} (hc : 0 < c) (hM : 1 ≤ M) :
    c^(2*k+1)*√M ≤ ((chainTrials k M).card:ℝ) * (c/√M)^(2*k+1) ∧
    ((chainTrials k M).card:ℝ) * (c/√M)^(2*k+1) ≤
      (2:ℝ)^(k+1) * c^(2*k+1)*√M := by
  have hh : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 < (M:ℝ) := by linarith
  have he : (M:ℝ)^(k+1) * (c/√M)^(2*k+1) = c^(2*k+1)*√M := by
    rw [div_pow, pow_succ (√M), pow_mul, sq_sqrt hp.le, pow_succ (M:ℝ)]
    field_simp
    rw [sq_sqrt hp.le]
  rw [chainTrials_card]
  push_cast
  constructor
  · rw [← he]
    gcongr
    linarith
  · rw [mul_assoc,← he,← mul_assoc,← mul_pow]
    gcongr
    linarith

def chainMomentConstant (k : ℕ) (c : ℝ) := 2^(k+1) * c^(2*k+1) * chainTrialFactor k

theorem chainMomentConstant_pos {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 < chainMomentConstant k c := mul_pos (by positivity) (chainTrialFactor_pos k)

omit [IsProbabilityMeasure P] in
theorem chain_first_moment (A : (ChainRow k → ℤ) → Set Ω)
    {c : ℝ} (hc : 0 < c) (hM : 1 ≤ M)
    (hl : ∀ x ∈ chainLattice k M, (c/√M)^(2*k+1) ≤ P.real (A (doubledRow x))) :
    c^(2*k+1)*√M ≤ ∑ x ∈ chainTrials k M, P.real (A x) := by
  apply (scale_mass k hc hM).1.trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hl x hx

omit [IsProbabilityMeasure P] in
theorem chain_second_moment (A : (ChainRow k → ℤ) → Set Ω)
    {c : ℝ} (hc : 0 < c) (hM : 1 ≤ M)
    (hu : ∀ x ∈ chainLattice k M, ∀ y ∈ chainLattice k M,
      P.real (A (doubledRow x) ∩ A (doubledRow y)) ≤ (c/√M)^(2*k+1)*chainWeight (x-y)) :
    (∑ x ∈ chainTrials k M, ∑ y ∈ chainTrials k M, P.real (A x ∩ A y)) ≤
      chainMomentConstant k c * M := by
  let B := (c/√M)^(2*k+1)
  have hb : 0 ≤ B := by unfold B; positivity
  have hs (x) (hx : x ∈ chainTrials k M) :
      (∑ y ∈ chainTrials k M, P.real (A x ∩ A y)) ≤ B * (chainTrialFactor k * √M) := by
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    rw [chainTrials,sum_image doubledRow_injective.injOn]
    refine (sum_le_sum (hu u hu')).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (weighted_diff hu' hM) hb
  refine (sum_le_sum hs).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (scale_mass k hc hM).2
    (mul_nonneg (chainTrialFactor_pos k).le (sqrt_nonneg _))).trans ?_
  unfold chainMomentConstant
  rw [mul_mul_mul_comm,← sq, sq_sqrt (by positivity)]

omit [IsProbabilityMeasure P] in
theorem chain_conflict_moment (A : (ChainRow k → ℤ) → Set Ω)
    {c : ℝ} (hc : 0 < c) (hM : 1 ≤ M)
    (hu : ∀ x ∈ chainLattice k M, ∀ y ∈ chainLattice k M,
      P.real (A (doubledRow x) ∩ A (doubledRow y)) ≤ (c/√M)^(2*k+1)*chainWeight (x-y)) :
    (∑ x ∈ chainTrials k M, ∑ y ∈ chainTrials k M with ∃ i, x i = y i, P.real (A x ∩ A y))
      ≤ chainMomentConstant k c * √M * (1 + log M)^(k+1) := by
  let B := (c/√M)^(2*k+1)
  have hl := Real.log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast hM)
  have hb : 0 ≤ B := by unfold B; positivity
  have hs (x) (hx : x ∈ chainTrials k M) :
      (∑ y ∈ chainTrials k M with ∃ i, x i = y i, P.real (A x ∩ A y)) ≤
        B * (chainTrialFactor k * (1 + log M)^(k+1)) := by
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    rw [chainTrials,filter_image,sum_image doubledRow_injective.injOn]
    refine (sum_le_sum (fun y hy => hu u hu' y (mem_filter.mp hy).1)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (weighted_collision hu' hM) hb
  refine (sum_le_sum hs).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (scale_mass k hc hM).2
    (mul_nonneg (chainTrialFactor_pos k).le (by positivity))).trans ?_
  unfold chainMomentConstant
  exact le_of_eq (by ring)

/-- A uniform positive probability of many disjoint child configurations
from lower and joint upper bounds on single trial events. -/
theorem chain_disjoint {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (k : ℕ) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ M : ℕ in atTop, ∀ A : (ChainRow k → ℤ) → Set Ω,
      (∀ x ∈ chainTrials k M, MeasurableSet (A x)) →
      (∀ x ∈ chainLattice k M, (c/√M)^(2*k+1) ≤ P.real (A (doubledRow x))) →
      (∀ x ∈ chainLattice k M, ∀ y ∈ chainLattice k M,
        P.real (A (doubledRow x) ∩ A (doubledRow y)) ≤ (C/√M)^(2*k+1)*chainWeight (x-y)) →
      ∃ E, MeasurableSet E ∧ p ≤ P.real E ∧ ∀ ω ∈ E,
        ∃ S ⊆ chainTrials k M, (∀ x ∈ S, ω ∈ A x) ∧
          (∀ i, Set.InjOn (fun x : ChainRow k → ℤ => x i) S) ∧ (M:ℝ)^(1/3:ℝ) ≤ S.card := by
  have ht := chainMomentConstant_pos hC k
  have hs := trial_events (P := P) (ι := ChainRow k) (β := ℤ)
    (show 0 < c^(2*k+1) by positivity) ht (k+1)
  refine ⟨1/(4*(chainMomentConstant k C+chainMomentConstant k C/(c^(2*k+1))^2)),
    by positivity,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hs,
    eventually_ge_atTop 1] with M hm hM
  exact fun A hA h1 h2 => hm _ A hA (chain_first_moment A hc hM h1)
    (chain_second_moment A hC hM h2) (chain_conflict_moment A hC hM h2)

end OracleCount.PseudoRegular
