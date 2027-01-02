module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.Real.Sqrt
public import GridCounts.CellAtom
public import GridCounts.StepSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Poisson overshoots for oracle/notes/ratio-one-general.md, §3, Lemma 1.
For a signed increment c(N-r), |c| ≤ 1, the mean overshoot conditional on
crossing from a ≥ 0 is at most 1+r c². This gives K = 2 in units of the
standard deviation if r ≥ 1. We use the Poisson shift identity with a clipped
linear test. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem poisson_weight_succ (r : ℝ≥0) (n : ℕ) :
    exp (-(r:ℝ)) * (r:ℝ) ^ (n+1) / (n+1).factorial * (↑(n+1 : ℕ) : ℝ) =
      r * (exp (-(r:ℝ)) * (r:ℝ) ^ n / n.factorial) := by
  have hn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- Poisson summation by parts. -/
theorem poisson_shift (r : ℝ≥0) (F : ℕ → ℝ)
    (hi : Integrable (fun n => F (n+1)) (poissonMeasure r)) :
    Integrable (fun n : ℕ => (n:ℝ) * F n) (poissonMeasure r) ∧
    (∫ n, (n:ℝ) * F n ∂poissonMeasure r) = r * ∫ n, F (n+1) ∂poissonMeasure r := by
  have hmul : Integrable (fun n : ℕ => (n:ℝ) * F n) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff, ← summable_nat_add_iff 1]
    refine ((integrable_poissonMeasure_iff.mp hi).mul_left (r : ℝ)).congr fun n => ?_
    rw [norm_mul, Real.norm_natCast, ← mul_assoc, ← mul_assoc, poisson_weight_succ]
  refine ⟨hmul, (hasSum_integral_poissonMeasure hmul).unique ?_⟩
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, smul_zero, sub_zero]
  refine ((hasSum_integral_poissonMeasure hi).mul_left (r:ℝ)).congr_fun fun n => ?_
  simp only [smul_eq_mul]
  rw [← mul_assoc, poisson_weight_succ, mul_assoc]

private def cut (x : ℝ) : ℝ := min (max (-x-1) 0) 1

private theorem cut_norm (x : ℝ) : ‖cut x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ cut x from le_min (le_max_right _ _) zero_le_one)]
  exact min_le_right _ _

private theorem cut_diff (x c : ℝ) : |cut (x+c) - cut x| ≤ |c| := by
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  refine max_le ((abs_max_sub_max_le_abs _ _ _).trans ?_) ?_
  · rw [show -(x+c)-1-(-x-1) = -c by ring, abs_neg]
  · simp

private theorem cut_le (x a : ℝ) (ha : 0 ≤ a) :
    (x-a) * cut x ≤ x+1 := by
  have hc : 0 ≤ cut x := le_min (le_max_right _ _) zero_le_one
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_self x ha) hc) ?_
  unfold cut
  rcases le_total (-x-1) 0 with h | h
  · rw [max_eq_right h, min_eq_left zero_le_one]
    linarith
  rw [max_eq_left h]
  rcases le_total (-x-1) 1 with h' | h'
  · rw [min_eq_left h']
    nlinarith [mul_nonneg h h]
  · rw [min_eq_right h']
    linarith


private theorem cut_step (r a c K z : ℝ) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hc : |c| ≤ 1) (hK : 1 + r*c^2 ≤ K) :
    c * (z * cut (a+c*(z-r)) - r * cut (a+c*(z+1-r))) ≤
      if a+c*(z-r) < 0 then a+c*(z-r) + K else 0 := by
  let x := a + c*(z-r)
  rw [show a+c*(z+1-r) = x+c by unfold x; ring]
  change c * (z * cut x - r * cut (x+c)) ≤ if x < 0 then x + K else 0
  by_cases hx : x < 0
  · rw [ite_eq_left hx]
    have hdiff : -(c^2) ≤ c * (cut (x+c) - cut x) := by
      apply (abs_le.mp _).1
      rw [abs_mul, sq, ← abs_mul_abs_self c]
      exact mul_le_mul_of_nonneg_left (cut_diff x c) (abs_nonneg c)
    calc
      _ = (x-a) * cut x - r * (c * (cut (x+c) - cut x)) := by unfold x; ring
      _ ≤ (x+1) - r * (-(c^2)) := sub_le_sub (cut_le x a ha)
        (mul_le_mul_of_nonneg_left hdiff hr)
      _ ≤ _ := by linarith
  · have h1 : -x-1 ≤ 0 := by linarith
    have h2 : -(x+c)-1 ≤ 0 := by linarith [(abs_le.mp hc).1]
    unfold cut
    rw [max_eq_right h1, max_eq_right h2]
    simp [hx]

/-- The one-step overshoot hypothesis of SurvivalInputs for a centered
Poisson count multiplied by c, allowing both signs. -/
theorem poisson_overshoot (r : ℝ≥0) (a c K : ℝ) (ha : 0 ≤ a) (hc : |c| ≤ 1)
    (hK : 1 + (r:ℝ)*c^2 ≤ K) :
    0 ≤ ∫ n in {n : ℕ | a+c*((n:ℝ)-r) < 0}, a+c*((n:ℝ)-r) + K ∂poissonMeasure r := by
  let F := fun n : ℕ => cut (a+c*((n:ℝ)-r))
  have hi : Integrable (fun n : ℕ => F (n+1)) (poissonMeasure r) :=
    (integrable_const (1:ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => cut_norm _)
  obtain ⟨hm, he⟩ := poisson_shift r F hi
  have hn : Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r) := by
    simpa using (poisson_shift r (fun _ => 1) (integrable_const 1)).1
  have hb := hi.const_mul (r:ℝ)
  let E := {n : ℕ | a+c*((n:ℝ)-r) < 0}
  let G := fun n : ℕ => a+c*((n:ℝ)-r) + K
  have hg : Integrable G (poissonMeasure r) :=
    ((integrable_const a).add ((hn.sub (integrable_const (r:ℝ))).const_mul c)).add
      (integrable_const K)
  have hle : (fun n : ℕ => c * ((n:ℝ) * F n - (r:ℝ) * F (n+1))) ≤ E.indicator G := by
    intro n
    simp only [indicator, E, mem_ofPred_eq, G, F, Nat.cast_add, Nat.cast_one]
    exact cut_step r a c K n r.coe_nonneg ha hc hK
  rw [← integral_indicator (MeasurableSet.of_discrete (s := E))]
  refine le_trans ?_ (integral_mono ((hm.sub hb).const_mul c)
    (hg.indicator MeasurableSet.of_discrete) hle)
  change 0 ≤ ∫ n : ℕ, c * ((n:ℝ) * F n - (r:ℝ) * F (n+1)) ∂poissonMeasure r
  rw [integral_const_mul, integral_sub hm hb, he, integral_const_mul]
  simp


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℕ} {r : ℝ≥0}

/-- On an arbitrary sample space, in the form required by
`SurvivalInputs.overshoot`. -/
theorem poisson_overshoot_of_law (hM : HasLaw M (poissonMeasure r) P) (a c K : ℝ)
    (ha : 0 ≤ a) (hc : |c| ≤ 1) (hK : 1 + (r:ℝ)*c^2 ≤ K) :
    0 ≤ ∫ ω in {ω | a+c*((M ω:ℝ)-r) < 0}, a+c*((M ω:ℝ)-r) + K ∂P := by
  have h := poisson_overshoot r a c K ha hc hK
  rw [← hM.map_eq, setIntegral_map MeasurableSet.of_discrete
    Measurable.of_discrete.aestronglyMeasurable hM.aemeasurable] at h
  exact h

theorem poisson_centered (hM : HasLaw M (poissonMeasure r) P) (c : ℝ) :
    Integrable (fun ω => c*((M ω:ℝ)-r)) P ∧ (∫ ω, c*((M ω:ℝ)-r) ∂P) = 0 := by
  let D := fun n : ℕ => c*((n:ℝ)-r)
  have hn : Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r) ∧
      (∫ n, (n:ℝ) ∂poissonMeasure r) = r := by
    simpa using poisson_shift r (fun _ => 1) (integrable_const 1)
  have hD : Integrable D (poissonMeasure r) :=
    (hn.1.sub (integrable_const (r:ℝ))).const_mul c
  constructor
  · rw [← hM.map_eq, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      hM.aemeasurable] at hD
    exact hD
  · change (∫ ω, (D ∘ M) ω ∂P) = 0
    rw [hM.integral_comp Measurable.of_discrete.aestronglyMeasurable]
    unfold D
    rw [integral_const_mul, integral_sub hn.1 (integrable_const _), hn.2]
    simp


/-- Interval concentration with the lattice correction |c|, valid for a
count in a single cell or the sum over a block of cells. -/
theorem poisson_small_ball : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℕ} {r : ℝ≥0},
      HasLaw M (poissonMeasure r) P → 0 < r → ∀ c u h : ℝ, 0 < |c| → 0 ≤ h →
      P.real {ω | |c * ((M ω:ℝ)-r) - u| ≤ h} ≤ C*(h+|c|)/(|c| * √(r:ℝ)) := by
  obtain ⟨B, hB, hsup⟩ := poisson_atom_sup
  refine ⟨2*B, by linarith, ?_⟩
  intro Ω _ P M r hM hr c u h hc hh
  have := hM.isProbabilityMeasure
  have hr' : 0 < (r:ℝ) := hr
  have hB' : 0 ≤ B := by linarith
  let x := (r:ℝ) + u/c - h/|c|
  let L := 2*(h/|c|)
  let N := ⌈x+L⌉₊+1
  let S := (Finset.range N).filter fun k : ℕ => x ≤ (k:ℝ) ∧ (k:ℝ) ≤ x+L
  have hsub : {ω | |c * ((M ω:ℝ)-r) - u| ≤ h} ⊆ ⋃ k ∈ S, {ω | M ω = k} := by
    intro ω hw
    have hdist : |(M ω:ℝ) - ((r:ℝ) + u/c)| ≤ h/|c| := by
      rw [le_div_iff₀ hc, ← abs_mul, show ((M ω:ℝ) - ((r:ℝ) + u/c))*c =
        c*((M ω:ℝ)-r)-u by have hc' := abs_pos.mp hc; field_simp; ring]
      exact hw
    obtain ⟨hlo,hhi⟩ := abs_le.mp hdist
    have hlo' : x ≤ (M ω:ℝ) := by unfold x; linarith
    have hhi' : (M ω:ℝ) ≤ x+L := by unfold x L; linarith
    have hrng : (M ω:ℝ) ≤ ⌈x+L⌉₊ := hhi'.trans (Nat.le_ceil _)
    refine mem_iUnion₂.mpr ⟨M ω,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,hlo',hhi'⟩,rfl⟩
    exact Nat.lt_succ_of_le (by exact_mod_cast hrng)
  have hatom (k : ℕ) : P.real {ω | M ω = k} ≤ B/√(r:ℝ) := by
    rw [hM.measureReal_eq (p := fun n => n = k) MeasurableSet.of_discrete]
    exact hsup r hr k
  calc
    _ ≤ P.real (⋃ k ∈ S, {ω | M ω = k}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ S, P.real {ω | M ω = k} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ S, B/√(r:ℝ) := Finset.sum_le_sum fun k _ => hatom k
    _ = S.card*(B/√(r:ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L+1)*(B/√(r:ℝ)) := mul_le_mul_of_nonneg_right
        (card_nat_between N x L (by unfold L; positivity)) (by positivity)
    _ ≤ (L+2)*(B/√(r:ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by unfold L; field_simp

end OracleCount.GridCone
