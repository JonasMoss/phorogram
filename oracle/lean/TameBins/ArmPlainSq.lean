module

public import TameBins.ArmPlainCount
public import TameBins.LinksExist
import Mathlib.Tactic

/-!
# Mean squares of errors

`Err P E c`: the root of the mean square of `E` is at most `c`. These numbers may be added
(`Err.add`, `Err.sum`). The number of observations in a set with `ν ≤ 1` expected observations has
`c = √(2ν)` (`obs_few`), and the indicator of at least one observation has `c = √ν` (`obs_one`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Zone.Parts
open FreeCuts (Knot below upto)

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E F : Ω → ℝ} {c d : ℝ}

/-- The root of the mean square is at most `c`. -/
def Err (P : Measure Ω) (E : Ω → ℝ) (c : ℝ) : Prop :=
  MemLp E 2 P ∧ eLpNorm E 2 P ≤ ENNReal.ofReal c

theorem norm_eq (h : MemLp E 2 P) : eLpNorm E 2 P = ENNReal.ofReal √(∫ x, E x ^ 2 ∂P) := by
  rw [h.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  rw [Real.sqrt_eq_rpow]
  simp

theorem Err.of_sq (h : MemLp E 2 P) (hc : 0 ≤ c) (h1 : ∫ x, E x ^ 2 ∂P ≤ c ^ 2) : Err P E c :=
  ⟨h, norm_eq h ▸ ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨hc, h1⟩)⟩

theorem Err.sq (h : Err P E c) (hc : 0 ≤ c) : ∫ x, E x ^ 2 ∂P ≤ c ^ 2 := by
  have h1 := h.2
  rw [norm_eq h.1, ENNReal.ofReal_le_ofReal_iff hc] at h1
  exact (Real.sqrt_le_iff.1 h1).2

theorem Err.mono (h : Err P E c) (hc : c ≤ d) : Err P E d :=
  ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hc)⟩

theorem Err.add (h : Err P E c) (h' : Err P F d) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Err P (fun x => E x + F x) (c + d) := by
  refine ⟨h.1.add h'.1, (eLpNorm_add_le one_le_two).trans ?_⟩
  rw [ENNReal.ofReal_add hc hd]
  exact add_le_add h.2 h'.2

theorem Err.zero : Err P (fun _ => 0) 0 := ⟨MemLp.zero, by simp⟩

theorem Err.sum (S : Finset ι) {E : ι → Ω → ℝ} {c : ι → ℝ} (h : ∀ i ∈ S, Err P (E i) (c i))
    (hc : ∀ i ∈ S, 0 ≤ c i) : Err P (fun x => ∑ i ∈ S, E i x) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Err.zero
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])) fun i hi => hc i (by simp [hi]))
      (hc a (by simp)) (Finset.sum_nonneg fun i hi => hc i (by simp [hi]))

theorem Err.const_mul (h : Err P E c) {a : ℝ} (ha : 0 ≤ a) : Err P (fun x => a * E x) (a * c) := by
  refine ⟨h.1.const_mul a, ?_⟩
  have := eLpNorm_const_smul_le (c := a) (f := E) (p := 2) (μ := P)
  refine this.trans ?_
  rw [ENNReal.ofReal_mul ha, Real.eNorm_eq_ofReal ha]
  gcongr
  exact h.2

/-! ## Observations -/

variable {f : ℝ → ℝ} {n : ℕ} {V : Set ℝ}

theorem obs_eq (V : Set ℝ) (X : Fin n → ℝ) :
    (obs X V : ℝ) = ∑ i, V.indicator (fun _ => (1 : ℝ)) (X i) := by
  classical
  simp only [obs, indicator_apply]
  rw [Finset.sum_boole]

theorem measurable_obs (hV : MeasurableSet V) : Measurable fun X : Fin n → ℝ => (obs X V : ℝ) := by
  simp only [obs_eq]
  exact Finset.measurable_sum _ fun i _ => (measurable_const.indicator hV).comp (measurable_pi_apply i)

theorem obs_le (V : Set ℝ) (X : Fin n → ℝ) : obs X V ≤ n := by
  classical
  unfold obs
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem obs_memLp (hf : Density f) (hV : MeasurableSet V) :
    MemLp (fun X : Fin n → ℝ => (obs X V : ℝ)) 2 (samples f n) := by
  have := hf.prob_samples n
  refine MemLp.of_bound (measurable_obs hV).aestronglyMeasurable n (.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast obs_le V X

theorem obs_moments (hf : Density f) (hV : MeasurableSet V) :
    ∫ X : Fin n → ℝ, (obs X V : ℝ) ∂samples f n = n * (law f).real V ∧
    ∫ X : Fin n → ℝ, (obs X V : ℝ) ^ 2 ∂samples f n ≤
      n * (law f).real V + (n * (law f).real V) ^ 2 := by
  have := hf.prob
  have := hf.prob_samples n
  set g : ℝ → ℝ := V.indicator fun _ => (1 : ℝ)
  have hg : MemLp g 2 (law f) := (memLp_const 1).indicator hV.nullMeasurableSet
  have h1 : ∫ x, g x ∂law f = (law f).real V := by
    simp only [g]; rw [integral_indicator hV]; simp
  have hi (i : Fin n) : Integrable (fun X : Fin n → ℝ => g (X i)) (samples f n) :=
    integrable_comp_eval (μ := fun _ => law f) (hg.integrable one_le_two)
  have e1 : ∫ X : Fin n → ℝ, (obs X V : ℝ) ∂samples f n = n * (law f).real V := by
    simp only [obs_eq]
    rw [integral_finsetSum _ fun i _ => hi i]
    have (i : Fin n) : ∫ X, g (X i) ∂samples f n = (law f).real V := by
      rw [← h1]
      exact integral_comp_eval (μ := fun _ : Fin n => law f) hg.aestronglyMeasurable
    simp [this]
  refine ⟨e1, ?_⟩
  have h2 := variance_eq_sub (obs_memLp (n := n) hf hV)
  have h3 : Var[fun X : Fin n → ℝ => (obs X V : ℝ); samples f n] = ∑ _i : Fin n, Var[g; law f] := by
    have := variance_sum_pi (μ := fun _ : Fin n => law f) (X := fun _ => g) fun _ => hg
    rw [← this, samples]
    congr 1
    funext X
    rw [obs_eq, Finset.sum_apply]
  have h4 : Var[g; law f] ≤ (law f).real V := by
    refine (variance_le_expectation_sq hg.aestronglyMeasurable).trans (le_of_eq ?_)
    rw [← h1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ V <;> simp [g, hx]
  rw [e1] at h2
  have h5 : ∑ _i : Fin n, Var[g; law f] ≤ n * (law f).real V := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    gcongr
  simp only [Pi.pow_apply] at h2
  linarith

/-- Few observations. -/
theorem obs_few (hf : Density f) (hV : MeasurableSet V) {ν : ℝ} (h : n * (law f).real V ≤ ν)
    (h1 : ν ≤ 1) : Err (samples f n) (fun X => (obs X V : ℝ)) √(2 * ν) := by
  have h0 : 0 ≤ n * (law f).real V := by positivity
  refine .of_sq (obs_memLp hf hV) (Real.sqrt_nonneg _) ((obs_moments hf hV).2.trans ?_)
  rw [Real.sq_sqrt (by linarith)]
  nlinarith

/-- At least one observation. -/
theorem obs_one (hf : Density f) (hV : MeasurableSet V) {ν : ℝ} (h : n * (law f).real V ≤ ν) :
    Err (samples f n) (fun X => ((min 1 (obs X V) : ℕ) : ℝ)) √ν := by
  have := hf.prob_samples n
  have h0 : 0 ≤ n * (law f).real V := by positivity
  have hm : Measurable fun X : Fin n → ℝ => ((min 1 (obs X V) : ℕ) : ℝ) := by
    push_cast
    exact measurable_const.min (measurable_obs hV)
  have hb (X : Fin n → ℝ) : ((min 1 (obs X V) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast min_le_left _ _
  have hm2 : MemLp (fun X : Fin n → ℝ => ((min 1 (obs X V) : ℕ) : ℝ)) 2 (samples f n) :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun X => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hb X)
  refine .of_sq hm2 (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (h0.trans h)]
  refine le_trans ?_ ((obs_moments hf hV).1.le.trans h)
  refine integral_mono hm2.integrable_sq ((obs_memLp hf hV).integrable one_le_two) fun X => ?_
  have h2 : ((min 1 (obs X V) : ℕ) : ℝ) ≤ obs X V := by exact_mod_cast min_le_right _ _
  have h3 : (0 : ℝ) ≤ ((min 1 (obs X V) : ℕ) : ℝ) := Nat.cast_nonneg _
  have := hb X
  simp only; nlinarith

end TameBins.Zone.Parts
