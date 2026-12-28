module

public import GridCounts.ConePoissonSteps
public import GridCounts.ConeSample
public import PaperLib.Probability.FunctionalLimit.BrokenLine
import Mathlib.Tactic

/-! # The unit-intensity grid of the Poisson sample

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Cut the window at
deterministic quantiles of the intensity so that each full interval has
expected count one. The interpolated walk has exactly the canonical law.
No assumptions on the increments after the last full interval are needed.
-/

open Set MeasureTheory ProbabilityTheory
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Centered count on a full unit of the intensity clock. -/
def countStep (q : ℕ → ℝ) (i : ℕ) (w : Batch) : ℝ :=
  (countIn (Ioc (q i) (q (i+1))) w : ℝ) - 1

private def prefixWalk (m : ℕ) :=
  donskerWalk m (fun i (x : Fin m → ℕ) =>
    if h : i < m then (x ⟨i,h⟩ : ℝ) - 1 else 0)

/-- At time one the interpolation coefficient of the unused next
increment is zero. This also covers a walk with no steps. -/
private theorem walk_prefix {Ω : Type*} (x : ℕ → Ω → ℕ) (m : ℕ) :
    donskerWalk m (fun i ω => (x i ω : ℝ)-1) =
      prefixWalk m ∘ (fun ω (i : Fin m) => x i.val ω) := by
  funext ω
  ext t
  let k := ⌊(m:ℝ)*(t:ℝ)⌋₊
  have hm : (m:ℝ)*(t:ℝ) ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg _) t.property.2
  have hk : k ≤ m := Nat.floor_le_of_le hm
  simp only [Function.comp_apply, prefixWalk, donskerWalk_apply, brokenLine_apply]
  congr 1
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) ?_
  · simp only [dite_eq_left ((Finset.mem_range.mp hi).trans_le hk)]
  · by_cases h : k < m
    · unfold k at h
      simp only [dite_eq_left h]
    · have he : (m:ℝ)*(t:ℝ) = k := le_antisymm (hm.trans (by exact_mod_cast le_of_not_gt h))
        (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.property.1))
      rw [show (m:ℝ)*(t:ℝ) - k = 0 from sub_eq_zero.mpr he, zero_smul, zero_smul]

private def unitCounts (m : ℕ) (q : ℕ → ℝ) (w : Batch) (i : Fin m) :=
  countIn (Ioc (q i) (q (i.val+1))) w

private theorem unitCounts_meas (m : ℕ) (q : ℕ → ℝ) : Measurable (unitCounts m q) :=
  Measurable.of_eval fun _ => measurable_countIn measurableSet_Ioc

theorem measurable_countWalk (m : ℕ) (q : ℕ → ℝ) : Measurable (donskerWalk m (countStep q)) := by
  have he : donskerWalk m (countStep q) = prefixWalk m ∘ unitCounts m q :=
    walk_prefix (fun i => countIn (Ioc (q i) (q (i+1)))) m
  rw [he]
  exact (measurable_of_countable _).comp (unitCounts_meas m q)

variable {P : Measure ℝ} [IsProbabilityMeasure P] {m n : ℕ} {q : ℕ → ℝ}

/-- The finite vector of counts agrees in distribution with the corresponding
coordinates on the canonical product space. -/
theorem unitCounts_law (hq : Monotone q)
    (hmass : ∀ i < m, (n:ℝ)*P.real (Ioc (q i) (q (i+1))) = 1) :
    (poissonSample P n).map (fun w (i : Fin m) => countIn (Ioc (q i) (q (i.val+1))) w) =
      poissonStepsLaw.map (fun ω (i : Fin m) => ω i) := by
  let S := fun i : Fin m => Ioc (q i) (q (i.val+1))
  have hdis : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact Ioc_disjoint_Ioc_of_le (hq (Fin.lt_def.mp h))
    · exact (Ioc_disjoint_Ioc_of_le (hq (Fin.lt_def.mp h))).symm
  have hi := countIn_independent P n (fun _ => measurableSet_Ioc) hdis
  have hi' := poissonStepsLaw_indep.precomp (Fin.val_injective (n := m))
  refine ((iIndepFun_iff_map_fun_eq_pi_map
    (fun _ => (measurable_countIn measurableSet_Ioc).aemeasurable)).mp hi).trans ?_
  refine Eq.trans ?_ ((iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin m => (poissonStepsLaw_eval i).aemeasurable)).mp hi').symm
  congr 1
  funext i
  rw [countIn_law P n measurableSet_Ioc, (poissonStepsLaw_eval i).map_eq]
  congr 1
  apply NNReal.eq
  simpa only [NNReal.coe_mul,NNReal.coe_natCast,ENNReal.coe_toNNReal_eq_toReal,
    NNReal.coe_one,measureReal_def] using hmass i.val i.isLt

/-- Equality as measures on the space of continuous paths with the uniform topology. -/
theorem countWalk_law (hq : Monotone q)
    (hmass : ∀ i < m, (n:ℝ)*P.real (Ioc (q i) (q (i+1))) = 1) :
    (poissonSample P n).map (donskerWalk m (countStep q)) =
      poissonStepsLaw.map (donskerWalk m poissonStep) := by
  have hx : donskerWalk m (countStep q) = prefixWalk m ∘ unitCounts m q :=
    walk_prefix (fun i => countIn (Ioc (q i) (q (i+1)))) m
  have hy : donskerWalk m poissonStep = prefixWalk m ∘ (fun ω (i : Fin m) => ω i) :=
    walk_prefix (fun i (ω : ℕ → ℕ) => ω i) m
  have hprefix := measurable_of_countable (prefixWalk m)
  have hcoord : Measurable (fun (ω : ℕ → ℕ) (i : Fin m) => ω i) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  rw [hx,hy,← Measure.map_map hprefix (unitCounts_meas m q),
    ← Measure.map_map hprefix hcoord]
  exact congrArg (Measure.map (prefixWalk m)) (unitCounts_law hq hmass)

end OracleCount.GridCone
