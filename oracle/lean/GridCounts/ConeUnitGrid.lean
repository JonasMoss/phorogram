module
public import GridCounts.ConeSample
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Unit intervals of the integrated intensity

For oracle/notes/ratio-one-general.md, §3, Lemma 1, step 1. In an atomless
window use the cumulative expected count as a clock. Each complete tick
has expected count one, even when the density vanishes on subintervals.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Choose every complete tick up to m in [l,r], with q 0 fixed at l.
The level sets can be intervals. Their ordering gives monotonicity without
requiring a strictly positive density. -/
theorem unit_count_grid {P : Measure ℝ} [IsProbabilityMeasure P] [NullSingletonClass P]
    {n m : ℕ} {l r : ℝ} (hlr : l ≤ r) (hmass : (m:ℝ) ≤ n * P.real (Ioc l r)) :
    ∃ q : ℕ → ℝ, Monotone q ∧ q 0 = l ∧ q m ≤ r ∧
      (∀ i ≤ m, (n:ℝ) * P.real (Ioc l (q i)) = i) ∧
      ∀ i < m, (n:ℝ) * P.real (Ioc (q i) (q (i+1))) = 1 := by
  let F (z : ℝ) := (n:ℝ) * P.real (Ioc l z)
  have hc : ContinuousOn F (Icc l r) := by
    have h := (integrable_const (μ := P) (1:ℝ)).continuous_primitive l
    refine (continuous_const.mul h : Continuous (fun z => (n:ℝ) *
      ∫ _ in l..z, (1:ℝ) ∂P)).continuousOn.congr ?_
    intro z hz
    simp [F,intervalIntegral.integral_of_le hz.1]
  have hm : Monotone F := fun _ _ h =>
    mul_le_mul_of_nonneg_left (measureReal_mono (Ioc_subset_Ioc_right h)) (Nat.cast_nonneg _)
  have level (i : ℕ) : ∃ z ∈ Icc l r, (i = 0 → z = l) ∧ (i ≤ m → F z = i) := by
    by_cases hi : i = 0
    · exact ⟨l,⟨le_rfl,hlr⟩,fun _ => rfl,by simp [hi,F]⟩
    by_cases h : i ≤ m
    · obtain ⟨z,hz,he⟩ := intermediate_value_Icc hlr hc
        (show (i:ℝ) ∈ Icc (F l) (F r) from
          ⟨by simp [F],(Nat.cast_le.mpr h).trans hmass⟩)
      exact ⟨z,hz,fun h => (hi h).elim,fun _ => he⟩
    exact ⟨l,⟨le_rfl,hlr⟩,fun _ => rfl,fun he => (h he).elim⟩
  choose x hx h0 hF using level
  let q := fun i => x (min i m)
  have hq : Monotone q := by
    intro i j hij
    unfold q
    rcases (min_le_min_right m hij).eq_or_lt with he|hlt
    · exact le_of_eq (congrArg x he)
    by_contra! h
    have he := hm h.le
    rw [hF _ (min_le_right _ _),hF _ (min_le_right _ _)] at he
    exact hlt.not_ge (Nat.cast_le.mp he)
  have hq0 : q 0 = l := by simpa [q] using h0 0 rfl
  have hlev (i : ℕ) (hi : i ≤ m) : F (q i) = i := by simpa [q,min_eq_left hi] using hF i hi
  refine ⟨q,hq,hq0,(hx _).2,hlev,?_⟩
  intro i hi
  have he := hlev (i+1) hi
  have hleft : l ≤ q i := hq0 ▸ hq (Nat.zero_le i)
  unfold F at he hlev
  rw [← Ioc_union_Ioc_eq_Ioc hleft (hq (Nat.le_succ i)),
    measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, mul_add,
    hlev i hi.le, Nat.cast_succ] at he
  exact add_left_cancel he

end OracleCount.GridCone
