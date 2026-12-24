/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Probability/Distributions/Binomial/Complement.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Probability.Distributions.Binomial

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- Counting failures instead of successes complements the binomial success probability. -/
@[simp]
theorem map_sub_binomial (n : ℕ) (p : unitInterval) :
    (binomial n p).map (fun k ↦ n - k) = binomial n (unitInterval.symm p) := by
  rw [binomial_eq_sum_dirac, binomial_eq_sum_dirac,
    Measure.map_finset_sum Measurable.of_discrete.aemeasurable]
  simp_rw [Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_dirac' Measurable.of_discrete]
  simp_rw [← Nat.range_succ_eq_Iic]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkn, unitInterval.coe_symm_eq,
    sub_sub_cancel, Nat.choose_symm hkn]
  congr 2
  ring

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

/-- The failure count of binomially distributed trials has the complementary success
probability. -/
theorem sub_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X (binomial n p) P) :
    HasLaw (fun ω ↦ n - X ω) (binomial n (unitInterval.symm p)) P := by
  exact (⟨Measurable.of_discrete.aemeasurable, map_sub_binomial n p⟩ :
    HasLaw (fun k ↦ n - k) (binomial n (unitInterval.symm p)) (binomial n p)).comp hX

end ProbabilityTheory.HasLaw
