/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
/- Modified: excerpt of TauCetiProject/TauCeti, TauCeti/Topology/Algebra/InfiniteSum/ENNReal.lean, reduced to the
declarations needed here. See vendor/kmt/README.md. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Order.MonotoneConvergence

public section

open Filter

open scoped ENNReal NNReal Topology

/-- A nonnegative extended real is at most `1 + ∑ₖ 2^k 1{2^k < y}`, with equality when `y` is a
power of two. -/
theorem ENNReal.le_one_add_tsum_pow_indicator (y : ℝ≥0∞) :
    y ≤ 1 + ∑' k : ℕ, if (2 : ℝ≥0∞) ^ k < y then 2 ^ k else 0 := by
  set t : ℕ → ℝ≥0∞ := fun k ↦ if 2 ^ k < y then 2 ^ k else 0
  by_contra! hy
  -- Each partial sum `1 + ∑ k < n, t k` is at most the full series, which is below `y`.
  have hpart (n : ℕ) : 1 + ∑ k ∈ Finset.range n, t k ≤ 1 + ∑' k, t k := by
    gcongr; exact sum_le_tsum _
  -- By induction `2 ^ n ≤ 1 + ∑ k < n, t k`: then `2 ^ n < y`, so `t n = 2 ^ n`.
  have hpow (n : ℕ) : (2 : ℝ≥0∞) ^ n ≤ 1 + ∑ k ∈ Finset.range n, t k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have htn : t n = 2 ^ n := by simp [t, (ih.trans (hpart n)).trans_lt hy]
      rw [Finset.sum_range_succ, ← add_assoc, htn, pow_succ, mul_two]
      gcongr
  -- So the finite series dominates every `2 ^ n`, which is absurd.
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hy.ne_top
  have : (n : ℝ≥0∞) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  exact (hn.trans this).not_ge ((hpow n).trans (hpart n))

namespace ENNReal

variable {I Y : Type*} {v : I → ℝ≥0∞} {w : Y → ℝ≥0∞}

end ENNReal
