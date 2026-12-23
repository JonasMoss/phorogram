import Greedy.NominalStarts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Vanishing fraction missed on an auxiliary comparison grid

This is the limit of the finite arithmetic estimate. The grids need not be
nested or commensurable. The comparison has G n equally spaced sites from
0 through (G n - 1)/(G n), in units of the full support.
-/
namespace GreedyNominal

open GreedyStarts Filter Topology

/-- As the number of distinct odd parts diverges, the fraction of sites
farther than the chosen relative tolerance from every nominal midpoint
tends to zero. No probabilistic hypothesis is used. -/
theorem coverage_limit {D : ℕ} {G B : ℕ → ℕ} {js : ℕ → List ℕ}
    (hd : 2 ≤ D)
    (hg : ∀ᶠ n in atTop, 0 < G n)
    (hb : ∀ᶠ n in atTop, B n ≤ G n)
    (hjs : ∀ᶠ n in atTop, ∀ j ∈ js n, 0 < j ∧ j ≤ B n)
    (hk : Tendsto (fun n => ((js n).map oddPart).eraseDups.length) atTop atTop) :
    Tendsto (fun n => ((farSites D (G n) ((js n).map (bandCount (B n)))).length : ℝ) /
      (G n : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨Q,hQ⟩ := exists_nat_gt ((3 : ℝ)*D*D/ε)
  have hQr : (0 : ℝ) < Q := lt_of_le_of_lt (by positivity) hQ
  have hp : 0 < Q := by exact_mod_cast hQr
  have hnum : (3 : ℝ)*D*D < (Q:ℝ)*ε := (div_lt_iff₀ hε).mp hQ
  filter_upwards [hg,hb,hjs,hk.eventually (eventually_ge_atTop (Q^3))] with
    n hgn hbn hjn hkn
  have h := coverage_starts hgn hd (by omega : 0 < D)
    (Nat.mul_le_mul_left D hbn) hjn hp hkn
  have hgr : (0 : ℝ) < G n := by exact_mod_cast hgn
  let z := (farSites D (G n) ((js n).map (bandCount (B n)))).length
  have hx : (Q:ℝ)*z ≤ 3*(D:ℝ)*D*G n := by exact_mod_cast h
  have hs := lt_of_le_of_lt hx (mul_lt_mul_of_pos_right hnum hgr)
  rw [mul_assoc (Q:ℝ)] at hs
  have hz : (z:ℝ)/(G n:ℝ) < ε :=
    (div_lt_iff₀ hgr).mpr (lt_of_mul_lt_mul_left hs hQr.le)
  change dist ((z:ℝ)/(G n:ℝ)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (z:ℝ)/(G n:ℝ))]
  exact hz

#print axioms GreedyNominal.coverage_limit

end GreedyNominal
