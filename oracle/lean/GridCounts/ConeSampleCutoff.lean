module
public import GridCounts.ConeHistogramTrial
import Mathlib.Tactic

/-! # One omitted radius and count threshold for all sampled trials

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Reserve one quarter
of the coarse probability for the slope term in the cone estimate and
one quarter for the jump of the empirical walk.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem sample_cutoff {p D m : ℝ} (hp : 0 < p) (hD : 0 ≤ D) (hm : 0 < m) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/10^13 ∧ ∃ K : ℝ, 1 ≤ K ∧ 1/m ≤ K ∧
      ∀ {u v y : ℝ}, 0 < u → K ≤ v → m ≤ y →
      let c := √(1/(v*y))
      0 < c ∧ c ≤ 1 ∧ D*(300001*u/√u*√(⌊κ/u⌋₊:ℝ) + c) ≤ p/2 := by
  let e := min 1 (p/(4*(D+1)))
  have he : 0 < e := lt_min zero_lt_one (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have heD : e * (4*(D+1)) ≤ p :=
    (le_div_iff₀ (by positivity : 0 < 4*(D+1))).mp (min_le_right _ _)
  let κ := min (1/10^13) ((e/300001)^2)
  have hk : 0 < κ := lt_min (by norm_num) (by positivity)
  let K := max (max 1 (1/m)) ((1/e^2)/m)
  have hK : 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨κ,hk,min_le_left _ _,K,hK,(le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro u v y hu hv hy
  have hv' := zero_lt_one.trans_le (hK.trans hv)
  have hy' := hm.trans_le hy
  have hlarge : 1/e^2 ≤ v*y :=
    ((div_le_iff₀ hm).mp ((le_max_right _ _).trans hv)).trans
      (mul_le_mul_of_nonneg_left hy hv'.le)
  have hj : √(1/(v*y)) ≤ e := by
    apply (sqrt_le_iff).mpr
    refine ⟨he.le, (div_le_iff₀ (mul_pos hv' hy')).mpr ?_⟩
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hlarge
  have hs : 300001*u/√u*√(⌊κ/u⌋₊:ℝ) ≤ e := by
    have hku := (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg hk.le hu.le))
    have heq : u/√u = √u := (div_eq_iff (sqrt_pos.mpr hu).ne').mpr (mul_self_sqrt hu.le).symm
    rw [mul_div_assoc,heq,mul_assoc,← Real.sqrt_mul hu.le,mul_comm u]
    apply (le_div_iff₀' (by norm_num : (0:ℝ) < 300001)).mp
    exact (sqrt_le_iff).mpr ⟨by positivity,hku.trans (min_le_right _ _)⟩
  refine ⟨by positivity,hj.trans he1,?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add hs hj) hD).trans (by linarith)

end OracleCount.GridCone
