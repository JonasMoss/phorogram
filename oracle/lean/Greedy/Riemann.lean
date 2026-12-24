import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Passing the nominal coverage estimate to the continuum -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace GreedyNominal

/-- A left sum of sufficiently fine mesh controls the integral from above.
Each function in the array can use a different mesh. -/
theorem mesh_for {f : ℝ → ℝ} (hc : Continuous f) (B : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ G : ℕ, 0 < G ∧ B ≤ G ∧
      (∫ x in (0:ℝ)..1, f x) ≤ (∑ i ∈ Finset.range G, f ((i:ℝ)/G)) / (G:ℝ) + ε := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hc.continuousOn (s := Icc (0:ℝ) 1))) ε he
  obtain ⟨G,hG⟩ := exists_nat_gt (max (B:ℝ) (1/δ))
  obtain ⟨hB,hstep⟩ := max_lt_iff.mp hG
  have hg : 0 < (G:ℝ) := (by positivity : (0:ℝ) < 1/δ).trans hstep
  have hw : (1:ℝ)/G ≤ δ := (div_le_iff₀ hg).mpr (by
    rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp hstep).le)
  let a := fun i : ℕ => (i:ℝ)/G
  have ha : a 0 = 0 := by simp [a]
  have hb : a G = 1 := div_self hg.ne'
  have hm : Monotone a :=
    fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) hg.le
  have hh := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := G) (μ := volume)
    (fun i _ => hc.intervalIntegrable (a i) (a (i+1)))
  rw [ha,hb] at hh
  refine ⟨G,by exact_mod_cast hg,by exact_mod_cast hB.le,?_⟩
  rw [← hh]
  calc
    _ ≤ ∑ i ∈ Finset.range G, (f (a i)+ε)/G := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hl := hm (Nat.le_succ i)
      have hs : a (i+1) - a i = 1/G := by simp [a,add_div]
      have h0 := ha.symm.le.trans (hm (Nat.zero_le i))
      have h1 := (hm (Finset.mem_range.mp hi : i+1 ≤ G)).trans hb.le
      have hle (x : ℝ) (hx : x ∈ Icc (a i) (a (i+1))) : f x ≤ f (a i)+ε := by
        have hdist : dist x (a i) ≤ δ := by
          rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
          linarith only [hx.2,hs,hw]
        have h := hu x ⟨h0.trans hx.1,hx.2.trans h1⟩ (a i) ⟨h0,hl.trans h1⟩ hdist
        rw [Real.dist_eq] at h
        linarith only [le_abs_self (f x-f (a i)),h]
      refine (intervalIntegral.integral_mono_on hl (hc.intervalIntegrable _ _)
        intervalIntegrable_const hle).trans_eq ?_
      rw [intervalIntegral.integral_const,hs,smul_eq_mul]
      ring
    _ = _ := by
      rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
        nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hg.ne']

end GreedyNominal
