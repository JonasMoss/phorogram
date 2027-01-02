module

public import PseudoRegular.PhaseIncrement
import Mathlib.Tactic

open MeasureTheory Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk
variable {m j : ℕ}


private theorem phase_charge {K u : ℝ} (hk : 0 < K) (k : ℕ) :
    K*(16^4:ℝ)^(k+1) * (K*(16^4:ℝ)^k) * exp (-(u+100*(k+1:ℝ))) ≤
    (K^2*exp (-u)/2)*(1/2:ℝ)^k := by
  have he : (16^4:ℝ)^2 * exp (-100) ≤ 1/2 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have hh : (2:ℝ)^100 ≤ exp 100 := by
      have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
        (show 2 ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 100
      rw [← exp_natCast_mul] at h
      simpa using h
    linarith
  rw [show -(u+100*(k+1:ℝ)) = -u + (↑(k+1:ℕ))*(-100) by push_cast; ring,
    exp_add,exp_natCast_mul]
  calc
    _ ≤ K*(16^4:ℝ)^(k+1) * (K*(16^4:ℝ)^(k+1)) * (exp (-u)*exp (-100)^(k+1)) := by
      gcongr <;> norm_num
    _ = K^2 * exp (-u) * ((16^4:ℝ)^2 * exp (-100))^(k+1) := by
      rw [mul_pow,(pow_mul (16^4:ℝ) 2 (k+1)).symm,Nat.mul_comm 2,pow_mul]; ring
    _ ≤ K^2 * exp (-u) * (1/2:ℝ)^(k+1) := by
      gcongr
    _ = _ := by rw [pow_succ]; ring

private theorem phase_union_charge (E : ℕ → Set (ℕ → ℝ)) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ k, gaussLaw.real (E k) ≤ B/2*(1/2:ℝ)^k) :
    gaussLaw.real (⋃ k, E k) ≤ B := by
  have hs : HasSum (fun k : ℕ => B/2*(1/2:ℝ)^k) B := by
    convert (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).mul_left (B/2) using 1
    ring
  apply ENNReal.toReal_le_of_le_ofReal hb
  refine (measure_iUnion_le E).trans ?_
  calc
    _ ≤ ∑' k, ENNReal.ofReal (B/2*(1/2:ℝ)^k) := by
      refine tsum_le_tsum fun k => ?_
      exact (ofReal_measureReal (μ := gaussLaw) (s := E k)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (h k))
    _ = ENNReal.ofReal B := by rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k : ℕ => by positivity) hs.summable,hs.tsum_eq]

/-- Uniform noise increment bounds across the full sequence of refinements. -/
theorem phase_chain_event (T : ℕ → Finset (ScanRun m j)) {K δ u : ℝ} (hk : 0 < K)
    (hT : ∀ k, ((T k).card:ℝ) ≤ K * (16^4:ℝ)^k) (hd : 0 < δ) (hu : 1 ≤ u) :
    ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussLaw.real E ≤ K^2*exp (-u) ∧
      ∀ g ∉ E, ∀ k : ℕ, ∀ r ∈ T (k+1), ∀ s ∈ T k, r.distance s δ ≤ 4/(16:ℝ)^k →
        r.noise δ g - s.noise δ g ≤ 8/(4:ℝ)^k*(u+100*(k+1:ℝ)) := by
  let t := fun k : ℕ => u+100*(k+1:ℝ)
  let F := fun (k : ℕ) (r s : ScanRun m j) => {g |
    r.distance s δ ≤ 4/(16:ℝ)^k ∧ 8/(4:ℝ)^k*t k < r.noise δ g - s.noise δ g}
  let E := fun k : ℕ => ⋃ r ∈ T (k+1), ⋃ s ∈ T k, F k r s
  have hF (k : ℕ) (r s : ScanRun m j) : gaussLaw.real (F k r s) ≤ exp (-(t k)) := by
    by_cases h : r.distance s δ ≤ 4/(16:ℝ)^k
    · have ht : 1 ≤ t k := by unfold t; linarith [Nat.cast_nonneg (α := ℝ) k]
      refine (measureReal_mono ?_).trans
        (r.fine_tail s hd (by positivity) h ht)
      have he : √((4:ℝ)/16^k) = 2/4^k := by
        rw [show (4:ℝ)/16^k = (2/4^k:ℝ)^2 by
          rw [div_pow,← pow_mul,Nat.mul_comm,pow_mul]; norm_num, sqrt_sq (by positivity)]
      exact fun g hg => by
        simp only [Set.mem_ofPred_eq,he,show 4*(2/(4:ℝ)^k) = 8/4^k by ring]
        exact hg.2.le
    · simp [F,h,(exp_pos _).le]
  refine ⟨⋃ k, E k, ?_,phase_union_charge E (by positivity) ?_,?_⟩
  · refine MeasurableSet.iUnion fun k => (T (k+1)).measurableSet_biUnion fun r _ =>
      (T k).measurableSet_biUnion fun s _ => ?_
    by_cases h : r.distance s δ ≤ 4/(16:ℝ)^k
    · simp only [F,h,true_and]
      exact measurableSet_lt measurable_const
        ((r.noise_continuous δ).measurable.sub (s.noise_continuous δ).measurable)
    · simp [F,h]
  · intro k
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hh (r : ScanRun m j) :
        gaussLaw.real (⋃ s ∈ T k, F k r s) ≤ (T k).card * exp (-(t k)) := by
      refine (measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ (fun s _ => hF k r s)).trans_eq ?_)
      rw [nsmul_eq_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun r _ => hh r)).trans ?_
    rw [nsmul_eq_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul (hT _) (hT _) (by positivity) (by positivity)) (exp_pos _).le).trans
        (phase_charge hk k)
  intro g hg k r hr s hs hd'
  by_contra! h
  exact hg (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion₂.mpr ⟨r,hr,Set.mem_iUnion₂.mpr
    ⟨s,hs,hd',h⟩⟩⟩)

end OracleCount.PseudoRegular
