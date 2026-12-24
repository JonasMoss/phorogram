module

public import CountGap.Defs
public import PriceLimit.Sure
import Mathlib.Tactic

/-! # Partitions with few bins, and the mean of large values of the optimum -/

open MeasureTheory ProbabilityTheory Finset
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open SharpRisk SharpCount SharpCount.Mesh

variable {δ : ℝ}

/-- A partition with at most ℓ/6 bins of total length ℓ costs at least 3ℓ. -/
theorem few_bins (hδ : 0 < δ) (W : ℕ → ℝ) {κ : ℕ → ℕ} (hκ : StrictMono κ) {n : ℕ}
    (h : (n:ℝ) ≤ wid δ (κ 0) (κ n) / 6) :
    3 * wid δ (κ 0) (κ n) ≤ ∑ l ∈ range n, bin δ W (κ l) (κ (l+1)) := by
  have hs (m : ℕ) : wid δ (κ 0) (κ m) = ∑ l ∈ range m, wid δ (κ l) (κ (l+1)) := by
    induction m with
    | zero => simp [wid_self]
    | succ m ih => rw [sum_range_succ, ← ih, wid_add]
  have h1 : ∑ l ∈ range n, (9*wid δ (κ l) (κ (l+1)) - 36) ≤
      ∑ l ∈ range n, bin δ W (κ l) (κ (l+1)) := by
    refine sum_le_sum fun l _ => ?_
    have hl := hκ (Nat.lt_succ_self l)
    have hw := wid_pos hδ hl
    rw [bin, stepOf_cst hδ hl]
    have h2 : 0 ≤ (W (κ (l+1)) - W (κ l))^2 / wid δ (κ l) (κ (l+1)) := by positivity
    nlinarith [mul_nonneg (show 0 ≤ wid δ (κ l) (κ (l+1)) + 12 by linarith)
      (sq_nonneg (wid δ (κ l) (κ (l+1)) - 6))]
  rw [sum_sub_distrib, ← mul_sum, ← hs, sum_const, card_range, nsmul_eq_mul] at h1
  linarith

/-- The sum of k squares deviates from k by about √k. -/
private theorem squares_dev (k : ℕ) :
    Integrable (fun g : ℕ → ℝ => (∑ i ∈ range k, (g i^2 - 1))^2) gaussLaw ∧
    ∫ g, (∑ i ∈ range k, (g i^2 - 1))^2 ∂gaussLaw ≤ k * fourth := by
  let X (i : ℕ) (g : ℕ → ℝ) : ℝ := g i^2
  have hX (i : ℕ) : MemLp (X i) 2 gaussLaw := PriceLimit.sq_memLp i
  have hI : iIndepFun X gaussLaw := (iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1)
    (X := fun _ (x : ℝ) => x^2) fun _ => by fun_prop)
  have hs : MemLp (∑ i ∈ range k, X i) 2 gaussLaw := memLp_finsetSum' _ fun i _ => hX i
  have hE : ∫ g, (∑ i ∈ range k, X i) g ∂gaussLaw = k := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => PriceLimit.sq_integrable i]
    simp only [PriceLimit.sq_mean]; simp
  have e : (fun g : ℕ → ℝ => (∑ i ∈ range k, (g i^2 - 1))^2) =
      fun g => ((∑ i ∈ range k, X i) g - k)^2 := by
    ext g
    simp [X, sum_sub_distrib]
  rw [e]
  refine ⟨(hs.sub (memLp_const _)).integrable_sq, ?_⟩
  have hV : variance (∑ i ∈ range k, X i) gaussLaw ≤ k * fourth := by
    rw [IndepFun.variance_sum (fun i _ => hX i) fun i _ j _ hij => hI.indepFun hij]
    refine (sum_le_sum (g := fun _ => fourth) fun i _ => ?_).trans (by simp)
    refine (variance_le_expectation_sq (hX i).aestronglyMeasurable).trans (le_of_eq ?_)
    rw [← PriceLimit.four_mean i]
    exact integral_congr_ae (ae_of_all _ fun g => by simp only [X, Pi.pow_apply]; ring)
  rwa [variance_eq_integral hs.aestronglyMeasurable.aemeasurable, hE] at hV

/-- The optimum on length ℓ exceeds 2ℓ by a bounded amount in mean. -/
theorem best_over : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/11 → ∀ m : ℕ, 1 ≤ m*δ →
    ∫ x, max 0 (best (cst δ (path δ x)) 0 m - 2*(m*δ)) ∂gaussLaw ≤ K := by
  have hf := fourth_nonneg
  refine ⟨fourth + 2, by positivity, fun δ hδ hδ' m hm => ?_⟩
  -- bins of b cells, with 1-δ < bδ ≤ 1
  set b := ⌊1/δ⌋₊
  have hb1 : (b:ℝ)*δ ≤ 1 := (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
  have hb2 : 1 - δ < b*δ := by
    have := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (1/δ))
    linarith
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hb2; norm_num at hb2; linarith
    · exact h
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  set k := m/b
  set r := m%b
  have hmk : b*k + r = m := Nat.div_add_mod m b
  have hkm : (k:ℝ)*(b*δ) ≤ m*δ := by
    have : ((b*k:ℕ):ℝ) ≤ m := by exact_mod_cast (by omega)
    push_cast at this
    nlinarith
  have hk : (k:ℝ) ≤ 11/10*(m*δ) := by
    have : (0:ℝ) ≤ k := k.cast_nonneg
    nlinarith
  -- the remainder
  let R (x : ℕ → ℝ) : ℝ := (∑ l ∈ Ico (b*k) m, x l)^2/((m:ℝ) - (b*k:ℕ)) + 1/12
  have hrem (x : ℕ → ℝ) : best (cst δ (path δ x)) (b*k) m ≤ R x := by
    rcases (show b*k ≤ m by omega).eq_or_lt with h | h
    · rw [← h, best_self]
      simp only [R]; rw [← h]; simp
    · refine (best_le_step _ h).trans ?_
      have h1 : (0:ℝ) < (m:ℝ) - (b*k:ℕ) := sub_pos.mpr (by exact_mod_cast h)
      have h2 : wid δ (b*k) m ≤ 1 := by
        have : (m:ℝ) - (b*k:ℕ) ≤ b := by
          have : (m:ℝ) ≤ (b*k:ℕ) + b := by
            exact_mod_cast (by have := Nat.mod_lt m hb; omega)
          linarith
        unfold wid; nlinarith
      have h3 := pow_le_one₀ (n := 3) (wid_pos hδ h).le h2
      rw [stepOf_cst hδ h, path_sub δ x h.le, mul_pow, Real.sq_sqrt hδ.le, wid,
        mul_comm δ, mul_div_mul_right _ _ hδ.ne']
      unfold wid at h3
      simp only [R]; linarith
  -- the bins of b cells
  let Y (x : ℕ → ℝ) : ℝ := ∑ i ∈ range k, (groupSum b x i^2 - 1)
  have hmain (x : ℕ → ℝ) : best (cst δ (path δ x)) 0 (b*k) ≤ Y x + 13/12*k := by
    have h (j : ℕ) : best (cst δ (path δ x)) 0 (b*j) ≤
        ∑ i ∈ range j, (groupSum b x i^2 - 1) + 13/12*j := by
      induction j with
      | zero => simp [best_self]
      | succ j ih =>
        have h1 : b*j < b*(j+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self j) hb
        refine (best_add _ (Nat.zero_le _) h1.le).trans
          ((add_le_add ih (best_le_step _ h1)).trans ?_)
        have hw : wid δ (b*j) (b*(j+1)) = b*δ := by unfold wid; push_cast; ring
        have h3 := pow_le_one₀ (n := 3) (show 0 ≤ b*δ by positivity) hb1
        have h4 : (∑ l ∈ Ico (b*j) (b*(j+1)), x l)^2 = b * groupSum b x j^2 := by
          have : ∑ l ∈ Ico (b*j) (b*(j+1)), x l = ∑ r : Fin b, x (b*j+r) := by
            rw [sum_Ico_eq_sum_range, Fin.sum_univ_eq_sum_range (fun r => x (b*j+r)),
              show b*(j+1) - b*j = b by rw [Nat.mul_succ]; omega]
          rw [this, groupSum, mul_pow, inv_pow, Real.sq_sqrt hbR.le]
          field_simp
        rw [stepOf_cst hδ h1, path_sub δ x h1.le, mul_pow, Real.sq_sqrt hδ.le, hw, h4,
          show δ*(b*groupSum b x j^2)/(b*δ) = groupSum b x j^2 by field_simp, sum_range_succ]
        push_cast
        linarith
    exact h k
  -- the pointwise bound
  have hpt (x : ℕ → ℝ) : max 0 (best (cst δ (path δ x)) 0 m - 2*(m*δ)) ≤
      Y x^2/(3*(m*δ)) + R x := by
    have h1 := best_add (cst δ (path δ x)) (Nat.zero_le (b*k)) (show b*k ≤ m by omega)
    have h2 := hrem x
    have h3 := hmain x
    have hR : 0 ≤ R x := by
      have : (0:ℝ) ≤ (m:ℝ) - (b*k:ℕ) := sub_nonneg.mpr (by exact_mod_cast (by omega))
      positivity
    have h4 : Y x - 3/4*(m*δ) ≤ Y x^2/(3*(m*δ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Y x - 3/2*(m*δ))]
    exact max_le (by positivity) (by linarith)
  have hsq := squares_dev k
  have hg := gaussLaw_group hb
  have iY : Integrable (fun x => Y x^2) gaussLaw := by
    have := hsq.1
    rw [← hg] at this
    exact this.comp_measurable (groupSum_measurable b)
  have mY : Measurable fun g : ℕ → ℝ => (∑ i ∈ range k, (g i^2 - 1))^2 :=
    (Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply i).pow_const 2).sub_const 1).pow_const 2
  have eY : ∫ x, Y x^2 ∂gaussLaw ≤ k*fourth := by
    have h := hsq.2
    rw [← hg, integral_map (groupSum_measurable b).aemeasurable mY.aestronglyMeasurable] at h
    exact h
  have iR : Integrable R gaussLaw :=
    ((gaussLaw_sum_sq_integrable _).div_const _).add (integrable_const _)
  have eR : ∫ x, R x ∂gaussLaw ≤ 1 + 1/12 := by
    rw [integral_add ((gaussLaw_sum_sq_integrable _).div_const _) (integrable_const _),
      integral_div, gaussLaw_sum_sq, Nat.card_Ico, Nat.cast_sub (by omega)]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [div_self_le_one ((m:ℝ) - (b*k:ℕ))]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_left _ _)
    ((iY.div_const _).add iR) (ae_of_all _ hpt)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (iY.div_const _) iR, integral_div]
  have h5 : (∫ x, Y x^2 ∂gaussLaw)/(3*(m*δ)) ≤ fourth := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk hf]
  linarith

end OracleCount.CountGap
