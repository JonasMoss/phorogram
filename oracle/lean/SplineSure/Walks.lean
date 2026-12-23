module

public import SplineSure.Maximal
public import GeneralPilot.LossExpand
import Mathlib.Tactic

/-! # Two walks: sums of one variable and sums over pairs

n times the deviation of a sample mean, and the sum of a degenerate kernel over the ordered pairs,
are walks. Doob's inequality bounds both for all n ≤ N at once. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SplineSure
open AlmostSure GeneralPilot

variable {P : Measure ℝ} [IsProbabilityMeasure P] {h : ℝ → ℝ} {W : ℝ → ℝ → ℝ}

/-- The centered sum of h. -/
def sumWalk (P : Measure ℝ) (h : ℝ → ℝ) (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  ∑ i, (h (X i) - ∫ t, h t ∂P)

/-- The sum of W over the ordered pairs. -/
def pairWalk (W : ℝ → ℝ → ℝ) (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, W (X p.1) (X p.2)

omit [IsProbabilityMeasure P] in
theorem sumWalk_eq {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ) :
    sumWalk P h n X = n * devMean P h X := by
  have : (n:ℝ) ≠ 0 := by positivity
  rw [sumWalk, devMean, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem pairWalk_eq {n : ℕ} (hn : 2 ≤ n) (X : Fin n → ℝ) :
    pairWalk W n X = (n:ℝ) * (n-1) * pairMean W X := by
  have h1 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have : (n:ℝ) * (n-1) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  rw [pairWalk, pairMean, mul_div_cancel₀ _ this]

theorem sumWalk_walk (hm : Measurable h) (hh : MemLp h 2 P) : Walk P (sumWalk P h) where
  meas n := Finset.measurable_fun_sum _ fun i _ =>
    (hm.comp (measurable_pi_apply i)).sub_const _
  sq n := memLp_finsetSum _ fun i _ => (hh.comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => P) i)).sub (memLp_const _)
  step n := ae_of_all _ fun X => by
    have e (x : ℝ) : sumWalk P h (n+1) (app X x) = sumWalk P h n X + (h x - ∫ t, h t ∂P) := by
      simp only [sumWalk, Fin.sum_univ_castSucc, app_castSucc, app_last]
    have hi := hh.integrable one_le_two
    simp only [e]
    have hi' : Integrable (fun x => h x - ∫ t, h t ∂P) P := hi.sub (integrable_const _)
    rw [integral_add (integrable_const _) hi', integral_sub hi (integrable_const _)]
    simp

/-- The pairs with the last index. -/
theorem pairWalk_app {n : ℕ} (X : Fin n → ℝ) (x : ℝ) : pairWalk W (n+1) (app X x) =
    pairWalk W n X + ∑ i, W (X i) x + ∑ i, W x (X i) := by
  have h1 := GeneralPilot.sum_pairs fun i j => W (app X x i) (app X x j)
  have h2 := GeneralPilot.sum_pairs fun i j => W (X i) (X j)
  simp only [Fin.sum_univ_castSucc, app_castSucc, app_last, Finset.sum_add_distrib] at h1
  simp only [pairWalk]
  linarith

theorem pairWalk_walk (hm : Measurable (Function.uncurry W))
    (hW : MemLp (Function.uncurry W) 2 (P.prod P))
    (h1 : ∀ᵐ y ∂P, ∫ x, W x y ∂P = 0) (h2 : ∀ᵐ x ∂P, ∫ y, W x y ∂P = 0) :
    Walk P (pairWalk W) where
  meas n := Finset.measurable_fun_sum _ fun p _ =>
    hm.comp (g := Function.uncurry W) (f := fun X : Fin n → ℝ => (X p.1, X p.2))
      ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))
  sq n := memLp_finsetSum _ fun p hp => pair_memLp hW (Finset.mem_offDiag.mp hp).2.2
  step n := by
    have hi := hW.integrable one_le_two
    filter_upwards [KerData.sample_ae h1, KerData.sample_ae h2,
      KerData.sample_ae hi.prod_right_ae, KerData.sample_ae hi.prod_left_ae] with X k1 k2 k3 k4
    have i1 := integrable_finsetSum Finset.univ fun i _ => k3 i
    have i2 := integrable_finsetSum Finset.univ fun i _ => k4 i
    simp only [Function.uncurry_apply_pair] at i1 i2 k3 k4
    simp only [pairWalk_app]
    rw [integral_add₃ (integrable_const _) i1 i2,
      integral_finsetSum _ fun i _ => k3 i, integral_finsetSum _ fun i _ => k4 i]
    simp [k1, k2]

/-- All centered sums up to N at once. -/
theorem sumWalk_max (hm : Measurable h) (hh : MemLp h 2 P) {N : ℕ} (hN : 0 < N) {l : ℝ}
    (hl : 0 < l) : (Measure.infinitePi fun _ : ℕ => P).real
      {ω | ∃ n ≤ N, l ≤ |sumWalk P h n (first n ω)|} ≤ N * (∫ t, h t ^ 2 ∂P) / l ^ 2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  refine ((sumWalk_walk hm hh).max_le N hl).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg l))
  simp only [sumWalk_eq hN, mul_pow, integral_const_mul]
  have := (devMean_sq_le hN hh).2
  rw [le_div_iff₀ hN'] at this
  nlinarith

/-- All pair sums up to N at once. -/
theorem pairWalk_max (hm : Measurable (Function.uncurry W))
    (hW : MemLp (Function.uncurry W) 2 (P.prod P))
    (h1 : ∀ᵐ y ∂P, ∫ x, W x y ∂P = 0) (h2 : ∀ᵐ x ∂P, ∫ y, W x y ∂P = 0) {N : ℕ} (hN : 2 ≤ N)
    {l : ℝ} (hl : 0 < l) : (Measure.infinitePi fun _ : ℕ => P).real
      {ω | ∃ n ≤ N, l ≤ |pairWalk W n (first n ω)|} ≤
        2 * (N:ℝ)^2 * (∫ z, W z.1 z.2 ^ 2 ∂(P.prod P)) / l ^ 2 := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  refine ((pairWalk_walk hm hW h1 h2).max_le N hl).trans
    (div_le_div_of_nonneg_right ?_ (sq_nonneg l))
  simp only [pairWalk_eq hN, mul_pow, integral_const_mul]
  have h3 := (pairMean_sq_le hN hW h1 h2).2
  have hV : 0 ≤ ∫ z, W z.1 z.2 ^ 2 ∂(P.prod P) := integral_nonneg fun _ => sq_nonneg _
  have h4 : 0 < (N:ℝ) * (N-1) := mul_pos (by linarith) (by linarith)
  rw [le_div_iff₀ h4] at h3
  set I := ∫ X : Fin N → ℝ, pairMean W X ^ 2 ∂(Measure.pi fun _ => P)
  set V := ∫ z, W z.1 z.2 ^ 2 ∂(P.prod P)
  calc (N:ℝ)^2 * ((N:ℝ)-1)^2 * I = (N * (N-1)) * (I * (N * (N-1))) := by ring
    _ ≤ (N * (N-1)) * (2 * V) := mul_le_mul_of_nonneg_left h3 h4.le
    _ ≤ _ := by nlinarith

end OracleCount.SplineSure
