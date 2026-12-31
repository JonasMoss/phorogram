module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # The arcsine is below its series cut at any place

`arcsin_le`: for 0 ≤ x ≤ 1 cut the power series of arcsin after N terms and put the rest of the mass
at 1 on the next power. This gives an upper bound. -/

open Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange

/-- The coefficients of (1-x²)^{-1/2}. -/
def cof : ℕ → ℝ
  | 0 => 1
  | k+1 => cof k * (2*k+1)/(2*k+2)

/-- The coefficients of the arcsine. -/
def ac (k : ℕ) : ℝ := cof k/(2*k+1)

theorem cof_pos (k : ℕ) : 0 < cof k := by
  induction k with
  | zero => simp [cof]
  | succ k ih => unfold cof; positivity

private theorem cof_step (k : ℕ) : (2*k+2) * cof (k+1) = (2*k+1) * cof k := by
  rw [show cof (k+1) = cof k * (2*k+1)/(2*k+2) from rfl]; field_simp

private theorem cof_small (k : ℕ) : 2*k*cof k ≤ 2*k := by
  have : cof k ≤ 1 := by
    induction k with
    | zero => simp [cof]
    | succ k ih =>
      have := cof_step k
      have := cof_pos k
      nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  exact mul_le_of_le_one_right (by positivity) this

theorem ac_pos (k : ℕ) : 0 < ac k := div_pos (cof_pos k) (by positivity)

private def pp (M : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range M, cof k * x^(2*k)
private def dp (M : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range M, cof k * ((2*k:ℕ) * x^(2*k-1))
/-- The arcsine series cut after M terms. -/
def cut (M : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range M, ac k * x^(2*k+1)

private theorem pp_deriv (M : ℕ) (x : ℝ) : HasDerivAt (pp M) (dp M x) x := by
  unfold pp dp
  exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow (2*k) x).const_mul _

private theorem cut_deriv (M : ℕ) (x : ℝ) : HasDerivAt (cut M) (pp M x) x := by
  unfold cut pp
  refine HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pow (2*k+1) x).const_mul _).congr_deriv ?_
  unfold ac
  push_cast
  field_simp

private theorem pp_ode (M : ℕ) (x : ℝ) :
    (1-x^2) * dp M x - x * pp M x = -(2*M*cof M * x^(2*M-1)) := by
  induction M with
  | zero => simp [pp, dp]
  | succ M ih =>
    rw [pp, dp, Finset.sum_range_succ, Finset.sum_range_succ, ← pp, ← dp]
    have h1 := cof_step M
    have h2 : (2*M:ℝ) * (x^2 * x^(2*M-1)) = 2*M * x^(2*M+1) := by
      rcases Nat.eq_zero_or_pos M with rfl | h
      · simp
      · rw [← pow_add, show 2+(2*M-1) = 2*M+1 by omega]
    rw [show 2*(M+1)-1 = 2*M+1 by omega]
    push_cast
    have h3 : x*x^(2*M) = x^(2*M+1) := by ring
    linear_combination ih - cof M * h2 - cof M * h3 + x^(2*M+1) * h1

private theorem root_deriv (M : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (fun x => √(1-x^2) * pp M x) (-(2*M*cof M * x^(2*M-1))/√(1-x^2)) x := by
  have h0 : 0 < 1-x^2 := by nlinarith [hx.1, hx.2]
  have h1 : HasDerivAt (fun x : ℝ => 1-x^2) (-(2*x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  refine ((h1.sqrt h0.ne').mul (pp_deriv M x)).congr_deriv ?_
  rw [← pp_ode]
  have hs := Real.sqrt_pos.2 h0
  have h2 := Real.mul_self_sqrt h0.le
  field_simp
  linear_combination dp M x * h2

private theorem gap_deriv (M : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (fun x => arcsin x - cut M x) (1/√(1-x^2) - pp M x) x :=
  (hasDerivAt_arcsin (by linarith [hx.1]) hx.2.ne).sub (cut_deriv M x)

/-- Both bounds for the derivative of the remainder. -/
private theorem gap_slope (M : ℕ) {r x : ℝ} (hr : r < 1) (hx : x ∈ Icc 0 r) :
    0 ≤ 1/√(1-x^2) - pp M x ∧ 1/√(1-x^2) - pp M x ≤ r^(2*M)/(1-r^2) := by
  have hr0 := hx.1.trans hx.2
  have sub : Icc 0 r ⊆ Ico (0:ℝ) 1 := Icc_subset_Ico_right hr
  have hR : 0 < 1-r^2 := by nlinarith
  have hsR := Real.sqrt_pos.2 hR
  have hX : 0 < 1-x^2 := by nlinarith [hx.1, hx.2]
  have hsX := Real.sqrt_pos.2 hX
  have hle : √(1-r^2) ≤ √(1-x^2) := Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
  have base : √(1-(0:ℝ)^2) * pp M 0 ≤ 1 ∧ 1 ≤ √(1-(0:ℝ)^2) * pp M 0 + 0^(2*M)/√(1-r^2) ∨ M = 0 := by
    rcases M with _ | M
    · right; rfl
    · left
      have : pp (M+1) 0 = 1 := by
        unfold pp; rw [Finset.sum_range_succ']; simp [cof]
      rw [this]; simp
  rcases base with ⟨b1, b2⟩ | rfl
  · have up : √(1-x^2) * pp M x ≤ √(1-(0:ℝ)^2) * pp M 0 := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
        (fun y hy => (root_deriv M (sub hy)).continuousAt.continuousWithinAt)
        (fun y hy => (root_deriv M (sub (interior_subset hy))).differentiableAt.differentiableWithinAt)
        (fun y hy => ?_) (left_mem_Icc.2 hr0) hx hx.1
      have hy' := interior_subset hy
      rw [(root_deriv M (sub hy')).deriv]
      refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ?_) (Real.sqrt_nonneg _)
      have := cof_pos M; have := hy'.1; positivity
    have lo : √(1-(0:ℝ)^2) * pp M 0 + 0^(2*M)/√(1-r^2) ≤ √(1-x^2) * pp M x + x^(2*M)/√(1-r^2) := by
      have hd (y) (hy : y ∈ Icc 0 r) := (root_deriv M (sub hy)).fun_add
        ((hasDerivAt_pow (2*M) y).div_const √(1-r^2))
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        (f := fun x => √(1-x^2) * pp M x + x^(2*M)/√(1-r^2))
        (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => ?_) (left_mem_Icc.2 hr0) hx hx.1
      have hy' := interior_subset hy
      rw [(hd y hy').deriv, neg_div, neg_add_eq_sub, sub_nonneg]
      have h1 : √(1-r^2) ≤ √(1-y^2) := Real.sqrt_le_sqrt (by nlinarith [hy'.1, hy'.2])
      have h2 := pow_nonneg hy'.1 (2*M-1)
      push_cast
      have := cof_small M
      gcongr
    have h1 : √(1-x^2) * pp M x ≤ 1 := up.trans b1
    have h2 : 1 ≤ √(1-x^2) * pp M x + x^(2*M)/√(1-r^2) := b2.trans lo
    constructor
    · rw [sub_nonneg, le_div_iff₀ hsX]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hsX]
      have h3 : x^(2*M)/√(1-r^2) ≤ r^(2*M)/(1-r^2) * √(1-x^2) := by
        calc x^(2*M)/√(1-r^2) ≤ r^(2*M)/√(1-r^2) := by
              have := pow_le_pow_left₀ hx.1 hx.2 (2*M); gcongr
          _ = r^(2*M)/(1-r^2) * √(1-r^2) := by
              nth_rewrite 2 [← Real.mul_self_sqrt hR.le]; field_simp
          _ ≤ _ := by gcongr
      linarith
  · constructor
    · simp only [pp, Finset.range_zero, Finset.sum_empty, sub_zero]; positivity
    · simp only [pp, Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, pow_zero]
      refine one_div_le_one_div_of_le hR ?_
      refine le_trans ?_ hle
      rw [Real.le_sqrt' hR]
      nlinarith [sq_nonneg r]

theorem cut_le (M : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) : cut M x ≤ arcsin x := by
  have sub : Icc 0 x ⊆ Ico (0:ℝ) 1 := Icc_subset_Ico_right h1
  have := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (f := fun x => arcsin x - cut M x)
    (fun y hy => (gap_deriv M (sub hy)).continuousAt.continuousWithinAt)
    (fun y hy => (gap_deriv M (sub (interior_subset hy))).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [(gap_deriv M (sub (interior_subset hy))).deriv]
      exact (gap_slope M h1 (interior_subset hy)).1) (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx
  simp [cut] at this
  exact this

theorem cut_tendsto {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    Tendsto (fun M => cut M x) atTop (𝓝 (arcsin x)) := by
  have sub : Icc 0 x ⊆ Ico (0:ℝ) 1 := Icc_subset_Ico_right h1
  have hb (M : ℕ) : arcsin x - x^(2*M)/(1-x^2) * x ≤ cut M x := by
    have hd (y) (hy : y ∈ Icc 0 x) := (gap_deriv M (sub hy)).sub
      ((hasDerivAt_id y).const_mul (x^(2*M)/(1-x^2)))
    have := antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      (f := fun y => arcsin y - cut M y - x^(2*M)/(1-x^2) * y)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have := (hd y (interior_subset hy)).deriv
        simp only [id, mul_one] at this
        refine this.trans_le ?_
        exact sub_nonpos.2 (gap_slope M h1 (interior_subset hy)).2)
      (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx
    simp [cut] at this
    unfold cut; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hb fun M => cut_le M hx h1
  have h2 : Tendsto (fun M : ℕ => x^(2*M)) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg x) (by nlinarith : x^2 < 1)
    simpa [pow_mul] using this
  simpa using ((h2.div_const (1-x^2)).mul_const x).const_sub (arcsin x)

private theorem cut_one (M : ℕ) : cut M 1 ≤ π/2 := by
  have hc : Continuous (cut M) := by unfold cut; fun_prop
  refine le_of_tendsto (hc.continuousWithinAt (s := Iio 1) (x := 1)) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  exact (cut_le M hx.1.le hx.2).trans (arcsin_le_pi_div_two x)

/-- **The arcsine is at most its series cut after N terms, with the rest of the mass on x^{2N+1}.** -/
theorem arcsin_le (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    arcsin x ≤ cut N x + (π/2 - ∑ k ∈ Finset.range N, ac k) * x^(2*N+1) := by
  rcases h1.eq_or_lt with rfl | h1
  · simp [cut]
  refine le_of_tendsto (cut_tendsto hx h1) ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  have h2 := cut_one M
  simp only [cut, one_pow, mul_one] at h2 ⊢
  rw [← Finset.sum_range_add_sum_Ico _ hM] at h2 ⊢
  gcongr
  calc _ ≤ ∑ k ∈ Finset.Ico N M, ac k * x^(2*N+1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have := (ac_pos k).le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx h1.le
          (by have := (Finset.mem_Ico.1 hk).1; omega)) this
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end OracleCount.BrownianRange
