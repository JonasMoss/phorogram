module

public import BrownianRange.Smooth
import Mathlib.Tactic

/-! # The covariances of the two smoothers -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)

variable {b s t T : ℝ}

theorem fwd_L2 (b : ℝ) (ht : 0 ≤ t) : MemLp (fun W : Path => fwd b W t) 2 wiener :=
  (eval_L2 ht).sub (weight_L2 (f := fun r => b * exp (b*(r-t))) (by fun_prop) le_rfl ht)

theorem bwd_L2 (b : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) :
    MemLp (fun W : Path => bwd b T W t) 2 wiener :=
  (((eval_L2 (ht.trans htT)).const_mul _).sub (eval_L2 ht)).add
    (weight_L2 (f := fun r => b * exp (b*(t-r))) (by fun_prop) ht htT)

theorem fwd_mul (b : ℝ) (ht : 0 ≤ t) {Z : Path → ℝ} (hZ : MemLp Z 2 wiener) :
    ∫ W : Path, fwd b W t * Z W ∂wiener = (∫ W : Path, W t * Z W ∂wiener) -
      ∫ r in (0:ℝ)..t, b * exp (b*(r-t)) * ∫ W : Path, W r * Z W ∂wiener := by
  have hf : Continuous fun r => b * exp (b*(r-t)) := by fun_prop
  have h1 : Integrable (fun W : Path => W t * Z W) wiener := (eval_L2 ht).integrable_mul hZ
  have h2 : Integrable (fun W : Path => (∫ r in (0:ℝ)..t, b * exp (b*(r-t)) * W r) * Z W) wiener :=
    (weight_L2 hf le_rfl ht).integrable_mul hZ
  rw [← weight_mul hf le_rfl ht hZ, ← integral_sub h1 h2]
  simp only [fwd, sub_mul]

theorem bwd_mul (b : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) {Z : Path → ℝ} (hZ : MemLp Z 2 wiener) :
    ∫ W : Path, bwd b T W t * Z W ∂wiener = exp (b*(t-T)) * (∫ W : Path, W T * Z W ∂wiener) -
      (∫ W : Path, W t * Z W ∂wiener) +
      ∫ r in t..T, b * exp (b*(t-r)) * ∫ W : Path, W r * Z W ∂wiener := by
  have hf : Continuous fun r => b * exp (b*(t-r)) := by fun_prop
  have h1 : Integrable (fun W : Path => W t * Z W) wiener := (eval_L2 ht).integrable_mul hZ
  have h0 : Integrable (fun W : Path => W T * Z W) wiener :=
    (eval_L2 (ht.trans htT)).integrable_mul hZ
  have h3 : Integrable (fun W : Path => exp (b*(t-T)) * (W T * Z W)) wiener := h0.const_mul _
  have h4 : Integrable (fun W : Path => exp (b*(t-T)) * (W T * Z W) - W t * Z W) wiener := h3.sub h1
  have h2 : Integrable (fun W : Path => (∫ r in t..T, b * exp (b*(t-r)) * W r) * Z W) wiener :=
    (weight_L2 hf ht htT).integrable_mul hZ
  rw [← weight_mul hf ht htT hZ, ← integral_const_mul, ← integral_sub h3 h1, ← integral_add h4 h2]
  simp only [bwd, sub_mul, add_mul, mul_assoc]

private theorem ftc {F f : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c) (hf : Continuous f)
    {g : ℝ → ℝ} (hg : ∀ x ∈ Icc a c, g x = f x) (h : ∀ x, HasDerivAt F (f x) x) :
    ∫ x in a..c, g x = F c - F a := by
  rw [intervalIntegral.integral_congr (g := f) (by rwa [uIcc_of_le hac])]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hf.intervalIntegrable _ _)

private theorem expd (b c x : ℝ) : HasDerivAt (fun x => exp (b*(x-c))) (b * exp (b*(x-c))) x := by
  have := (((hasDerivAt_id x).sub_const c).const_mul b).exp
  simpa [mul_comm] using this

private theorem expd' (b c x : ℝ) :
    HasDerivAt (fun x => exp (b*(c-x))) (-(b * exp (b*(c-x)))) x := by
  have := (((hasDerivAt_id x).const_sub c).const_mul b).exp
  simpa [mul_comm] using this

private theorem ii {f : ℝ → ℝ} (hf : Continuous f) (a c : ℝ) : IntervalIntegrable f volume a c :=
  hf.intervalIntegrable _ _

/-- Past times. -/
theorem fwd_eval (hb : b ≠ 0) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ W : Path, fwd b W t * W s ∂wiener = (exp (b*(s-t)) - exp (b*(0-t)))/b := by
  have ht := hs.trans hst
  rw [fwd_mul b ht (eval_L2 hs), eval_cov ht hs, min_eq_right hst]
  have h1 : ∫ r in (0:ℝ)..s, b * exp (b*(r-t)) * ∫ W : Path, W r * W s ∂wiener =
      exp (b*(s-t))*(s-1/b) - exp (b*(0-t))*(0-1/b) := by
    refine ftc (F := fun r => exp (b*(r-t))*(r-1/b)) (f := fun r => b * exp (b*(r-t)) * r) hs
      (by fun_prop) (fun r hr => by rw [eval_cov hr.1 hs, min_eq_left hr.2]) fun r => ?_
    refine ((expd b t r).mul ((hasDerivAt_id r).sub_const (1/b))).congr_deriv ?_
    simp only [id]; field_simp; ring
  have h2 : ∫ r in s..t, b * exp (b*(r-t)) * ∫ W : Path, W r * W s ∂wiener =
      exp (b*(t-t))*s - exp (b*(s-t))*s :=
    ftc (F := fun r => exp (b*(r-t))*s) (f := fun r => b * exp (b*(r-t)) * s) hst
      (by fun_prop) (fun r hr => by rw [eval_cov (hs.trans hr.1) hs, min_eq_right hr.1])
      fun r => (expd b t r).mul_const s
  have hi : ∀ a c, 0 ≤ a → a ≤ c → IntervalIntegrable
      (fun r => b * exp (b*(r-t)) * ∫ W : Path, W r * W s ∂wiener) volume a c := by
    intro a c ha hac
    refine (ii (f := fun r => b * exp (b*(r-t)) * min r s) (by fun_prop) a c).congr ?_
    intro r hr
    rw [uIoc_of_le hac] at hr
    simp only [eval_cov (ha.trans hr.1.le) hs]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s le_rfl hs) (hi s t hs hst), h1, h2]
  simp only [sub_self, mul_zero, exp_zero]
  field_simp; ring

/-- F_s and F_t. -/
theorem fwd_fwd (hb : b ≠ 0) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ W : Path, fwd b W s * fwd b W t ∂wiener =
      exp (b*(s-t)) * (1 - exp (-(2*b*s)))/(2*b) := by
  have ht := hs.trans hst
  have hz (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ t) : ∫ W : Path, W r * fwd b W t ∂wiener =
      (exp (b*(r-t)) - exp (b*(0-t)))/b := by
    simp only [mul_comm (_ : ℝ) (fwd _ _ _)]
    exact fwd_eval hb h0 h1
  rw [fwd_mul b hs (fwd_L2 b ht), hz s hs hst]
  have h1 := ftc (F := fun r => exp (b*(r-t))*exp (b*(r-s))/(2*b) - exp (b*(r-s))*exp (b*(0-t))/b)
    (f := fun r => b * exp (b*(r-s)) * ((exp (b*(r-t)) - exp (b*(0-t)))/b))
    (g := fun r => b * exp (b*(r-s)) * ∫ W : Path, W r * fwd b W t ∂wiener) hs (by fun_prop)
    (fun r hr => by rw [hz r hr.1 (hr.2.trans hst)]) fun r => by
      refine ((((expd b t r).mul (expd b s r)).div_const _).sub
        (((expd b s r).mul_const _).div_const _)).congr_deriv ?_
      field_simp; ring
  rw [h1]
  have e1 : exp (-(2*b*s)) * exp (b*(s-t)) = exp (b*(0-t)) * exp (b*(0-s)) := by
    rw [← exp_add, ← exp_add]; ring_nf
  have e3 : exp (b*(s-s)) = 1 := by simp
  rw [e3]
  generalize exp (-(2*b*s)) = E at e1 ⊢
  field_simp
  linear_combination e1

/-- G_t does not see the past. -/
theorem bwd_past (b : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ∫ W : Path, bwd b T W t * W s ∂wiener = 0 := by
  have ht := hs.trans hst
  rw [bwd_mul b ht htT (eval_L2 hs), eval_cov (ht.trans htT) hs, eval_cov ht hs,
    min_eq_right hst, min_eq_right (hst.trans htT)]
  rw [ftc (F := fun r => -(exp (b*(t-r))*s)) (f := fun r => b * exp (b*(t-r)) * s) htT
      (by fun_prop) (fun r hr => by rw [eval_cov (ht.trans hr.1) hs, min_eq_right (hst.trans hr.1)])
      fun r => by
        refine ((expd' b t r).mul_const s).neg.congr_deriv ?_
        ring]
  simp only [sub_self, mul_zero, exp_zero]
  ring

/-- Later times. -/
theorem bwd_eval (hb : b ≠ 0) (ht : 0 ≤ t) (hts : t ≤ s) (hsT : s ≤ T) :
    ∫ W : Path, bwd b T W t * W s ∂wiener = (1 - exp (b*(t-s)))/b := by
  have hs := ht.trans hts
  rw [bwd_mul b ht (hts.trans hsT) (eval_L2 hs), eval_cov (hs.trans hsT) hs, eval_cov ht hs,
    min_eq_left hts, min_eq_right hsT]
  have h1 : ∫ r in t..s, b * exp (b*(t-r)) * ∫ W : Path, W r * W s ∂wiener =
      -(exp (b*(t-s))*(s+1/b)) - -(exp (b*(t-t))*(t+1/b)) := by
    refine ftc (F := fun r => -(exp (b*(t-r))*(r+1/b))) (f := fun r => b * exp (b*(t-r)) * r) hts
      (by fun_prop) (fun r hr => by rw [eval_cov (ht.trans hr.1) hs, min_eq_left hr.2]) fun r => ?_
    refine ((expd' b t r).mul ((hasDerivAt_id r).add_const (1/b))).neg.congr_deriv ?_
    simp only [id]; field_simp; ring
  have h2 : ∫ r in s..T, b * exp (b*(t-r)) * ∫ W : Path, W r * W s ∂wiener =
      -(exp (b*(t-T))*s) - -(exp (b*(t-s))*s) :=
    ftc (F := fun r => -(exp (b*(t-r))*s)) (f := fun r => b * exp (b*(t-r)) * s) hsT
      (by fun_prop) (fun r hr => by rw [eval_cov (hs.trans hr.1) hs, min_eq_right hr.1])
      fun r => by
        refine ((expd' b t r).mul_const s).neg.congr_deriv ?_
        ring
  have hi : ∀ a c, 0 ≤ a → a ≤ c → IntervalIntegrable
      (fun r => b * exp (b*(t-r)) * ∫ W : Path, W r * W s ∂wiener) volume a c := by
    intro a c ha hac
    refine (ii (f := fun r => b * exp (b*(t-r)) * min r s) (by fun_prop) a c).congr ?_
    intro r hr
    rw [uIoc_of_le hac] at hr
    simp only [eval_cov (ha.trans hr.1.le) hs]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi t s ht hts) (hi s T hs hsT), h1, h2]
  simp only [sub_self, mul_zero, exp_zero]
  field_simp; ring

/-- G_s and G_t. -/
theorem bwd_bwd (hb : b ≠ 0) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ∫ W : Path, bwd b T W t * bwd b T W s ∂wiener =
      exp (b*(s-t)) * (1 - exp (-(2*b*(T-t))))/(2*b) := by
  have ht := hs.trans hst
  have hz (r : ℝ) (h0 : s ≤ r) (h1 : r ≤ T) : ∫ W : Path, W r * bwd b T W s ∂wiener =
      (1 - exp (b*(s-r)))/b := by
    simp only [mul_comm (_ : ℝ) (bwd _ _ _ _)]
    exact bwd_eval hb hs h0 h1
  rw [bwd_mul b ht htT (bwd_L2 b hs (hst.trans htT)), hz t hst htT, hz T (hst.trans htT) le_rfl]
  have h1 := ftc (F := fun r => exp (b*(t-r))*exp (b*(s-r))/(2*b) - exp (b*(t-r))/b)
    (f := fun r => b * exp (b*(t-r)) * ((1 - exp (b*(s-r)))/b))
    (g := fun r => b * exp (b*(t-r)) * ∫ W : Path, W r * bwd b T W s ∂wiener) htT (by fun_prop)
    (fun r hr => by rw [hz r (hst.trans hr.1) hr.2]) fun r => by
      refine ((((expd' b t r).mul (expd' b s r)).div_const _).sub
        ((expd' b t r).div_const _)).congr_deriv ?_
      field_simp; ring
  rw [h1]
  have e1 : exp (-(2*b*(T-t))) * exp (b*(s-t)) = exp (b*(t-T)) * exp (b*(s-T)) := by
    rw [← exp_add, ← exp_add]; ring_nf
  have e3 : exp (b*(t-t)) = 1 := by simp
  rw [e3]
  generalize exp (-(2*b*(T-t))) = E at e1 ⊢
  field_simp
  linear_combination e1

/-- F_s and G_t for s ≤ t. -/
theorem fwd_bwd (b : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ∫ W : Path, fwd b W s * bwd b T W t ∂wiener = 0 := by
  have ht := hs.trans hst
  have hz (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ t) : ∫ W : Path, W r * bwd b T W t ∂wiener = 0 := by
    simp only [mul_comm (_ : ℝ) (bwd _ _ _ _)]
    exact bwd_past b h0 h1 htT
  rw [fwd_mul b hs (bwd_L2 b ht htT), hz s hs hst,
    ftc (F := fun _ => 0) (f := fun _ => 0) hs (by fun_prop)
      (fun r hr => by rw [hz r hr.1 (hr.2.trans hst), mul_zero]) fun r => hasDerivAt_const r 0]
  simp

/-- F_t and G_s for s ≤ t. -/
theorem bwd_fwd (hb : b ≠ 0) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ∫ W : Path, fwd b W t * bwd b T W s ∂wiener = (t-s) * exp (b*(s-t)) := by
  have ht := hs.trans hst
  have hz (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ s) : ∫ W : Path, W r * bwd b T W s ∂wiener = 0 := by
    simp only [mul_comm (_ : ℝ) (bwd _ _ _ _)]
    exact bwd_past b h0 h1 (hst.trans htT)
  have hz' (r : ℝ) (h0 : s ≤ r) (h1 : r ≤ T) : ∫ W : Path, W r * bwd b T W s ∂wiener =
      (1 - exp (b*(s-r)))/b := by
    simp only [mul_comm (_ : ℝ) (bwd _ _ _ _)]
    exact bwd_eval hb hs h0 h1
  rw [fwd_mul b ht (bwd_L2 b hs (hst.trans htT)), hz' t hst htT]
  have h1 : ∫ r in (0:ℝ)..s, b * exp (b*(r-t)) * ∫ W : Path, W r * bwd b T W s ∂wiener = 0 - 0 :=
    ftc (F := fun _ => 0) (f := fun _ => 0) hs (by fun_prop)
      (fun r hr => by rw [hz r hr.1 hr.2, mul_zero]) fun r => hasDerivAt_const r 0
  have ee (r : ℝ) : exp (b*(r-t)) * exp (b*(s-r)) = exp (b*(s-t)) := by
    rw [← exp_add]; ring_nf
  have h2 := ftc (F := fun r => exp (b*(r-t))/b - exp (b*(s-t))*r)
    (f := fun r => exp (b*(r-t)) - exp (b*(s-t))) hst (by fun_prop)
    (fun r hr => show b * exp (b*(r-t)) * ∫ W : Path, W r * bwd b T W s ∂wiener = _ by
      rw [hz' r hr.1 (hr.2.trans htT), ← ee r]; field_simp) fun r => by
      refine (((expd b t r).div_const _).sub ((hasDerivAt_id r).const_mul _)).congr_deriv ?_
      field_simp
  have hi1 : IntervalIntegrable (fun r => b * exp (b*(r-t)) * ∫ W : Path, W r * bwd b T W s ∂wiener)
      volume 0 s := (ii (f := fun _ => 0) (by fun_prop) 0 s).congr fun r hr => by
    rw [uIoc_of_le hs] at hr
    simp only [hz r hr.1.le hr.2, mul_zero]
  have hi2 : IntervalIntegrable (fun r => b * exp (b*(r-t)) * ∫ W : Path, W r * bwd b T W s ∂wiener)
      volume s t := (ii (f := fun r => b * exp (b*(r-t)) * ((1 - exp (b*(s-r)))/b))
        (by fun_prop) s t).congr fun r hr => by
    rw [uIoc_of_le hst] at hr
    simp only [hz' r hr.1.le (hr.2.trans htT)]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2]
  have e3 : exp (b*(t-t)) = 1 := by simp
  rw [e3]
  field_simp; ring

end OracleCount.BrownianRange
