module

public import BrownianRange.Resid
import Mathlib.Tactic

/-! # The residual keeps one sign on an interval with small probability -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)

variable {b s t T : ℝ}

/-- The path minus its smoothed version. -/
def resid (b T : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ := (fwd b w t - bwd b T w t)/2

theorem resid_lin (b : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) : Lin fun W : Path => resid b T W t := by
  have h1 := Lin.eval ht
  have h2 := Lin.eval (ht.trans htT)
  have h3 := Lin.weight (f := fun r => b * exp (b*(r-t))) (by fun_prop) le_rfl ht
  have h4 := Lin.weight (f := fun r => b * exp (b*(t-r))) (by fun_prop) ht htT
  have h := (h1.add ((h3.add h4).mul (-1/2))).add (h2.mul (-exp (b*(t-T))/2))
  convert h using 2
  unfold resid fwd bwd; ring

/-- Four times b times the variance. -/
def vr (b T s : ℝ) : ℝ := 1 - (exp (-(2*b*s)) + exp (-(2*b*(T-s))))/2

theorem resid_cov (hb : 0 < b) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ∫ W : Path, resid b T W s * resid b T W t ∂wiener =
      exp (b*(s-t)) * (1 - b*(t-s) - (exp (-(2*b*s)) + exp (-(2*b*(T-t))))/2)/(4*b) := by
  have f1 := fwd_L2 b hs
  have f2 := fwd_L2 b (hs.trans hst)
  have g1 := bwd_L2 b hs (hst.trans htT)
  have g2 := bwd_L2 b (hs.trans hst) htT
  have i1 : Integrable (fun W : Path => fwd b W s * fwd b W t) wiener := f1.integrable_mul f2
  have i2 : Integrable (fun W : Path => fwd b W s * bwd b T W t) wiener := f1.integrable_mul g2
  have i3 : Integrable (fun W : Path => fwd b W t * bwd b T W s) wiener := f2.integrable_mul g1
  have i4 : Integrable (fun W : Path => bwd b T W t * bwd b T W s) wiener := g2.integrable_mul g1
  have e (W : Path) : resid b T W s * resid b T W t = 1/4 * (fwd b W s * fwd b W t -
      fwd b W s * bwd b T W t - fwd b W t * bwd b T W s + bwd b T W t * bwd b T W s) := by
    unfold resid; ring
  simp only [e]
  have i5 : Integrable (fun W : Path => fwd b W s * fwd b W t - fwd b W s * bwd b T W t) wiener :=
    i1.sub i2
  have i6 : Integrable (fun W : Path => fwd b W s * fwd b W t - fwd b W s * bwd b T W t -
    fwd b W t * bwd b T W s) wiener := i5.sub i3
  rw [integral_const_mul, integral_add i6 i4, integral_sub i5 i3, integral_sub i1 i2,
    fwd_fwd hb.ne' hs hst, fwd_bwd b hs hst htT, bwd_fwd hb.ne' hs hst htT, bwd_bwd hb.ne' hs hst htT]
  field_simp; ring

theorem resid_var (hb : 0 < b) (hs : 0 ≤ s) (hsT : s ≤ T) :
    ∫ W : Path, resid b T W s * resid b T W s ∂wiener = vr b T s/(4*b) := by
  rw [resid_cov hb hs le_rfl hsT]; simp [vr]

theorem vr_pos (hb : 0 < b) (hs : 0 < s) (hsT : s < T) : 0 < vr b T s := by
  have h1 : exp (-(2*b*s)) < 1 := exp_lt_one_iff.2 (by have := mul_pos hb hs; linarith)
  have h2 : exp (-(2*b*(T-s))) < 1 := exp_lt_one_iff.2 (by have := mul_pos hb (sub_pos.2 hsT); linarith)
  unfold vr; linarith

/-- The correlation is at most e^{-2b(t-s)}. -/
theorem resid_corr (hb : 0 < b) (hs : 0 < s) (hst : s ≤ t) (htT : t < T) :
    ∫ W : Path, resid b T W s * resid b T W t ∂wiener ≤
      exp (-(2*b*(t-s))) * (√(vr b T s) * √(vr b T t))/(4*b) := by
  rw [resid_cov hb hs.le hst htT.le]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  set m := 1 - (exp (-(2*b*s)) + exp (-(2*b*(T-t))))/2 with hm
  have h1 : exp (-(2*b*s)) ≤ 1 := exp_le_one_iff.2 (by have := mul_pos hb hs; linarith)
  have h2 : exp (-(2*b*(T-t))) ≤ 1 :=
    exp_le_one_iff.2 (by have := mul_pos hb (sub_pos.2 htT); linarith)
  have hm0 : 0 ≤ m := by rw [hm]; linarith
  have hz := mul_nonneg hb.le (sub_nonneg.2 hst)
  have a1 : m ≤ vr b T s := by
    have : exp (-(2*b*(T-s))) ≤ exp (-(2*b*(T-t))) := exp_le_exp.2 (by linarith)
    unfold vr; linarith
  have a2 : m ≤ vr b T t := by
    have : exp (-(2*b*t)) ≤ exp (-(2*b*s)) := exp_le_exp.2 (by linarith)
    unfold vr; linarith
  have h3 : m ≤ √(vr b T s) * √(vr b T t) := by
    calc m = √m * √m := (Real.mul_self_sqrt hm0).symm
      _ ≤ _ := by gcongr
  have h4 : 1 - b*(t-s) ≤ exp (b*(s-t)) := by
    have := add_one_le_exp (b*(s-t)); linarith
  have h5 : exp (-(2*b*(t-s))) = exp (b*(s-t)) * exp (b*(s-t)) := by
    rw [← exp_add]; congr 1; ring
  have h6 := exp_pos (b*(s-t))
  have h7 : 1 - b*(t-s) - (exp (-(2*b*s)) + exp (-(2*b*(T-t))))/2 ≤ exp (b*(s-t)) * m := by
    have : m ≤ 1 := by rw [hm]; have := exp_pos (-(2*b*s)); have := exp_pos (-(2*b*(T-t))); linarith
    have h8 := mul_le_mul_of_nonneg_right h4 hm0
    nlinarith
  calc _ ≤ exp (b*(s-t)) * (exp (b*(s-t)) * m) := by gcongr
    _ = exp (-(2*b*(t-s))) * m := by rw [h5]; ring
    _ ≤ _ := by gcongr

/-- Comparison with Brownian motion at the times e^{4bu}, on finitely many points. -/
theorem resid_finite (hb : 0 < b) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (p : ι → ℝ) (hp : ∀ i, 0 < p i ∧ p i < T) :
    wiener {W : Path | ∀ i, 0 < σ * resid b T W (p i)} ≤
      wiener {W : Path | ∀ i, 0 ≤ W (exp (4*b*p i))} := by
  let c (u : ℝ) : ℝ := √(4*b) * exp (2*b*u)/√(vr b T u)
  have hσ2 : σ*σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h4 := Real.mul_self_sqrt (show 0 ≤ 4*b by positivity)
  have hv (i) := Real.sqrt_pos.2 (vr_pos (T := T) hb (hp i).1 (hp i).2)
  have hv2 (i) := Real.mul_self_sqrt (vr_pos (T := T) hb (hp i).1 (hp i).2).le
  have hc (i) : 0 < c (p i) := by have := hv i; positivity
  have e (i j) : ∫ W : Path, (c (p i) * σ * resid b T W (p i)) * (c (p j) * σ * resid b T W (p j))
      ∂wiener = c (p i) * c (p j) * ∫ W : Path, resid b T W (p i) * resid b T W (p j) ∂wiener := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun W => ?_)
    linear_combination (c (p i) * c (p j) * resid b T W (p i) * resid b T W (p j)) * hσ2
  have hz (i j) : ∫ W : Path, W (exp (4*b*p i)) * W (exp (4*b*p j)) ∂wiener =
      min (exp (4*b*p i)) (exp (4*b*p j)) := eval_cov (exp_pos _).le (exp_pos _).le
  have hle (i j) (hij : p i ≤ p j) : c (p i) * c (p j) *
      ∫ W : Path, resid b T W (p i) * resid b T W (p j) ∂wiener ≤ exp (4*b*p i) := by
    have h := mul_le_mul_of_nonneg_left (resid_corr (T := T) hb (hp i).1 hij (hp j).2)
      (mul_pos (hc i) (hc j)).le
    refine h.trans (le_of_eq ?_)
    have h5 : exp (4*b*p i) = exp (2*b*p i) * exp (2*b*p j) * exp (-(2*b*(p j - p i))) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have hi := (hv i).ne'
    have hj := (hv j).ne'
    rw [h5]; simp only [c]
    field_simp
    rw [show √(4*b)^2 = 4*b by rw [sq, h4]]
  have h := family_slepian (Y := fun i W => c (p i) * σ * resid b T W (p i))
    (Z := fun i W => W (exp (4*b*p i))) (fun i => (resid_lin b (hp i).1.le (hp i).2.le).mul _)
    (fun i => Lin.eval (exp_pos _).le) (fun i => ?_) fun i j => ?_
  · refine le_trans (measure_mono (show {W : Path | ∀ i, 0 < σ * resid b T W (p i)} ⊆
      {W : Path | ∀ i, 0 < c (p i) * σ * resid b T W (p i)} from fun W hW i => ?_)) h
    rw [mul_assoc]; exact mul_pos (hc i) (hW i)
  · rw [e, hz, min_self, resid_var hb (hp i).1.le (hp i).2.le]
    have hi := (hv i).ne'
    have h5 : exp (4*b*p i) = exp (2*b*p i) * exp (2*b*p i) := by rw [← exp_add]; congr 1; ring
    rw [h5, show vr b T (p i)/(4*b) = √(vr b T (p i)) * √(vr b T (p i))/(4*b) by rw [hv2]]
    simp only [c]
    field_simp
    rw [show √(4*b)^2 = 4*b by rw [sq, h4]]
  · rw [e, hz]
    rcases le_total (p i) (p j) with hij | hij
    · rw [min_eq_left (exp_le_exp.2 (by nlinarith))]; exact hle i j hij
    · rw [min_eq_right (exp_le_exp.2 (by nlinarith)), mul_comm (c (p i))]
      simp only [mul_comm (resid b T _ (p i))]
      exact hle j i hij

/-- **One sign on an interval of length t-s has probability at most arcsin(e^{-2b(t-s)})/π.** -/
theorem one_sign (hb : 0 < b) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s) (hst : s < t) (htT : t < T) :
    wiener {W : Path | ∀ u ∈ Icc s t, 0 < σ * resid b T W u} ≤
      ENNReal.ofReal (arcsin (exp (-(2*b*(t-s))))/π) := by
  have : Nonempty (Icc s t) := ⟨⟨s, left_mem_Icc.2 hst.le⟩⟩
  let q : ℕ → ℝ := fun n => (TopologicalSpace.denseSeq (Icc s t) n : ℝ)
  have hq (n) : q n ∈ Icc s t := (TopologicalSpace.denseSeq (Icc s t) n).2
  let E (n : ℕ) : Set Path := {W | ∀ i : Fin n, 0 ≤ W (exp (4*b*q i))}
  have hE (n) : MeasurableSet (E n) := by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const
      (ContinuousMap.measurable_eval _)
  have hanti : Antitone E := fun m n hmn W hW i => hW ⟨i, i.2.trans_le hmn⟩
  have hlim := tendsto_measure_iInter_atTop (μ := wiener) (fun n => (hE n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h1 : wiener {W : Path | ∀ u ∈ Icc s t, 0 < σ * resid b T W u} ≤ wiener (⋂ n, E n) := by
    refine ge_of_tendsto' hlim fun n => ?_
    refine le_trans (measure_mono (show {W : Path | ∀ u ∈ Icc s t, 0 < σ * resid b T W u} ⊆
      {W : Path | ∀ i : Fin n, 0 < σ * resid b T W (q i)} from fun W hW i => hW _ (hq i))) (resid_finite (T := T) hb hσ
      (fun i : Fin n => q i) fun i => ⟨hs.trans_le (hq i).1, (hq i).2.trans_lt htT⟩)
  refine h1.trans ((measure_mono fun W hW => ?_).trans ((stay (exp_pos (4*b*s))
    (exp_lt_exp.2 (show 4*b*s < 4*b*t by nlinarith))).trans (le_of_eq ?_)))
  · have hd : ∀ u : Icc s t, 0 ≤ W (exp (4*b*u)) := by
      have hc : IsClosed {u : Icc s t | 0 ≤ W (exp (4*b*u))} :=
        isClosed_le continuous_const (by fun_prop)
      refine fun u => (TopologicalSpace.denseRange_denseSeq (Icc s t)).induction_on
        (p := fun u : Icc s t => 0 ≤ W (exp (4*b*u))) u hc fun n => ?_
      exact mem_iInter.1 hW (n+1) ⟨n, n.lt_succ_self⟩
    intro r hr
    have hr0 := (exp_pos _).trans_le hr.1
    have e : exp (4*b*(Real.log r/(4*b))) = r := by
      rw [mul_div_cancel₀ _ (by positivity), Real.exp_log hr0]
    have := hd ⟨Real.log r/(4*b), by
      constructor
      · rw [le_div_iff₀ (by positivity), Real.le_log_iff_exp_le hr0, mul_comm]; exact hr.1
      · rw [div_le_iff₀ (by positivity), Real.log_le_iff_le_exp hr0, mul_comm]; exact hr.2⟩
    rwa [e] at this
  · congr 3
    rw [← exp_sub, Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1; ring

end OracleCount.BrownianRange
