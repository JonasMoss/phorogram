module
public import BestWidth.Attained
import Mathlib.Tactic

/-! At the best width and price, bias is at least one third of the loss. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {θ p δ u w : ℝ}

/-- Change slope and price by a factor u. -/
theorem cost_ray (W : Path) (θ p u : ℝ) (l : List Bin) : total (cost W (u*θ) (u*p) 0) l =
    (u-1)^2*total (bias θ) l+u*total (cost W θ p 0) l+(u-1)*total (risk W θ) l := by
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [cost,risk,bias,cross]
    ring

theorem ray_deriv (θ : ℝ) (hp : 0 ≤ p) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => y*H (θ/y) (p/y) 0) (-lossConstant (θ/y) (p/y)) y := by
  have hJ := (brownian_deriv (θ/y) (div_nonneg hp hy.le)).1
  have h1 : HasDerivAt (fun x : ℝ => 1-x/y) (-(1/y)) y := by
    simpa using ((hasDerivAt_id' y).div_const y).const_sub 1
  have h2 := HasDerivAt.comp (h₂ := J (θ/y) (p/y)) (h := fun x : ℝ => 1-x/y) y
    (by rw [div_self hy.ne',sub_self]; exact hJ) h1
  have h3 := h2.const_mul y
  have e : y*(lossConstant (θ/y) (p/y)*(-(1/y))) = -lossConstant (θ/y) (p/y) := by field_simp
  rw [e] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hy] with x hx
  simp only [Function.comp_apply,J,sub_sub_cancel]
  have e1 (a : ℝ) : a/y/(x/y) = a/x := by field_simp
  rw [e1,e1]
  field_simp

/-- The best loss bounds the best score along the ray from below. -/
theorem ray_bound (hδ : 0 < δ) (hp : 0 ≤ p) (hbest : unitRisk δ p = bestUnitRisk)
    (hw : 0 < w) (hw1 : w ≤ 1) :
    H (δ^(3/2:ℝ)) p 0+3*lossConstant (δ^(3/2:ℝ)) p*(1-w) ≤
      w^3*H (δ^(3/2:ℝ)/w^3) (p/w^3) 0 := by
  set θ := δ^(3/2:ℝ)
  set L := lossConstant θ p
  have hL (x : ℝ) (hx : 0 < x) : L ≤ x^2*lossConstant (θ/x^3) (p/x^3) := by
    have h := bestUnitRisk_le (show 0 < δ/x^2 by positivity) (show 0 ≤ p/x^3 by positivity)
    have e : (δ/x^2)^(3/2:ℝ) = θ/x^3 := by
      rw [Real.div_rpow hδ.le (by positivity),← Real.rpow_natCast x 2,← Real.rpow_mul hx.le,
        show ((2:ℕ):ℝ)*(3/2) = (3:ℕ) by norm_num,Real.rpow_natCast]
    rw [← hbest,unitRisk,unitRisk,e] at h
    have h' := mul_le_mul_of_nonneg_left h hδ.le
    have e1 : δ*(L/δ) = L := by field_simp
    have e2 : δ*(lossConstant (θ/x^3) (p/x^3)/(δ/x^2)) = x^2*lossConstant (θ/x^3) (p/x^3) := by field_simp
    linarith
  let g : ℝ → ℝ := fun x => x^3*H (θ/x^3) (p/x^3) 0+3*L*x
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt g (-lossConstant (θ/x^3) (p/x^3)*(3*x^2)+3*L) x := by
    have h1 : HasDerivAt (fun x : ℝ => x^3) (3*x^2) x := by simpa using hasDerivAt_pow 3 x
    have h2 := HasDerivAt.comp (h₂ := fun y : ℝ => y*H (θ/y) (p/y) 0) (h := fun x : ℝ => x^3) x
      (ray_deriv θ hp (pow_pos hx 3)) h1
    have h3 : HasDerivAt (fun x : ℝ => 3*L*x) (3*L) x := by simpa using (hasDerivAt_id' x).const_mul (3*L)
    exact h2.add h3
  have ha : AntitoneOn g (Icc w 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hd x (hw.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (hw.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx0 := hw.trans_le (interior_subset hx).1
    rw [(hd x hx0).deriv]
    linarith [hL x hx0]
  have h := ha ⟨le_rfl,hw1⟩ ⟨hw1,le_rfl⟩ hw1
  simp only [g,one_pow,div_one,one_mul,mul_one] at h
  linarith

/-- If the best fits for slope θ and price p lose S on average s per unit of length at uθ and up, their bias is large. -/
theorem bias_lower (hp : 0 ≤ p) (hu : 1 < u) (l : ℕ → Path → List Bin)
    (hl : ∀ n : ℕ, ∀ᵐ W ∂wiener, Tiles 0 n (l n W) ∧ total (cost W θ p 0) (l n W) = value θ p 0 n W)
    {S : ℕ → Path → ℝ} (hS : ∀ n, Integrable (S n) wiener) {s : ℝ} (hs : ∀ᶠ n : ℕ in atTop, s*n ≤ ∫ W, S n W ∂wiener)
    (hg : ∀ n : ℕ, ∀ᵐ W ∂wiener, value (u*θ) (u*p) 0 n W+S n W ≤ total (cost W (u*θ) (u*p) 0) (l n W))
    {a : ℝ} (ha : a < (H (u*θ) (u*p) 0-u*H θ p 0-(u-1)*lossConstant θ p+s)/(u-1)^2) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (a*n) ≤ ∫⁻ W, ENNReal.ofReal (total (bias θ) (l n W)) ∂wiener := by
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u-1 := sub_pos.mpr hu
  have hup : 0 ≤ u*p := by positivity
  -- a measurable lower bound for the bias
  let R (n : ℕ) (W : Path) := total (integratedLoss W θ) (l n W)
  have hR := brownian_loss_limit θ hp l hl
  let f (n : ℕ) (W : Path) := (value (u*θ) (u*p) 0 n W-u*value θ p 0 n W-(u-1)*R n W+S n W)/(u-1)^2
  have hRm (n : ℕ) : Integrable (R n) wiener := by
    have hq : |(-1/2:ℝ)| ≤ 1/2 := by rw [abs_le]; constructor <;> norm_num
    refine (((value_int θ hp (q := 0) (by norm_num) n).sub (value_int θ hp hq n)).const_mul 2).mono'
      (optimal_loss_measurable θ p n (l n) (hl n)) ?_
    filter_upwards [hl n] with W hW
    have h := value_le θ p (-1/2) W hW.1
    have e : total (cost W θ p (-1/2)) (l n W) =
        total (cost W θ p 0) (l n W)-total (risk W θ) (l n W)/2 := by
      generalize l n W = k
      induction k with
      | nil => simp [total]
      | cons e k ih =>
        simp only [total,List.map_cons,List.sum_cons] at ih ⊢
        rw [ih]; simp only [cost,risk]; ring
    rw [e,hW.2] at h
    have h0 := hW.1.risk_nonneg W θ
    simp only [R]
    rw [hW.1.integratedLoss_eq,Real.norm_of_nonneg h0]
    simp only [Pi.sub_apply]
    linarith
  have hz : |(0:ℝ)| ≤ 1/2 := by norm_num
  have hfi (n : ℕ) : Integrable (f n) wiener :=
    ((((value_int (u*θ) hup hz n).sub ((value_int θ hp hz n).const_mul u)).sub ((hRm n).const_mul _)).add (hS n)).div_const _
  have hf (n : ℕ) : ∀ᵐ W ∂wiener, f n W ≤ total (bias θ) (l n W) := by
    filter_upwards [hl n,hg n] with W hW h
    rw [cost_ray,hW.2,← hW.1.integratedLoss_eq] at h
    rw [div_le_iff₀ (by have := sub_pos.mpr hu; positivity)]
    change _-_-(u-1)*total (integratedLoss W θ) (l n W)+_ ≤ _
    linarith
  have hlim : Tendsto (fun n : ℕ => (mean (u*θ) (u*p) 0 n/n-u*(mean θ p 0 n/n)-(u-1)*((∫ W, R n W ∂wiener)/n)+s)/(u-1)^2) atTop
      (𝓝 ((H (u*θ) (u*p) 0-u*H θ p 0-(u-1)*lossConstant θ p+s)/(u-1)^2)) :=
    ((((mean_limit (u*θ) hup hz).sub ((mean_limit θ hp hz).const_mul u)).sub (hR.const_mul (u-1))).add_const s).div_const _
  have hint (n : ℕ) : (∫ W, f n W ∂wiener) =
      (mean (u*θ) (u*p) 0 n-u*mean θ p 0 n-(u-1)*(∫ W, R n W ∂wiener)+∫ W, S n W ∂wiener)/(u-1)^2 := by
    have h1 := integral_sub (value_int (u*θ) hup hz n) ((value_int θ hp hz n).const_mul u)
    have h2 := integral_sub ((value_int (u*θ) hup hz n).sub ((value_int θ hp hz n).const_mul u))
      ((hRm n).const_mul (u-1))
    have h3 := integral_add (((value_int (u*θ) hup hz n).sub ((value_int θ hp hz n).const_mul u)).sub
      ((hRm n).const_mul (u-1))) (hS n)
    simp only [Pi.sub_apply] at h1 h2 h3
    simp only [f,mean]
    rw [integral_div,h3,h2,h1,integral_const_mul,integral_const_mul]
  filter_upwards [hlim.eventually_const_lt ha,hs,eventually_gt_atTop 0] with n hn hsn hn0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hn : a*n < ∫ W, f n W ∂wiener := by
    rw [hint,lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hn
    have h1 := mul_lt_mul_of_pos_right hn hn'
    have h2 : (mean (u*θ) (u*p) 0 n/n-u*(mean θ p 0 n/n)-(u-1)*((∫ W, R n W ∂wiener)/n)+s)*n =
        mean (u*θ) (u*p) 0 n-u*mean θ p 0 n-(u-1)*(∫ W, R n W ∂wiener)+s*n := by field_simp
    rw [h2] at h1
    linarith
  calc ENNReal.ofReal (a*n) ≤ ENNReal.ofReal (∫ W, f n W ∂wiener) := ENNReal.ofReal_le_ofReal hn.le
    _ ≤ ∫⁻ W, ENNReal.ofReal (f n W) ∂wiener := by
      refine (ENNReal.ofReal_le_ofReal (integral_mono (hfi n) (hfi n).pos_part fun W => le_max_left _ _)).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hfi n).pos_part (ae_of_all _ fun W => le_max_right _ _)]
      refine lintegral_mono fun W => ?_
      simp only [ENNReal.ofReal_max,ENNReal.ofReal_zero]
      simp
    _ ≤ _ := lintegral_mono_ae ((hf n).mono fun W h => ENNReal.ofReal_le_ofReal h)

/-- The second difference of the mean cost along the ray, at the best width and price. -/
theorem ray_second (hδ : 0 < δ) (hp : 0 ≤ p) (hbest : unitRisk δ p = bestUnitRisk) (hw0 : 0 < w) (hw1 : w < 1) :
    lossConstant (δ^(3/2:ℝ)) p*(w^3*(w+2)/(1+w+w^2)^2) ≤ (H (1/w^3*δ^(3/2:ℝ)) (1/w^3*p) 0-1/w^3*H (δ^(3/2:ℝ)) p 0-
      (1/w^3-1)*lossConstant (δ^(3/2:ℝ)) p)/(1/w^3-1)^2 := by
  set θ := δ^(3/2:ℝ)
  set L := lossConstant θ p
  set u := 1/w^3
  have hu : 1 < u := by
    rw [lt_div_iff₀ (by positivity),one_mul]; exact pow_lt_one₀ hw0.le hw1 (by norm_num)
  have hu0 : 0 < u := by linarith
  have h := ray_bound hδ hp hbest hw0 hw1.le
  have e1 (x : ℝ) : x/w^3 = u*x := by simp only [u]; ring
  rw [e1,e1] at h
  have h' := mul_le_mul_of_nonneg_left h hu0.le
  have e2 : u*(w^3*H (u*θ) (u*p) 0) = H (u*θ) (u*p) 0 := by simp only [u]; field_simp
  rw [e2] at h'
  have hu1 : 0 < (u-1)^2 := by have := sub_pos.mpr hu; positivity
  rw [le_div_iff₀ hu1]
  have e3 : L*(w^3*(w+2)/(1+w+w^2)^2)*(u-1)^2 = u*(3*L*(1-w))-(u-1)*L := by
    simp only [u]
    have : 1+w+w^2 ≠ 0 := by positivity
    field_simp
    ring
  rw [e3]
  linarith

/-- Close to w = 1 the last bound is nearly one third. -/
theorem third_close {L a : ℝ} (ha : a < L/3) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ 1/2 < w^3 ∧ a < L*(w^3*(w+2)/(1+w+w^2)^2) := by
  have hc : ContinuousAt (fun w : ℝ => L*(w^3*(w+2)/(1+w+w^2)^2)) 1 := by
    refine continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
  have h1 : a < L*(1^3*(1+2)/(1+1+1^2)^2) := by norm_num; linarith
  have h4 : ContinuousAt (fun w : ℝ => w^3) 1 := by fun_prop
  obtain ⟨w,⟨h2,h5⟩,h3⟩ := ((((hc.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[<] (1:ℝ)) _).eventually_const_lt h1).and
    ((h4.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[<] (1:ℝ)) _).eventually_const_lt (show (1/2:ℝ) < 1^3 by norm_num))).and
    (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num))).exists
  exact ⟨w,h3.1,h3.2,h5,h2⟩

/-- **At the best width and price, bias is at least one third of the loss.** This holds in the limit of
long intervals, for any choice of exact fits. The integral is a lower integral, so the choice need not
be measurable. Here δ * unitRisk δ p is the limiting loss per unit of length in this scale. -/
theorem bias_third (hδ : 0 < δ) (hp : 0 ≤ p) (hbest : unitRisk δ p = bestUnitRisk)
    (l : ℕ → Path → List Bin)
    (hl : ∀ n : ℕ, ∀ᵐ W ∂wiener, Tiles 0 n (l n W) ∧
      total (cost W (δ^(3/2:ℝ)) p 0) (l n W) = value (δ^(3/2:ℝ)) p 0 n W)
    {a : ℝ} (ha : a < δ*unitRisk δ p/3) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (a*n) ≤
      ∫⁻ W, ENNReal.ofReal (total (bias (δ^(3/2:ℝ))) (l n W)) ∂wiener := by
  have eL : δ*unitRisk δ p = lossConstant (δ^(3/2:ℝ)) p := by unfold unitRisk; field_simp
  rw [eL] at ha
  obtain ⟨w,hw0,hw1,_,haw⟩ := third_close ha
  have hu : 1 < 1/w^3 := by
    rw [lt_div_iff₀ (by positivity),one_mul]; exact pow_lt_one₀ hw0.le hw1 (by norm_num)
  refine bias_lower hp hu l hl (S := fun _ _ => 0) (fun _ => integrable_const 0) (s := 0) (by simp)
    (fun n => (hl n).mono fun W hW => by rw [add_zero]; exact value_le _ _ _ W hW.1) ?_
  rw [add_zero]
  exact haw.trans_le (ray_second hδ hp hbest hw0 hw1)

end OracleCount.BestWidth
