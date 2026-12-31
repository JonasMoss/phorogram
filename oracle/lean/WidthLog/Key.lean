module
public import WidthLog.Bounds
public import Penalised.HomogeneousFloor
import Mathlib.Tactic

/-! Inequalities between the best score per unit of length, its price, and the loss.
They need no information on the best tiling. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.WidthLog
open Penalised Penalised.Local

variable {θ p : ℝ}

theorem left_slope (θ : ℝ) (hp : 0 ≤ p) :
    Tendsto (fun q => (H θ p 0-H θ p q)/(-q)) (𝓝[<] 0) (𝓝 (lossConstant θ p)) := by
  have hd := (brownian_deriv θ hp).2
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  refine (hd.mono_left (nhdsLT_le_nhdsNE 0)).congr fun q => ?_
  rw [zero_add,smul_eq_mul,div_neg,← neg_div,neg_sub,div_eq_inv_mul]

/-- An inequality for every tiling gives one between the limits. -/
theorem limit_ineq (hp : 0 ≤ p) {α A K G : ℝ} (hA : 0 ≤ A) (Y : ℕ → Path → ℝ)
    (hY : ∀ n, Integrable (Y n) wiener) (hm : ∀ n, (∫ W, Y n W ∂wiener) ≤ K*n)
    (h : ∀ (n : ℕ) (W : Path) (l : List Bin), Tiles 0 n l →
      0 ≤ α*total (cost W θ p 0) l+A*total (risk W θ) l+Y n W-G*n) :
    0 ≤ α*H θ p 0+A*lossConstant θ p+K-G := by
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have key : ∀ᶠ q : ℝ in 𝓝[<] 0, 0 ≤ α*H θ p 0+A*((H θ p 0-H θ p q)/(-q))+K-G := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1/4:ℝ) < 0 by norm_num)] with q hq
    have hq' : |q| ≤ 1/2 := abs_le.mpr ⟨by linarith [hq.1],by linarith [hq.2]⟩
    have hq0 : 0 < -q := by linarith [hq.2]
    refine ge_of_tendsto (((((mean_limit θ hp h0).const_mul α).add
      ((((mean_limit θ hp h0).sub (mean_limit θ hp hq')).div_const (-q)).const_mul A)).add_const K).sub_const G) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have i0 := value_int θ hp h0 n
    have iq := value_int θ hp hq' n
    have hW (W : Path) : 0 ≤ α*value θ p 0 n W+A*((value θ p 0 n W-value θ p q n W)/(-q))+Y n W-G*n := by
      obtain ⟨l,hl,he⟩ := attained θ p 0 n W
      have h1 := value_le θ p q W hl
      rw [total_tilt,← he] at h1
      have h2 : total (risk W θ) l ≤ (value θ p 0 n W-value θ p q n W)/(-q) := by
        rw [le_div_iff₀ hq0]; linarith
      have h3 := h n W l hl
      rw [← he] at h3
      linarith [mul_le_mul_of_nonneg_left h2 hA]
    have i1 : Integrable (fun W => α*value θ p 0 n W) wiener := i0.const_mul α
    have i2 : Integrable (fun W => A*((value θ p 0 n W-value θ p q n W)/(-q))) wiener :=
      ((i0.sub iq).div_const (-q)).const_mul A
    have i3 : Integrable (fun W => α*value θ p 0 n W+
      A*((value θ p 0 n W-value θ p q n W)/(-q))) wiener := i1.add i2
    have i4 : Integrable (fun W => α*value θ p 0 n W+
      A*((value θ p 0 n W-value θ p q n W)/(-q))+Y n W) wiener := i3.add (hY n)
    have h1 := integral_nonneg (μ := wiener) (f := fun W => α*value θ p 0 n W+
      A*((value θ p 0 n W-value θ p q n W)/(-q))+Y n W-G*n) hW
    rw [integral_sub i4 (integrable_const _),integral_add i3 (hY n),integral_add i1 i2,
      integral_const_mul,integral_const_mul,integral_div,integral_sub i0 iq,integral_const,
      probReal_univ,one_smul] at h1
    change 0 ≤ α*mean θ p 0 n+A*((mean θ p 0 n-mean θ p q n)/(-q))+_-G*n at h1
    have h2 := h1.trans (sub_le_sub_right (add_le_add_right (hm n) _) _)
    have e : α*(mean θ p 0 n/n)+A*((mean θ p 0 n/n-mean θ p q n/n)/(-q))+K-G =
        (α*mean θ p 0 n+A*((mean θ p 0 n-mean θ p q n)/(-q))+K*n-G*n)/n := by
      field_simp
    rw [e]; exact div_nonneg h2 hn'.le
  exact ge_of_tendsto ((((left_slope θ hp).const_mul A).const_add _).add_const K |>.sub_const G) key

/-- Compare the bins of a tiling one by one. -/
theorem tiles_sum {a b : ℝ} {l : List Bin} (h : Tiles a b l) (F : Bin → ℝ) (G : ℝ)
    (hF : ∀ x y : ℝ, x+1 ≤ y → G*(y-x) ≤ F (x,y)) : G*(b-a) ≤ total F l := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab _ ih =>
    change _ ≤ F (a,b)+total F l
    linarith [hF a b hab]

theorem total_comb (F G E : Bin → ℝ) (α β : ℝ) (l : List Bin) :
    total (fun e => α*F e+β*G e+E e) l = α*total F l+β*total G l+total E l := by
  unfold total; induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; ring

theorem noise_nonneg (W : Path) {x y : ℝ} (h : x+1 ≤ y) : 0 ≤ noise W (x,y) := by
  have : 0 < y-x := by linarith
  unfold noise; positivity

/-- The least width alone gives bias. -/
theorem loss_bias (θ : ℝ) (hp : 0 ≤ p) : θ^2/12 ≤ lossConstant θ p := by
  have h := limit_ineq (θ := θ) hp (α := 0) (A := 1) (K := 0) (G := θ^2/12) zero_le_one
    (fun _ _ => 0) (fun _ => integrable_zero _ _ _) (fun _ => by simp) fun n W l hl => by
      have h1 := tiles_sum hl (risk W θ) (θ^2/12) fun x y hxy => by
        have h2 := noise_nonneg W hxy
        have h3 : y-x ≤ (y-x)^3 := by nlinarith [sq_nonneg (y-x),sq_nonneg (y-x-1)]
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ θ^2/12)
        unfold risk bias; simp only; linarith
      linarith
  linarith

theorem flat_low (hp : 0 ≤ p) : -H 0 p 0 ≤ lossConstant 0 p := by
  have h := limit_ineq (θ := 0) hp (α := 1) (A := 1) (K := 0) (G := 0) zero_le_one
    (fun _ _ => 0) (fun _ => integrable_zero _ _ _) (fun _ => by simp) fun n W l hl => by
      have h1 := tiles_sum hl (fun e => 1*cost W 0 p 0 e+1*risk W 0 e+0) 0 fun x y hxy => by
        unfold risk cost bias cross; simp only; linarith
      rw [total_comb (E := fun _ => 0)] at h1
      have h2 : total (fun _ => (0:ℝ)) l = 0 := by simp [total]
      linarith
  linarith

/-- The main inequality. The term 3p/(2a) is the price of bins of length about a. -/
theorem slope_low : ∃ K : ℝ, 0 < K ∧ ∀ θ p a σ : ℝ, 0 < θ → 0 ≤ p → 0 < a → 0 < σ →
    3*p/(2*a) ≤ H θ p 0+(1+6*σ/(a*θ)+6*p/(a^3*θ^2))*lossConstant θ p+K*(θ/σ)+θ*σ*a/2 := by
  obtain ⟨K,hK,hc⟩ := cross_env
  refine ⟨K,hK,fun θ p a σ hθ hp ha hσ => ?_⟩
  choose Y hY hm hl using hc θ σ hθ.le hσ
  let S := θ*σ+p/a^2
  have hS : 0 < S := by unfold S; positivity
  have h := limit_ineq (θ := θ) hp (α := 1) (A := 1+6*S/(a*θ^2)) (K := K*(θ/σ))
    (G := 2*p/a-S*a/2) (by positivity) Y hY hm fun n W l ht => by
      have h1 := tiles_sum ht (fun e => 1*cost W θ p 0 e+(1+6*S/(a*θ^2))*risk W θ e+
        (2*|cross W θ e|-θ*σ*(e.2-e.1)^2)) (2*p/a-S*a/2) fun x y hxy => by
          have h2 := noise_nonneg W hxy
          have h3 := neg_abs_le (cross W θ (x,y))
          have hL : 0 < y-x := by linarith
          set L := y-x
          have h4 : p*(2*L/a-L^2/a^2) ≤ p := by
            have : 2*L/a-L^2/a^2 = 1-(1-L/a)^2 := by field_simp; ring
            rw [this]
            nlinarith [mul_nonneg hp (sq_nonneg (1-L/a))]
          have h5 : S*L^2 ≤ S*(a*L/2)+6*S/(a*θ^2)*bias θ (x,y) := by
            have e : S*(a*L/2)+6*S/(a*θ^2)*bias θ (x,y)-S*L^2 = S*L*(a-L)^2/(2*a) := by
              unfold bias; change S*(a*L/2)+6*S/(a*θ^2)*(θ^2*L^3/12)-S*L^2 = _
              field_simp; ring
            have : 0 ≤ S*L*(a-L)^2/(2*a) := by positivity
            linarith
          have h6 : 0 ≤ 6*S/(a*θ^2)*noise W (x,y) := by positivity
          have h7 : 0 ≤ bias θ (x,y) := by unfold bias; change 0 ≤ θ^2*L^3/12; positivity
          have e : p*(2*L/a-L^2/a^2) = 2*p/a*L-p/a^2*L^2 := by ring
          have e2 : S*L^2 = θ*σ*L^2+p/a^2*L^2 := by unfold S; ring
          unfold risk cost
          change _ ≤ 1*((1+0)*bias θ (x,y)-(1-0)*noise W (x,y)+2*cross W θ (x,y)+p)+
            (1+6*S/(a*θ^2))*(bias θ (x,y)+noise W (x,y))+(2*|cross W θ (x,y)|-θ*σ*L^2)
          linarith
      rw [total_comb] at h1
      have h2 := hl n W l ht
      linarith
  have e1 : 1+6*S/(a*θ^2) = 1+6*σ/(a*θ)+6*p/(a^3*θ^2) := by unfold S; field_simp; ring
  have e2 : 2*p/a-S*a/2 = 3*p/(2*a)-θ*σ*a/2 := by unfold S; field_simp; ring
  rw [e1,e2] at h
  linarith

/-- An upper bound for the loss by two best scores. -/
theorem loss_le (θ : ℝ) (hp : 0 ≤ p) : lossConstant θ p ≤ 2*(H θ p 0-H θ p (-1/2)) := by
  refine le_of_tendsto (left_slope θ hp) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1/4:ℝ) < 0 by norm_num)] with q hq
  have h := H_concave θ (a := p) (b := p) (q := 0) (r := -1/2) (s := 1+2*q) (t := -2*q) hp hp
    (by norm_num) (by norm_num) (by linarith [hq.1]) (by linarith [hq.2]) (by ring)
  rw [show (1+2*q)*p+(-2*q)*p = p by ring,show (1+2*q)*0+(-2*q)*(-1/2) = q by ring] at h
  rw [div_le_iff₀ (by linarith [hq.2])]
  linarith

theorem sharp_loss (θ : ℝ) (hp : 0 ≤ p) :
    bestUnitRisk*|θ|^(2/3:ℝ) ≤ lossConstant θ p := by
  rcases eq_or_ne θ 0 with h|h
  · rw [h,abs_zero,Real.zero_rpow (by norm_num),mul_zero]; exact (lossConstant_bounds 0 hp).1
  have h0 : 0 < |θ| := abs_pos.mpr h
  have h1 : 0 < |θ|^(2/3:ℝ) := by positivity
  have h2 := bestUnitRisk_le h1 hp
  rw [unitRisk,← Real.rpow_mul h0.le,show (2/3:ℝ)*(3/2) = 1 by norm_num,Real.rpow_one,
    lossConstant_abs] at h2
  exact (le_div_iff₀ h1).mp h2

end OracleCount.WidthLog
