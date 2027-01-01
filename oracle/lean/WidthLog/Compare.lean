module
public import WidthLog.Key
import Mathlib.Tactic

/-! Upper bounds for the best cost: long bins, and long bins cut at rare large increments. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.WidthLog
open Penalised Penalised.Local

variable {θ p : ℝ}

theorem value_int0 (θ p : ℝ) (n : ℕ) : Integrable (value θ p 0 n) wiener :=
  value_int_signed θ p (by norm_num) n

/-- Slopes of both signs share a tiling, and the cross terms cancel. -/
theorem mean_symm (θ p : ℝ) (n : ℕ) {g : Path → ℝ} (hg : Integrable g wiener)
    (h : ∀ W, ∃ l, Tiles 0 n l ∧ total (cost W θ p 0) l+total (cost W (-θ) p 0) l ≤ 2*g W) :
    mean θ p 0 n ≤ ∫ W, g W ∂wiener := by
  have h1 := integral_mono ((value_int0 θ p n).add (value_int0 (-θ) p n)) (hg.const_mul 2) fun W => by
    obtain ⟨l,hl,h2⟩ := h W
    exact (add_le_add (value_le θ p 0 W hl) (value_le (-θ) p 0 W hl)).trans h2
  rw [integral_add' (value_int0 θ p n) (value_int0 (-θ) p n),integral_const_mul] at h1
  change mean θ p 0 n+mean (-θ) p 0 n ≤ _ at h1
  rw [mean_neg θ (by norm_num)] at h1
  linarith

theorem cost_pair (W : Path) (θ p : ℝ) (e : Bin) :
    cost W θ p 0 e+cost W (-θ) p 0 e = 2*(bias θ e+cost W 0 p 0 e) := by
  unfold cost bias cross; ring

theorem mean_flat (θ p : ℝ) (n : ℕ) : mean θ p 0 n ≤ θ^2*n^3/12+mean 0 p 0 n := by
  have h := mean_symm θ p n (g := fun W => θ^2*n^3/12+value 0 p 0 n W)
    ((integrable_const _).add (value_int0 0 p n)) fun W => by
      obtain ⟨l,hl,he⟩ := attained 0 p 0 n W
      refine ⟨l,hl,?_⟩
      have e : total (cost W θ p 0) l+total (cost W (-θ) p 0) l =
          2*(total (bias θ) l+total (cost W 0 p 0) l) := by
        clear hl he
        unfold total
        induction l with
        | nil => simp
        | cons e l ih =>
          simp only [List.map_cons,List.sum_cons] at ih ⊢
          linarith [cost_pair W θ p e]
      have h1 : ∀ {a b : ℝ} {l : List Bin}, Tiles a b l → total (bias θ) l ≤ θ^2*(b-a)^3/12 := by
        intro a b l h
        induction h with
        | nil => simp [total]
        | @cons a b c l hab ht ih =>
          have h2 := ht.ordered
          have h3 : (b-a)^3+(c-b)^3 ≤ (c-a)^3 := by
            have h4 : 0 ≤ 3*(b-a)*(c-b)*(c-a) := by
              have : 0 ≤ b-a := by linarith
              have : 0 ≤ c-b := by linarith
              have : 0 ≤ c-a := by linarith
              positivity
            nlinarith
          have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg θ)
          change bias θ (a,b)+total (bias θ) l ≤ _
          unfold bias at ih ⊢
          simp only
          linarith
      have h2 := h1 hl
      rw [sub_zero] at h2
      rw [e,he]; linarith
  refine h.trans_eq ?_
  rw [integral_add (integrable_const _) (value_int0 0 p n),integral_const,probReal_univ,one_smul]
  rfl

theorem H_le_mean (θ : ℝ) (hp : 0 ≤ p) {n : ℕ} (hn : 0 < n) : H θ p 0 ≤ mean θ p 0 n/n := by
  simpa only [H, Subadditive.lim] using (mean_subadditive θ hp (q := 0) (by norm_num)).lim_le_div
    (mean_bdd θ hp (by norm_num)) hn.ne'

theorem mean_one (hp : 0 ≤ p) {n : ℕ} (hn : 0 < n) : mean 0 p 0 n ≤ p := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := integral_mono (value_int0 0 p n) (integrable_const p) fun W => by
    refine (value_le 0 p 0 W (Tiles.cons (by linarith) (Tiles.nil _))).trans ?_
    have := noise_nonneg W (x := 0) (y := n) (by linarith)
    simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    unfold cost bias cross; linarith
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

/-- The best cost is at most that of equal bins. -/
theorem H_le (hθ : 0 < θ) (hp : 0 < p) : H θ p 0 ≤ θ^2/6+7/6*(p^(2/3:ℝ)*θ^(2/3:ℝ)) := by
  let x := (p/θ^2)^(1/3:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hx3 : x^3 = p/θ^2 := by
    unfold x; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  have hu : p^(2/3:ℝ)*θ^(2/3:ℝ) = p/x := by
    unfold x
    rw [Real.div_rpow hp.le (by positivity),← Real.rpow_natCast θ 2,← Real.rpow_mul hθ.le]
    rw [div_div_eq_mul_div,mul_comm p,mul_div_assoc]
    have : p/p^(1/3:ℝ) = p^(2/3:ℝ) := by
      rw [div_eq_iff (by positivity),← Real.rpow_add hp]; norm_num
    rw [this,mul_comm]; norm_num
  let n := ⌈x⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr hx
  have h1 : x ≤ n := Nat.le_ceil x
  have h2 : (n:ℝ) < x+1 := Nat.ceil_lt_add_one hx.le
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine (H_le_mean θ hp.le hn).trans ?_
  have h3 := (mean_flat θ p n).trans (add_le_add_right (mean_one hp.le hn) _)
  have h4 := div_le_div_of_nonneg_right h3 hn'.le
  have e : (θ^2*(n:ℝ)^3/12+p)/n = θ^2*n^2/12+p/n := by field_simp
  rw [e] at h4
  have h5 : p/n ≤ p/x := by gcongr
  have h6 : (n:ℝ)^2 ≤ 2*x^2+2 := by nlinarith [sq_nonneg (x-1)]
  have h7 : θ^2*x^2 = p/x := by
    rw [eq_div_iff hx.ne']
    calc
      _ = θ^2*x^3 := by ring
      _ = p := by rw [hx3]; field_simp
  have h8 := mul_le_mul_of_nonneg_left h6 (sq_nonneg θ)
  rw [hu]; linarith

theorem H_zero_le (hp : 0 ≤ p) : H 0 p 0 ≤ 0 := by
  have h : Tendsto (fun n : ℕ => p/(n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat p
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (H_le_mean 0 hp hn).trans (div_le_div_of_nonneg_right (mean_one hp hn) (Nat.cast_nonneg n))

/-- The gain from cutting out one unit block. -/
def gain (p : ℝ) (m : ℕ) (W : Path) : ℝ := max ((W (1+m)-W m)^2-2*p) 0

theorem cut_large (W : Path) (hp : 0 ≤ p) (J : ℕ) : ∀ b : ℝ, 3*J+1 ≤ b → ∃ l, Tiles 0 b l ∧
    total (cost W 0 p 0) l ≤ p-∑ j ∈ Finset.range J, gain p (3*j+1) W := by
  have hc (x y : ℝ) (h : x+1 ≤ y) : cost W 0 p 0 (x,y) ≤ p := by
    have := noise_nonneg W h
    unfold cost bias cross; linarith
  induction J with
  | zero =>
    intro b hb
    refine ⟨[(0,b)],.cons (by simpa using hb) (.nil _),?_⟩
    have := hc 0 b (by simpa using hb)
    simpa [total] using this
  | succ J ih =>
    intro b hb
    push_cast at hb
    rw [Finset.sum_range_succ]
    rcases le_total ((W (1+(3*J+1:ℕ))-W (3*J+1:ℕ))^2-2*p) 0 with h|h
    · obtain ⟨l,hl,he⟩ := ih b (by linarith)
      exact ⟨l,hl,by rw [gain,max_eq_right h]; linarith⟩
    · obtain ⟨l,hl,he⟩ := ih (3*J+1) le_rfl
      refine ⟨l++([((3*(J:ℝ)+1 : ℝ),(1+(3*(J:ℝ)+1) : ℝ)),((1+(3*(J:ℝ)+1) : ℝ),b)] : List Bin),
        hl.join (.cons (by linarith) (.cons (by linarith) (.nil _))),?_⟩
      have h1 := hc (1+(3*(J:ℝ)+1)) b (by linarith)
      have h2 : cost W 0 p 0 (3*(J:ℝ)+1,1+(3*J+1)) = p-(W (1+(3*J+1))-W (3*J+1))^2 := by
        unfold cost bias cross noise
        simp only [add_sub_cancel_right,div_one]; ring
      rw [gain,max_eq_left h]
      simp only [total,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
        List.sum_nil] at he ⊢
      rw [h2]
      push_cast
      linarith

theorem gain_law (p : ℝ) (m : ℕ) : Integrable (gain p m) wiener ∧
    (∫ W, gain p m W ∂wiener) = ∫ x, max (x^2-2*p) 0 ∂(gaussianReal 0 1) := by
  have hl : HasLaw (fun W : Path => W (1+m)-W m) (gaussianReal 0 1) wiener := by
    have h := wiener_brownian.toIsPreBrownianReal.hasLaw_sub (1+m) m
    have e : nnDist (((1+(m:ℝ≥0) : ℝ≥0)) : ℝ) ((m:ℝ≥0) : ℝ) = 1 := by
      apply NNReal.coe_injective
      rw [coe_nnDist,Real.dist_eq]; simp
    have e2 : ((fun W : Path => W ((1+(m:ℝ≥0) : ℝ≥0) : ℝ)) - fun W => W ((m:ℝ≥0) : ℝ)) =
        fun W : Path => W (1+m)-W m := by ext W; simp
    erw [e2,e] at h
    exact h
  have hF : Continuous fun x : ℝ => max (x^2-2*p) 0 := by fun_prop
  have hi : Integrable (fun x : ℝ => max (x^2-2*p) 0) (gaussianReal 0 1) := by
    have h2 : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) :=
      (IsGaussian.memLp_id (gaussianReal 0 1) 2 (by simp)).integrable_sq
    exact (h2.sub (integrable_const _)).sup (integrable_const 0)
  refine ⟨?_,hl.integral_comp (f := fun x : ℝ => max (x^2-2*p) 0) hF.aestronglyMeasurable⟩
  rw [← hl.map_eq] at hi
  exact hi.comp_aemeasurable hl.aemeasurable

theorem gauss_gain (hp : 0 ≤ p) :
    Real.exp (-2*p-2)/3 ≤ ∫ x, max (x^2-2*p) 0 ∂(gaussianReal 0 1) := by
  let s := √(2*p+1)
  have hs2 : s^2 = 2*p+1 := Real.sq_sqrt (by linarith)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hi : Integrable (fun x : ℝ => max (x^2-2*p) 0) (gaussianReal 0 1) := by
    have h2 : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) :=
      (IsGaussian.memLp_id (gaussianReal 0 1) 2 (by simp)).integrable_sq
    exact (h2.sub (integrable_const _)).sup (integrable_const 0)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hi' : Integrable (fun x => gaussianPDFReal 0 1 x • max (x^2-2*p) 0) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hi
    have h1 := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hi
    simpa only [toReal_gaussianPDF] using h1
  have h0 (x : ℝ) : 0 ≤ gaussianPDFReal 0 1 x • max (x^2-2*p) 0 :=
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (le_max_right _ _)
  refine le_trans ?_ (setIntegral_le_integral (s := Icc s (s+1)) hi' (ae_of_all _ h0))
  have h1 := setIntegral_mono_on (μ := volume) (s := Icc s (s+1)) (f := fun _ => Real.exp (-2*p-2)/3)
    (integrableOn_const (by simp)) hi'.integrableOn measurableSet_Icc fun x hx => by
      have g1 : 1 ≤ max (x^2-2*p) 0 := le_max_of_le_left (by nlinarith [hx.1])
      have g2 : Real.exp (-2*p-2)/3 ≤ gaussianPDFReal 0 1 x := by
        rw [gaussianPDFReal]
        simp only [NNReal.coe_one,mul_one,sub_zero]
        have g3 : √(2*Real.pi) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.pi_le_four]⟩
        have g4 : 0 < √(2*Real.pi) := by positivity
        rw [div_eq_inv_mul]
        refine mul_le_mul (inv_anti₀ g4 g3) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        have : x^2 ≤ (s+1)^2 := pow_le_pow_left₀ (hs.trans hx.1) hx.2 2
        nlinarith [sq_nonneg (s-1)]
      exact g2.trans (le_mul_of_one_le_right (gaussianPDFReal_nonneg _ _ _) g1)
  simpa using h1

/-- At a horizon of order e^(3p) some choice of cuts pays for all prices. -/
theorem horizon (hp : 0 ≤ p) : ∃ K : ℕ, 0 < K ∧ (K:ℝ) ≤ 200*Real.exp (3*p) ∧ mean 0 p 0 K ≤ -1 := by
  let ε := Real.exp (-2*p-2)/3
  have hε : 0 < ε := by unfold ε; positivity
  let J := ⌈(p+1)/ε⌉₊
  have hJ : (p+1)/ε ≤ J := Nat.le_ceil _
  have hJ2 : (J:ℝ) < (p+1)/ε+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨3*J+1,by omega,?_,?_⟩
  · push_cast
    have e1 : (p+1)/ε = 3*Real.exp 2*((p+1)*Real.exp (2*p)) := by
      unfold ε
      rw [show -2*p-2 = -(2*p+2) by ring,Real.exp_neg,Real.exp_add]; field_simp
    have h1 : (p+1)*Real.exp (2*p) ≤ Real.exp (3*p) := by
      rw [show 3*p = p+2*p by ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp p) (Real.exp_pos _).le
    have h2 : Real.exp 2 ≤ 9 := by
      have := Real.exp_one_lt_three
      rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have h3 : 1 ≤ Real.exp (3*p) := Real.one_le_exp (by positivity)
    have h4 : 3*Real.exp 2*((p+1)*Real.exp (2*p)) ≤ 3*9*Real.exp (3*p) := by gcongr
    rw [e1] at hJ2
    linarith
  · have hi := integrable_finsetSum (μ := wiener) (Finset.range J) (f := fun j => gain p (3*j+1))
      fun j _ => (gain_law p (3*j+1)).1
    have h := integral_mono (value_int0 0 p (3*J+1)) ((integrable_const p).sub hi) fun W => by
      obtain ⟨l,hl,he⟩ := cut_large W hp J (3*J+1) le_rfl
      exact (value_le 0 p 0 W (by push_cast; exact hl)).trans he
    simp only [Pi.sub_apply] at h
    rw [integral_sub (integrable_const p) hi,integral_const,probReal_univ,one_smul,
      integral_finsetSum _ fun j _ => (gain_law p (3*j+1)).1] at h
    simp_rw [fun j => (gain_law p (3*j+1)).2] at h
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
    have h1 := mul_le_mul_of_nonneg_left (gauss_gain hp) (Nat.cast_nonneg (α := ℝ) J)
    have h2 := (div_le_iff₀ hε).mp hJ
    change mean 0 p 0 (3*J+1) ≤ _ at h
    change (J:ℝ)*ε ≤ _ at h1
    linarith

end OracleCount.WidthLog
