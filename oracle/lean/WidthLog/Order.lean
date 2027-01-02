module
public import WidthLog.Profile
public import Penalised.Positive
import Mathlib.Tactic

/-! The order of the best limit over all fixed widths and prices, for every density in H¹. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.WidthLog
open Penalised Penalised.Local

variable {f : ℝ → ℝ} {c p α β γ : ℝ}

/-- ∫ (f|f'|)^(2/3) -/
def steep (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, (f x*|deriv f x|)^(2/3:ℝ)

/-- ∫ f'² -/
def rough (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, deriv f x^2

/-- The three model terms of the loss per unit of length. -/
def model (α β γ θ : ℝ) : ℝ := α*θ^2+β*|θ|^(2/3:ℝ)+γ

theorem third_le (θ : ℝ) : |θ|^(2/3:ℝ) ≤ 1+θ^2 := by
  have h0 := abs_nonneg θ
  rcases le_total |θ| 1 with h|h
  · have := Real.rpow_le_one h0 h (by norm_num : (0:ℝ) ≤ 2/3)
    linarith [sq_nonneg θ]
  · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2/3:ℝ) ≤ (2:ℕ))
    rw [Real.rpow_natCast,sq_abs] at this
    linarith

theorem ae_flat (hf : H1Density f) : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), f x = 0 → deriv f x = 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (Measure.ae_ne volume (1:ℝ))]
    with x hx h1 h
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.lt_of_ne h1⟩
  have hmin : IsLocalMin f x := by
    filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with t ht
    exact h.trans_le (hf.nonneg t (Ioo_subset_Icc_self ht))
  exact hmin.deriv_eq_zero

theorem model_integral (hf : H1Density f) (hc : 0 < c) (α β γ : ℝ) :
    IntegrableOn (fun x => f x*model α β γ (localSlope f c x)) (Ioc 0 1) ∧
    (∫ x in Ioc (0:ℝ) 1, f x*model α β γ (localSlope f c x))/c =
      α*(c^2*rough f)+β*steep f+γ/c := by
  have hV := V_nonneg
  have i1 : IntegrableOn (fun x => f x*(localSlope f c x^2/2)) (Ioc 0 1) :=
    weighted_int hf c (F := fun θ => θ^2/2) (by fun_prop) (K := 0) fun θ => by
      rw [Real.norm_of_nonneg (by positivity)]; linarith [sq_nonneg θ]
  have i2 : IntegrableOn (fun x => f x*(|localSlope f c x|^(2/3:ℝ)/2)) (Ioc 0 1) :=
    weighted_int hf c (F := fun θ => |θ|^(2/3:ℝ)/2)
      ((measurable_norm.pow_const (2/3:ℝ)).div_const 2) (K := 1) fun θ => by
      rw [Real.norm_of_nonneg (by positivity)]; linarith [sq_nonneg θ,third_le θ]
  have i3 := density_int hf
  have e (x : ℝ) : f x*model α β γ (localSlope f c x) = 2*α*(f x*(localSlope f c x^2/2))+
      2*β*(f x*(|localSlope f c x|^(2/3:ℝ)/2))+γ*f x := by unfold model; ring
  have j12 : IntegrableOn (fun x => 2*α*(f x*(localSlope f c x^2/2))+
      2*β*(f x*(|localSlope f c x|^(2/3:ℝ)/2))) (Ioc 0 1) := (i1.const_mul _).add (i2.const_mul _)
  simp_rw [e]
  refine ⟨j12.add (i3.const_mul γ),?_⟩
  rw [integral_add j12 (i3.const_mul γ),integral_add (i1.const_mul _) (i2.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  have c3 : (c^(3/2:ℝ))^2 = c^3 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hc.le,← Real.rpow_natCast]; norm_num
  have e1 : (∫ x in Ioc (0:ℝ) 1, f x*(localSlope f c x^2/2)) = c^3/2*rough f := by
    rw [rough,intervalIntegral.integral_of_le zero_le_one,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_flat hf,ae_restrict_mem measurableSet_Ioc] with x h0 hx
    rcases (hf.nonneg x (Ioc_subset_Icc_self hx)).eq_or_lt with h|h
    · simp [h0 h.symm,← h]
    · simp only [localSlope]
      rw [div_pow,Real.sq_sqrt h.le,mul_pow,c3]; field_simp
  have e2 : (∫ x in Ioc (0:ℝ) 1, f x*(|localSlope f c x|^(2/3:ℝ)/2)) = c/2*steep f := by
    rw [steep,intervalIntegral.integral_of_le zero_le_one,← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rcases (hf.nonneg x (Ioc_subset_Icc_self hx)).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul,Real.zero_rpow (by norm_num),mul_zero]
    · have hs : 0 < √(f x) := Real.sqrt_pos.mpr h
      have hd := abs_nonneg (deriv f x)
      have g1 : |localSlope f c x| = c^(3/2:ℝ)*(|deriv f x|/√(f x)) := by
        rw [localSlope,abs_div,abs_mul,abs_of_pos hs,abs_of_nonneg (by positivity : 0 ≤ c^(3/2:ℝ))]
        ring
      have g2 : (c^(3/2:ℝ))^(2/3:ℝ) = c := by rw [← Real.rpow_mul hc.le]; norm_num
      have g3 : √(f x)^(2/3:ℝ) = f x^(1/3:ℝ) := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_mul h.le]; norm_num
      have g4 : f x = f x^(2/3:ℝ)*f x^(1/3:ℝ) := by rw [← Real.rpow_add h]; norm_num
      rw [g1,Real.mul_rpow (by positivity) (by positivity),g2,Real.div_rpow hd hs.le,g3,
        Real.mul_rpow h.le hd]
      have g5 : 0 < f x^(1/3:ℝ) := by positivity
      nth_rewrite 1 [g4]
      field_simp
  have e3 : (∫ x in Ioc (0:ℝ) 1, f x) = 1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]; exact hf.mass
  rw [e1,e2,e3]
  field_simp

theorem mise_ge (hf : H1Density f) (hc : 0 < c) (hp : 0 ≤ p)
    (h : ∀ θ, model α β γ θ ≤ lossConstant θ p) :
    α*(c^2*rough f)+β*steep f+γ/c ≤ miseConstant f c p := by
  obtain ⟨h1,h2⟩ := model_integral hf hc α β γ
  rw [← h2]
  exact div_le_div_of_nonneg_right (setIntegral_mono_on h1 (profileLoss_int hf c hp) measurableSet_Ioc
    fun x hx => mul_le_mul_of_nonneg_left (h _) (hf.nonneg x (Ioc_subset_Icc_self hx))) hc.le

theorem mise_le (hf : H1Density f) (hc : 0 < c) (hp : 0 ≤ p)
    (h : ∀ θ, lossConstant θ p ≤ model α β γ θ) :
    miseConstant f c p ≤ α*(c^2*rough f)+β*steep f+γ/c := by
  obtain ⟨h1,h2⟩ := model_integral hf hc α β γ
  rw [← h2]
  exact div_le_div_of_nonneg_right (setIntegral_mono_on (profileLoss_int hf c hp) h1 measurableSet_Ioc
    fun x hx => mul_le_mul_of_nonneg_left (h _) (hf.nonneg x (Ioc_subset_Icc_self hx))) hc.le

/-- Hölder: the ratio in the logarithm is at least one. -/
theorem steep_le (hf : H1Density f) (hne : Nonconstant f) :
    0 < rough f ∧ 0 < steep f ∧ steep f ≤ rough f^(1/3:ℝ) := by
  have hI : 0 < steep f := factor_pos hf hne
  have key (m : ℝ) (hm : 0 < m) : steep f ≤ rough f/(3*m^2)+2*m/3 := by
    have h1 := (model_integral hf one_pos (1/(3*m^2)) 0 (2*m/3)).1
    have h2 := (model_integral hf one_pos 0 1 0).1
    have h := setIntegral_mono_on h2 h1 measurableSet_Ioc fun x hx => by
      refine mul_le_mul_of_nonneg_left ?_ (hf.nonneg x (Ioc_subset_Icc_self hx))
      unfold model
      generalize localSlope f 1 x = θ
      let y := |θ|^(2/3:ℝ)
      have hy : 0 ≤ y := by unfold y; positivity
      have hy3 : y^3 = θ^2 := by
        unfold y
        rw [← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _),← sq_abs θ,← Real.rpow_natCast]
        norm_num
      rw [← hy3]
      change 0*y^3+1*y+0 ≤ 1/(3*m^2)*y^3+0*y+2*m/3
      have e : 1/(3*m^2)*y^3+2*m/3-y = (y-m)^2*(y+2*m)/(3*m^2) := by field_simp; ring
      have : 0 ≤ (y-m)^2*(y+2*m)/(3*m^2) := by positivity
      linarith
    have g1 := (model_integral hf one_pos (1/(3*m^2)) 0 (2*m/3)).2
    have g2 := (model_integral hf one_pos 0 1 0).2
    rw [div_one] at g1 g2
    rw [g1,g2] at h
    have e : 1/(3*m^2)*(1^2*rough f)+0*steep f+2*m/3/1 = rough f/(3*m^2)+2*m/3 := by ring
    rw [e] at h; linarith
  have hJ0 : 0 ≤ rough f := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hJ : 0 < rough f := by
    rcases hJ0.eq_or_lt with h|h
    · have := key (steep f) hI
      rw [← h,zero_div] at this; linarith
    · exact h
  refine ⟨hJ,hI,(key (rough f^(1/3:ℝ)) (by positivity)).trans_eq ?_⟩
  have h3 : (rough f^(1/3:ℝ))^3 = rough f := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hJ0]; norm_num
  have h0 : 0 < rough f^(1/3:ℝ) := by positivity
  nth_rewrite 1 [← h3]
  field_simp; ring

/-- The logarithm of e J^(1/3)/I. -/
def logRatio (f : ℝ → ℝ) : ℝ := Real.log (Real.exp 1*rough f^(1/3:ℝ)/steep f)

theorem logRatio_facts (hf : H1Density f) (hne : Nonconstant f) :
    1 ≤ logRatio f ∧ steep f = rough f^(1/3:ℝ)*Real.exp (1-logRatio f) := by
  obtain ⟨hJ,hI,h⟩ := steep_le hf hne
  have h0 : 0 < rough f^(1/3:ℝ) := by positivity
  constructor
  · rw [logRatio,Real.le_log_iff_exp_le (by positivity),le_div_iff₀ hI]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  · rw [Real.exp_sub,logRatio,Real.exp_log (by positivity)]; field_simp

/-- A lower bound that holds at every width and price. -/
theorem order_lower : ∃ b : ℝ, 0 < b ∧ ∀ f : ℝ → ℝ, H1Density f → Nonconstant f →
    ∀ c p : ℝ, 0 < c → 0 ≤ p → b*(steep f*logRatio f^(2/3:ℝ)) ≤ miseConstant f c p := by
  obtain ⟨b₁,hb₁,h₁⟩ := price_cost
  obtain ⟨b₂,hb₂,h₂⟩ := noise_cost
  let b₃ := (b₂^2/12)^(1/3:ℝ)
  have hb₃ : 0 < b₃ := by unfold b₃; positivity
  have b₃3 : b₃^3 = b₂^2/12 := by
    unfold b₃; rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
  let b := min (b₁*(1/4:ℝ)^(2/3:ℝ)) (b₃/2)
  refine ⟨b,by unfold b; positivity,fun f hf hne c p hc hp => ?_⟩
  obtain ⟨hJ,hI,-⟩ := steep_le hf hne
  obtain ⟨hL,he⟩ := logRatio_facts hf hne
  set Λ := logRatio f
  set S := steep f
  set J := rough f
  set L := miseConstant f c p
  have hΛ : 0 < Λ := by linarith
  have hpos : 0 ≤ S*Λ^(2/3:ℝ) := by positivity
  rcases le_total (Λ/4) p with h|h
  · have g := mise_ge hf hc hp (α := 0) (β := b₁*p^(2/3:ℝ)) (γ := 0) fun θ => by
      have := h₁ θ p hp; unfold model; linarith
    have g1 : (1/4:ℝ)^(2/3:ℝ)*Λ^(2/3:ℝ) ≤ p^(2/3:ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hΛ.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have g2 := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ b₁*S)
    have g3 := mul_le_mul_of_nonneg_right (min_le_left (b₁*(1/4:ℝ)^(2/3:ℝ)) (b₃/2)) hpos
    change _ ≤ L at g
    rw [zero_mul,zero_div,zero_add,add_zero] at g
    change b*_ ≤ _ at g3
    change b₁*p^(2/3:ℝ)*S ≤ L at g
    linarith
  · have g1 := mise_ge hf hc hp (α := 1/12) (β := 0) (γ := 0) fun θ => by
      have := loss_bias θ hp; unfold model; linarith
    have g2 := mise_ge hf hc hp (α := 0) (β := 0) (γ := b₂*Real.exp (-3*p)) fun θ => by
      have := h₂ θ p hp; unfold model; linarith
    change _ ≤ L at g1 g2
    change 1/12*(c^2*J)+0*S+0/c ≤ L at g1
    rw [zero_mul,zero_mul,zero_add,zero_add] at g2
    rw [zero_mul,zero_div,add_zero,add_zero] at g1
    set E := b₂*Real.exp (-3*p)
    have hE : 0 < E := by unfold E; positivity
    have hL0 : 0 < L := (by positivity : 0 < E/c).trans_le g2
    have g3 : J*E^2/12 ≤ L^3 := by
      calc
        _ = 1/12*(c^2*J)*(E/c)^2 := by field_simp
        _ ≤ L*L^2 := mul_le_mul g1 (pow_le_pow_left₀ (by positivity) g2 2) (by positivity) hL0.le
        _ = _ := by ring
    have hJ3 : (J^(1/3:ℝ))^3 = J := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hJ.le]; norm_num
    have g4 : J^(1/3:ℝ)*b₃*Real.exp (-Λ/2) ≤ L := by
      refine le_of_pow_le_pow_left₀ three_ne_zero hL0.le (le_trans ?_ g3)
      rw [mul_pow,mul_pow,hJ3,b₃3,← Real.exp_natCast_mul]
      have g5 : Real.exp (((3:ℕ):ℝ)*(-Λ/2)) ≤ Real.exp (-3*p)^2 := by
        rw [← Real.exp_natCast_mul]
        exact Real.exp_le_exp.mpr (by push_cast; linarith)
      have e : J*E^2/12 = J*(b₂^2/12)*Real.exp (-3*p)^2 := by unfold E; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left g5 (by positivity)
    have g6 : Λ^(2/3:ℝ) ≤ 2*Real.exp (Λ/2-1) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (2/3:ℝ) ≤ 1)
      rw [Real.rpow_one] at h1
      have := Real.add_one_le_exp (Λ/2-1)
      linarith
    have g7 : S*Λ^(2/3:ℝ) ≤ 2*(J^(1/3:ℝ)*Real.exp (-Λ/2)) := by
      have e : S*(2*Real.exp (Λ/2-1)) = 2*(J^(1/3:ℝ)*Real.exp (-Λ/2)) := by
        rw [he,show -Λ/2 = (1-Λ)+(Λ/2-1) by ring,Real.exp_add]; ring
      rw [← e]
      exact mul_le_mul_of_nonneg_left g6 hI.le
    have g8 := mul_le_mul_of_nonneg_right (min_le_right (b₁*(1/4:ℝ)^(2/3:ℝ)) (b₃/2)) hpos
    change b*_ ≤ _ at g8
    have g9 := mul_le_mul_of_nonneg_left g7 (by positivity : 0 ≤ b₃/2)
    linarith

/-- One explicit width and price attain the order. -/
theorem order_upper : ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ f : ℝ → ℝ, H1Density f → Nonconstant f →
    miseConstant f √(steep f/rough f) (d*logRatio f) ≤ B*(steep f*logRatio f^(2/3:ℝ)) := by
  obtain ⟨d,K,hd,hK,h⟩ := loss_up
  let q := 3/(2*d)
  have hq : 0 < q := by unfold q; positivity
  refine ⟨q,1/3+7/3*q^(2/3:ℝ)+K,hq,by positivity,fun f hf hne => ?_⟩
  obtain ⟨hJ,hI,-⟩ := steep_le hf hne
  obtain ⟨hL,he⟩ := logRatio_facts hf hne
  set Λ := logRatio f
  set S := steep f
  set J := rough f
  have hΛ : 0 < Λ := by linarith
  let c := √(S/J)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c^2 = S/J := Real.sq_sqrt (by positivity)
  have g := mise_le hf hc (by positivity : 0 ≤ q*Λ) (α := 1/3) (β := 7/3*(q*Λ)^(2/3:ℝ))
    (γ := K*Real.exp (-d*(q*Λ))) fun θ => by
      have := h θ (q*Λ) (by positivity); unfold model; linarith
  refine g.trans ?_
  change 1/3*(c^2*J)+7/3*(q*Λ)^(2/3:ℝ)*S+K*Real.exp (-d*(q*Λ))/c ≤ _
  have e1 : c^2*J = S := by rw [hc2]; field_simp
  have e2 : Real.exp (-d*(q*Λ)) = Real.exp (-Λ/2)^3 := by
    rw [← Real.exp_natCast_mul]; congr 1; unfold q; push_cast; field_simp
  have h1 : Real.exp (-Λ/2)^3 ≤ S*c := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow,hc2]
    have hJ3 : (J^(1/3:ℝ))^3 = J := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hJ.le]; norm_num
    have e : S^2*(S/J) = Real.exp (1-Λ)^3 := by
      rw [show S^2*(S/J) = S^3/J by ring,he,mul_pow,hJ3]; field_simp
    rw [e,← pow_mul,← Real.exp_natCast_mul,← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have h2 : K*Real.exp (-d*(q*Λ))/c ≤ K*S := by
    rw [e2,div_le_iff₀ hc,mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hK.le
  have h3 : 1 ≤ Λ^(2/3:ℝ) := Real.one_le_rpow hL (by norm_num)
  have h4 : S ≤ S*Λ^(2/3:ℝ) := le_mul_of_one_le_right hI.le h3
  rw [e1,Real.mul_rpow hq.le hΛ.le]
  have h5 := mul_le_mul_of_nonneg_left h4 hK.le
  linarith

/-- **The order of the best constant.** With I = ∫(f|f'|)^(2/3) and J = ∫f'², the least limit of the
scaled risk over all widths c n^(-1/3) and fixed prices is of order I (log(e J^(1/3)/I))^(2/3),
with absolute constants, for every nonconstant density in H¹[0,1]. -/
theorem bestMise_order : ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ f : ℝ → ℝ, H1Density f → Nonconstant f →
    b*(steep f*Real.log (Real.exp 1*rough f^(1/3:ℝ)/steep f)^(2/3:ℝ)) ≤ bestMise f ∧
    bestMise f ≤ B*(steep f*Real.log (Real.exp 1*rough f^(1/3:ℝ)/steep f)^(2/3:ℝ)) := by
  obtain ⟨b,hb,h1⟩ := order_lower
  obtain ⟨d,B,hd,hB,h2⟩ := order_upper
  refine ⟨b,B,hb,hB,fun f hf hne => ?_⟩
  change b*(steep f*logRatio f^(2/3:ℝ)) ≤ bestMise f ∧
    bestMise f ≤ B*(steep f*logRatio f^(2/3:ℝ))
  have hlow (z : {z : ℝ × ℝ // 0 < z.1 ∧ 0 ≤ z.2}) :
      b*(steep f*logRatio f^(2/3:ℝ)) ≤ miseConstant f z.1.1 z.1.2 := h1 f hf hne _ _ z.2.1 z.2.2
  refine ⟨le_ciInf hlow,?_⟩
  obtain ⟨hJ,hI,-⟩ := steep_le hf hne
  obtain ⟨hL,-⟩ := logRatio_facts hf hne
  have hbd : BddBelow (range fun z : {z : ℝ × ℝ // 0 < z.1 ∧ 0 ≤ z.2} => miseConstant f z.1.1 z.1.2) :=
    ⟨_,forall_mem_range.mpr hlow⟩
  have hc : 0 < √(steep f/rough f) := Real.sqrt_pos.mpr (div_pos hI hJ)
  have hp : 0 ≤ d*logRatio f := mul_nonneg hd.le (by linarith)
  exact (ciInf_le hbd ⟨(√(steep f/rough f),d*logRatio f),hc,hp⟩).trans (h2 f hf hne)

end OracleCount.WidthLog
