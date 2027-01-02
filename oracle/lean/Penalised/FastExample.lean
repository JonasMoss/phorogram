module
public import Penalised.FastOptimum
public import Penalised.FastMoving
public import Penalised.FastSubMean
public import Penalised.FastLayout
public import H1Counts.Public
import Mathlib.Tactic

/-! The hypotheses `Model` of the fast-width theorems hold for every density
that is twice continuously differentiable, positive and without critical
points on [0,1], at every fitting power. In particular they hold for 1/2+x. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

variable {F P Q : ℝ → ℝ} {γ b H : ℝ}

/-- The derivative used by `Model`, set to zero off (0,1]. -/
def slope (F : ℝ → ℝ) : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (deriv F)

/-- Positive lower bound, upper bound and Lipschitz bound on [0,1]. -/
structure Tame (P : ℝ → ℝ) (b H : ℝ) : Prop where
  lo : ∀ x ∈ Icc (0:ℝ) 1, b ≤ P x
  hi : ∀ x ∈ Icc (0:ℝ) 1, P x ≤ H
  lip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |P x - P y| ≤ H*|x-y|

theorem Tame.mono (h : Tame P b H) {b' H' : ℝ} (hb : b' ≤ b) (hH : H ≤ H') : Tame P b' H' :=
  ⟨fun x hx => hb.trans (h.lo x hx), fun x hx => (h.hi x hx).trans hH,
    fun x hx y hy => (h.lip x hx y hy).trans (mul_le_mul_of_nonneg_right hH (abs_nonneg _))⟩

theorem tame (hP : ContDiffOn ℝ 1 P (Icc 0 1)) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < P x) :
    ∃ b H, 0 < b ∧ Tame P b H := by
  obtain ⟨K,hK⟩ := hP.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hP.continuousOn
  obtain ⟨M,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hP.continuousOn
  refine ⟨P m,max (P M) K,h0 m hm,fun x hx => hmin hx,
    fun x hx => (hmax hx).trans (le_max_left _ _),fun x hx y hy => ?_⟩
  have := hK.dist_le_mul x hx y hy
  rw [Real.dist_eq,Real.dist_eq] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

theorem Tame.osc (h : Tame P b H) (hH : 0 ≤ H) {S : Set ℝ} {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1)
    (hS : S ⊆ Icc l r) (hQ : ∀ x ∈ S, Q x = P x) :
    Bias.Oscillation Q S b H (r-l) 1 := by
  have sub : S ⊆ Icc (0:ℝ) 1 := hS.trans (Icc_subset_Icc hl hr)
  refine .inr ⟨fun x hx => by rw [hQ x hx]; exact h.lo x (sub hx),fun x hx y hy => ?_⟩
  rw [hQ x hx,hQ y hy,pow_one]
  refine (h.lip x (sub hx) y (sub hy)).trans (mul_le_mul_of_nonneg_left ?_ hH)
  rw [abs_le]
  constructor <;> linarith [(hS hx).1,(hS hx).2,(hS hy).1,(hS hy).2]

theorem slope_eq {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : slope F x = deriv F x :=
  indicator_of_mem hx _

theorem ext_deriv (hF : ContDiff ℝ 2 F) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (ext F) (slope F x) x := by
  rw [slope_eq (Ioo_subset_Ioc_self hx)]
  refine ((hF.differentiable (by norm_num)) x).hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact ext_eq (Ioo_subset_Icc_self hy)

theorem one_bin : FreePartition {((0:ℝ),(1:ℝ))} where
  proper := by simp
  knots := by simp
  covers x hx := ⟨(0,1),by simp,hx⟩
  sep := by simp

theorem psi_tame (hF : ContDiffOn ℝ 1 F (Icc 0 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < F x) : ContDiffOn ℝ 1 (Bias.psi γ ∘ F) (Icc 0 1) := by
  unfold Bias.psi Function.comp
  by_cases h : γ = 0
  · simp only [h, ↓reduceIte]
    exact contDiffOn_const.mul ((hF.log fun x hx => (hpos x hx).ne').add contDiffOn_const)
  · simp only [h, ↓reduceIte]
    exact (contDiffOn_const.mul ((contDiffOn_const.mul
      (hF.rpow_const_of_ne fun x hx => (hpos x hx).ne')).sub contDiffOn_const)).div_const _

/-- **The model hypotheses hold for one smooth slope.** -/
theorem model_of_slope (hF : ContDiff ℝ 2 F) (hγ : 0 ≤ γ)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < F x) (hne : ∀ x ∈ Icc (0:ℝ) 1, deriv F x ≠ 0)
    (hmass : (∫ x in (0:ℝ)..1, F x) = 1) :
    Nonempty (Model (ext F) (slope F) γ
      (∫ x in (0:ℝ)..1, F x^γ * ((deriv F x)^2/F x)^(1/3:ℝ))) := by
  have hF1 : ContDiffOn ℝ 1 F (Icc 0 1) := (hF.of_le (by norm_num)).contDiffOn
  have hD : ContDiffOn ℝ 1 (deriv F) (Icc 0 1) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (by simpa [one_add_one_eq_two] using hF)).2.2.contDiffOn
  have hrat : ContDiffOn ℝ 1 (fun x => (deriv F x)^2/F x) (Icc 0 1) :=
    (hD.pow 2).div hF1 fun x hx => (hpos x hx).ne'
  have hr0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < (deriv F x)^2/F x := fun x hx =>
    div_pos (by have := hne x hx; positivity) (hpos x hx)
  have h1 : H1Density F := ⟨(hF.of_le (by norm_num)).contDiffOn.absolutelyContinuousOnInterval,
    ((hF.continuous_deriv (by norm_num)).pow 2).intervalIntegrable _ _,
    fun x hx => (hpos x hx).le,hmass⟩
  have hdens := h1.dens
  have pw (c : ℝ) : ContDiffOn ℝ 1 (fun x => F x^c) (Icc 0 1) :=
    hF1.rpow_const_of_ne fun x hx => (hpos x hx).ne'
  have ps (c : ℝ) : ∀ x ∈ Icc (0:ℝ) 1, 0 < F x^c := fun x hx => rpow_pos_of_pos (hpos x hx) c
  have hsp : ContDiffOn ℝ 1 (fun x => ((deriv F x)^2/F x)^(1/3:ℝ)) (Icc 0 1) :=
    hrat.rpow_const_of_ne fun x hx => (hr0 x hx).ne'
  have hs0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < ((deriv F x)^2/F x)^(1/3:ℝ) :=
    fun x hx => rpow_pos_of_pos (hr0 x hx) _
  obtain ⟨b₀,H₀,h₀,t₀⟩ := tame hF1 hpos
  obtain ⟨b₁,H₁,h₁,t₁⟩ := tame (pw γ) (ps γ)
  obtain ⟨b₂,H₂,h₂,t₂⟩ := tame ((pw γ).pow 2) (fun x hx => pow_pos (ps γ x hx) 2)
  obtain ⟨b₃,H₃,h₃,t₃⟩ := tame (pw (γ-1)) (ps (γ-1))
  obtain ⟨b₄,H₄,h₄,t₄⟩ := tame (hD.pow 2) (fun x hx => by have := hne x hx; positivity)
  obtain ⟨b₅,H₅,h₅,t₅⟩ := tame hsp hs0
  obtain ⟨b₆,H₆,h₆,t₆⟩ := tame ((pw γ).mul hsp) (fun x hx => mul_pos (ps γ x hx) (hs0 x hx))
  -- one pair of constants for all factors
  obtain ⟨b,hb,hb1,i₀,i₁,i₂,i₃,i₄,i₅⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ b ≤ b₀ ∧ b ≤ b₁ ∧ b ≤ b₂ ∧
      b ≤ b₃ ∧ b ≤ b₄ ∧ b ≤ b₅ :=
    ⟨min 1 (min b₀ (min b₁ (min b₂ (min b₃ (min b₄ b₅))))),by positivity,by simp,by simp,
      by simp,by simp,by simp,by simp,by simp⟩
  obtain ⟨H,hH,j₀,j₁,j₂,j₃,j₄,j₅,j₆⟩ : ∃ H : ℝ, 0 < H ∧ H₀ ≤ H ∧ H₁ ≤ H ∧ H₂ ≤ H ∧ H₃ ≤ H ∧
      H₄ ≤ H ∧ H₅ ≤ H ∧ H₆ ≤ H :=
    ⟨max 1 (max H₀ (max H₁ (max H₂ (max H₃ (max H₄ (max H₅ H₆)))))),by positivity,by simp,
      by simp,by simp,by simp,by simp,by simp,by simp⟩
  replace t₀ := t₀.mono i₀ j₀
  replace t₁ := t₁.mono i₁ j₁
  replace t₂ := t₂.mono i₂ j₂
  replace t₃ := t₃.mono i₃ j₃
  replace t₄ := t₄.mono i₄ j₄
  replace t₅ := t₅.mono i₅ j₅
  replace t₆ := t₆.mono le_rfl j₆
  have ex : ∀ x ∈ Icc (0:ℝ) 1, ext F x = F x := fun x hx => ext_eq hx
  have epos : ∀ x ∈ Icc (0:ℝ) 1, 0 < ext F x := fun x hx => by rw [ex x hx]; exact hpos x hx
  have prof : ∀ x ∈ Ioc (0:ℝ) 1, Bias.profile (ext F) (slope F) γ x =
      F x^γ * ((deriv F x)^2/F x)^(1/3:ℝ) := fun x hx => by
    rw [Bias.profile,ex x (Ioc_subset_Icc_self hx),slope_eq hx]
  have speq : ∀ x ∈ Ioc (0:ℝ) 1, Bias.speed (ext F) (slope F) x =
      ((deriv F x)^2/F x)^(1/3:ℝ) := fun x hx => by
    rw [Bias.speed,ex x (Ioc_subset_Icc_self hx),slope_eq hx]
  have iprof : IntervalIntegrable (fun x => F x^γ * ((deriv F x)^2/F x)^(1/3:ℝ)) volume 0 1 :=
    (((pw γ).mul hsp).continuousOn.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have isp : IntervalIntegrable (fun x => ((deriv F x)^2/F x)^(1/3:ℝ)) volume 0 1 :=
    (hsp.continuousOn.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have ispeed : IntervalIntegrable (Bias.speed (ext F) (slope F)) volume 0 1 := by
    refine isp.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun x hx => (speq x ?_).symm
    rwa [uIoc_of_le zero_le_one] at hx
  have regular : Bias.Regular (ext F) (slope F) γ H H := by
    refine ⟨hdens.cont,epos,fun x hx => by rw [ex x hx]; exact t₁.hi x hx,fun x hx => ?_,?_⟩
    · rcases eq_or_lt_of_le hx.1 with rfl|h0
      · have : slope F 0 = 0 := indicator_of_notMem (by simp) _
        rw [Bias.profile,this]
        norm_num
        exact hH.le
      rw [prof x ⟨h0,hx.2⟩]
      exact t₆.hi x hx
    · refine iprof.congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun x hx => (prof x ?_).symm
      rwa [uIoc_of_le zero_le_one] at hx
  have oscs (e : ℝ × ℝ) (h0 : 0 ≤ e.1) (h1 : e.2 ≤ 1) :
      Bias.Oscillation (fun x => ext F x^γ) (Icc e.1 e.2) b H (e.2-e.1) 1 ∧
      Bias.Oscillation (fun x => (ext F x^γ)^2) (Icc e.1 e.2) b H (e.2-e.1) 1 ∧
      Bias.Oscillation (fun x => ext F x^(γ-1)) (Icc e.1 e.2) b H (e.2-e.1) 1 ∧
      Bias.Oscillation (fun x => slope F x^2) (Ioo e.1 e.2) b H (e.2-e.1) 1 ∧
      Bias.Oscillation (Bias.speed (ext F) (slope F)) (Ioo e.1 e.2) b H (e.2-e.1) 1 := by
    have s : ∀ x ∈ Icc e.1 e.2, x ∈ Icc (0:ℝ) 1 := fun x hx => ⟨h0.trans hx.1,hx.2.trans h1⟩
    have s' : ∀ x ∈ Ioo e.1 e.2, x ∈ Ioc (0:ℝ) 1 := fun x hx => ⟨h0.trans_lt hx.1,hx.2.le.trans h1⟩
    exact ⟨t₁.osc hH.le h0 h1 subset_rfl fun x hx => by simp only [ex x (s x hx)],
      t₂.osc hH.le h0 h1 subset_rfl fun x hx => by simp only [ex x (s x hx)],
      t₃.osc hH.le h0 h1 subset_rfl fun x hx => by simp only [ex x (s x hx)],
      t₄.osc hH.le h0 h1 Ioo_subset_Icc_self fun x hx => by simp only [slope_eq (s' x hx)],
      t₅.osc hH.le h0 h1 Ioo_subset_Icc_self fun x hx => speq x (s' x hx)⟩
  refine ⟨{
    dens := hdens
    power := hγ
    mass := ?_
    positive := ?_
    a := b, A := H, v := b, V := H, J := H, C := H
    a_pos := hb, A_pos := hH, v_pos := hb, V_nn := hH.le, J_nn := hH.le, C_nn := hH.le
    means := ?_
    weights := fun t ht => by rw [ex t ht]; exact ⟨t₁.lo t ht,t₁.hi t ht⟩
    lip := ?_
    regular := regular
    geometry := ?_
    modulus := ⟨∅,2,Bias.modulus_of_holder hb hH.le one_pos fun e he _ => ?_⟩
    layout := ⟨b,H,{(0,1)},2,Bias.layout_of_holder hb hH hH.le one_pos epos ?_ ispeed ?_ ?_⟩ }⟩
  · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => (prof x ?_).symm)
    rwa [uIoc_of_le zero_le_one] at hx
  · exact intervalIntegral.intervalIntegral_pos_of_pos_on iprof (fun x hx =>
      mul_pos (ps γ x (Ioo_subset_Icc_self hx)) (hs0 x (Ioo_subset_Icc_self hx))) one_pos
  · intro l r hl hlr hr
    have ii : IntervalIntegrable (ext F) volume l r := hdens.cont.intervalIntegrable _ _
    have hd : prim (ext F) r - prim (ext F) l = ∫ x in l..r, ext F x :=
      intervalIntegral.integral_interval_sub_left (hdens.cont.intervalIntegrable _ _)
        (hdens.cont.intervalIntegrable _ _)
    rw [hd]
    have lo := intervalIntegral.integral_mono_on hlr
      (intervalIntegrable_const (c := b)) ii fun x hx => by
        have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hl.trans hx.1,hx.2.trans hr⟩
        rw [ex x hx']; exact t₀.lo x hx'
    have hi := intervalIntegral.integral_mono_on hlr ii
      (intervalIntegrable_const (c := H)) fun x hx => by
        have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hl.trans hx.1,hx.2.trans hr⟩
        rw [ex x hx']; exact t₀.hi x hx'
    simp only [intervalIntegral.integral_const,smul_eq_mul] at lo hi
    constructor <;> linarith
  · intro l u hl hlu hu
    have hl' : l ∈ Icc (0:ℝ) 1 := ⟨hl,hlu.trans hu⟩
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hl.trans hlu,hu⟩
    rw [ex l hl',ex u hu']
    have := t₁.lip l hl' u hu'
    rwa [abs_sub_comm l u,abs_of_nonneg (sub_nonneg.mpr hlu)] at this
  · obtain ⟨K,hK⟩ := (psi_tame hF1 hpos).exists_lipschitzOnWith one_ne_zero
      (convex_Icc 0 1) isCompact_Icc
    refine ⟨_,_,∅,geometry_of_slopes (g := slope F) (k := b) (s := √b) hdens.cont hγ hb (sqrt_pos.mpr hb) epos
      (fun x hx => by rw [ex x hx]; exact t₃.lo x hx)
      (fun x hx y hy => by simpa only [Function.comp_apply,ex x hx,ex y hy] using hK hx hy) fun e he _ => .inr ?_⟩
    intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨he.1.trans_lt hx.1,hx.2.trans_le he.2.2⟩
    refine ⟨ext_deriv hF hx',?_⟩
    rw [sq_sqrt hb.le,slope_eq (Ioo_subset_Ioc_self hx')]
    exact t₄.lo x (Ioo_subset_Icc_self hx')
  · obtain ⟨_,h2,h3,h4,_⟩ := oscs e he.1 he.2.2
    exact ⟨fun x hx => ext_deriv hF ⟨he.1.trans_lt hx.1,hx.2.trans_le he.2.2⟩,h2,h3,h4⟩
  · exact ⟨one_bin,by simpa using hb1⟩
  · intro p hp x hx
    obtain rfl := Finset.mem_singleton.mp hp
    exact ext_deriv hF hx
  · intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    refine .inr ⟨fun x hx => ?_,fun e he => ?_⟩
    · rw [speq x (Ioo_subset_Ioc_self hx)]
      exact ⟨t₅.lo x (Ioo_subset_Icc_self hx),t₅.hi x (Ioo_subset_Icc_self hx)⟩
    · obtain ⟨h1,_,h3,h4,h5⟩ := oscs e he.1 he.2.2
      exact ⟨h1,h3,h4,h5⟩

/-- The limiting risk constant at evaluation power γ. -/
def fastConst (F : ℝ → ℝ) (γ : ℝ) :=
  (6:ℝ)^(-(1/3:ℝ)) * (∫ x in (0:ℝ)..1, F x^γ * ((deriv F x)^2/F x)^(1/3:ℝ)) / 2

theorem allocation_slope (F : ℝ → ℝ) (γ : ℝ) :
    allocation (ext F) (slope F) γ/2 = fastConst F γ := by
  unfold allocation fastConst
  congr 2
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
  rw [uIoc_of_le zero_le_one] at hx
  simp only [Bias.profile,ext_eq (Ioc_subset_Icc_self hx),slope_eq hx]

/-- Scaled expected loss at evaluation power γ of the sample-only estimator
with fitting power α, after mixing the heights with uniform mass 1/n. -/
def scaledRisk (F : ℝ → ℝ) (α γ : ℝ) (w price : ℕ → ℝ) (n : ℕ) :=
  (countScale (gap w) n)^2 * ∫ X, powerLoss γ (1/n) (ext F) X (powerEstimator α w price n X)
    ∂iidLaw (densLaw (ext F)) n

/-- **The jump at the critical price, for every smooth positive slope.**
With L = 2 log(n^{-1/3}/w) the scaled risk tends to C just above L and to 3C
just below it. It tends to C(s²+2/s) at qL with 1/2 < q < 1 and s³ = 2q-1, and to
infinity without a price. No nonnegative deterministic price does better than C. -/
theorem price_jump {α : ℝ} {w b : ℕ → ℝ} (hF : ContDiff ℝ 2 F) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < F x) (hne : ∀ x ∈ Icc (0:ℝ) 1, deriv F x ≠ 0)
    (hmass : (∫ x in (0:ℝ)..1, F x) = 1) (hw : Dense w) (hb : Margin w b) :
    Tendsto (scaledRisk F α γ w fun n => (1+b n)*gap w n) atTop (𝓝 (fastConst F γ)) ∧
    Tendsto (scaledRisk F α γ w fun n => (1-b n)*gap w n) atTop (𝓝 (3*fastConst F γ)) ∧
    (∀ q s : ℝ, 1/2 < q → q < 1 → 0 < s → 2*q-1 = s^3 →
      Tendsto (scaledRisk F α γ w fun n => q*gap w n) atTop (𝓝 (fastConst F γ*(s^2+2/s)))) ∧
    Tendsto (scaledRisk F α γ w fun _ => 0) atTop atTop ∧
    ∀ price : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ price n) → ∀ c < fastConst F γ,
      ∀ᶠ n in atTop, c < scaledRisk F α γ w price n := by
  obtain ⟨h⟩ := model_of_slope hF hα hpos hne hmass
  simp only [← allocation_slope]
  refine ⟨h.estimator_uniform_power hγ hw hb,?_,fun q s hq hq' hs he => ?_,
    h.zero_price hw hγ,fun price hp c hc => h.estimator_floor hw hγ hp hc⟩
  · rw [← mul_div_assoc]
    exact h.estimator_moving hw hγ hb hw.uniform_mix fun _ => rfl
  · exact h.estimator_subcritical hw hγ hq hq' hs he tendsto_const_nhds hw.uniform_mix fun _ => rfl

/-- Widths n^{-1/2} are admissible, so the regime is not empty. -/
theorem dense_half : Dense fun n : ℕ => (n:ℝ)^(-(1/2:ℝ)) := by
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨?_,?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  · refine (hl.const_mul_atTop (by norm_num : (0:ℝ) < 1/3)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [gap,← rpow_sub hn',log_rpow hn']
    ring
  · have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
    have h' := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨h',?_⟩)).congr' ?_
    · filter_upwards [eventually_gt_atTop 1] with n hn
      have hn' : (1:ℝ) < n := by exact_mod_cast hn
      have := log_pos hn'
      simp only [Function.comp_apply,mem_Ioi]
      positivity
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      simp only [Pi.inv_apply,Function.comp_apply,inv_div]
      congr 1
      nth_rw 2 [← rpow_one (n:ℝ)]
      rw [← rpow_add hn']
      norm_num

/-- **No hypotheses left.** The case f(x) = 1/2+x, w = n^{-1/2}, squared error, with
the explicit prices (1 ± √e)L of `sqrtMargin`. The constant is positive, so the
two risks differ. -/
theorem linear_jump :
    let F : ℝ → ℝ := fun x => 1/2+x
    let w : ℕ → ℝ := fun n => (n:ℝ)^(-(1/2:ℝ))
    0 < fastConst F 1 ∧
    Tendsto (scaledRisk F 1 1 w fun n => (1+sqrtMargin w n)*gap w n) atTop (𝓝 (fastConst F 1)) ∧
    Tendsto (scaledRisk F 1 1 w fun n => (1-sqrtMargin w n)*gap w n) atTop
      (𝓝 (3*fastConst F 1)) := by
  intro F w
  have hd (x : ℝ) : deriv F x = 1 := by simp [F]
  have hF : ContDiff ℝ 2 F := by fun_prop
  have hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < F x := fun x hx => by
    show (0:ℝ) < 1/2+x
    linarith [hx.1]
  have hne : ∀ x ∈ Icc (0:ℝ) 1, deriv F x ≠ 0 := fun x _ => by rw [hd]; norm_num
  have hmass : (∫ x in (0:ℝ)..1, F x) = 1 := by
    rw [intervalIntegral.integral_add (by simp) (by simp)]
    norm_num
  obtain ⟨h⟩ := model_of_slope hF zero_le_one hpos hne hmass
  have hj := price_jump (α := 1) (γ := 1) hF zero_le_one zero_le_one hpos hne hmass dense_half
    dense_half.sqrt_margin
  refine ⟨?_,hj.1,hj.2.1⟩
  have := h.positive
  unfold fastConst
  positivity

end OracleCount.Penalised.Extreme.Fast
