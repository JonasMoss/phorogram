module
public import WidthPower.Total
import SharpRisk.MassVar
import Mathlib.Tactic

/-! The limit of the expected loss for fitting powers other than one. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {f : ℝ → ℝ} {w Δ : ℕ → ℝ} {a p c δ U : ℝ} {n : ℕ}

theorem riskBounds_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L K : Ω → ℝ} {a b a' b' : ℝ}
    (h : RiskBounds μ L a b) (h' : RiskBounds μ K a' b') :
    RiskBounds μ (fun x => L x+K x) (a+a') (2*b+2*b') := by
  have hj := (h.int_sq.const_mul 2).add (h'.int_sq.const_mul 2)
  have hle (x) : (L x+K x)^2 ≤ 2*L x^2+2*K x^2 := by nlinarith [sq_nonneg (L x-K x)]
  have hi : Integrable (fun x => (L x+K x)^2) μ :=
    hj.mono' ((h.int.add h'.int).aestronglyMeasurable.pow 2) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
  refine ⟨h.int.add h'.int,?_,hi,(integral_mono hi hj hle).trans ?_⟩
  · rw [integral_add h.int h'.int]; exact add_le_add h.mean h'.mean
  · rw [integral_add' (h.int_sq.const_mul 2) (h'.int_sq.const_mul 2),integral_const_mul,
      integral_const_mul]
    linarith [h.second,h'.second]

theorem riskBounds_ind {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Set Ω} (hS : MeasurableSet S) {J : ℝ} (hJ : 1 ≤ J) (h : J^2*μ.real S ≤ 1) :
    RiskBounds μ (S.indicator fun _ => J) 1 1 := by
  have e : (fun x => (S.indicator (fun _ => J) x)^2) = S.indicator fun _ => J^2 := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  have h0 : 0 ≤ μ.real S := measureReal_nonneg
  refine ⟨(integrable_const _).indicator hS,?_,?_,?_⟩
  · rw [integral_indicator_const _ hS,smul_eq_mul]
    nlinarith [mul_nonneg h0 (by linarith : 0 ≤ J)]
  · rw [e]; exact (integrable_const _).indicator hS
  · rw [e,integral_indicator_const _ hS,smul_eq_mul,mul_comm]; exact h

/-- Heights of allowed bins are at most 1/w. -/
theorem loss_cap (hf : H1Density f) {v : ℝ} (hv : 0 < v) (hU : ∀ x, ext f x ≤ U) {B : Bins}
    (hB : Valid v B) (X : Fin n → ℝ) : histLoss f X B ≤ (1/v+U)^2 := by
  have hU0 : 0 ≤ U := (hf.dens.nonneg 0).trans (hU 0)
  rw [loss_Ico hf]
  have h := setIntegral_mono_on (loss_int hf hB.1 X)
    (integrableOn_const (C := (1/v+U)^2) (by simp)) measurableSet_Ico fun x hx => ?_
  · simpa using h
  obtain ⟨e,he,hx'⟩ := hB.1.covers x hx
  rw [hB.1.histogram_eq X he hx']
  have h1 : sampleHeight X e.1 e.2 ≤ 1/v :=
    div_le_div₀ zero_le_one (mass_bounds X _ _).2 hv (hB.2 e he)
  have h2 := height_nonneg (X := X) hv hB he
  have h3 := hf.dens.nonneg x
  have h4 := hU x
  have h5 : (0:ℝ) ≤ 1/v := by positivity
  exact sq_le_sq' (by linarith) (by linarith)

theorem cap_off [NeZero n] (hf : H1Density f) {v : ℝ} (hv : 0 < v) (hU : ∀ x, ext f x ≤ U)
    [IsProbabilityMeasure (densLaw f)] {X : Fin n → ℝ}
    (hX : ¬v/2 < discrepancy (densLaw f) X) : HeightCap X v (U+1) := by
  intro l r hl hr hlr
  have h1 : l ≤ r := by linarith
  have h2 := (abs_le.mp (sampleMass_sub_le_discrepancy (densLaw f) X h1)).2
  rw [← hf.law_ext,SharpRisk.densLaw_Ico hf.dens hl h1 hr,prim_sub hf.dens.cont,hf.law_ext] at h2
  have h3 := intervalIntegral.integral_mono_on h1 (hf.dens.cont.intervalIntegrable (μ := volume) l r)
    (intervalIntegrable_const (c := U)) fun x _ => hU x
  rw [intervalIntegral.integral_const,smul_eq_mul] at h3
  rw [sampleHeight,div_le_iff₀ (by linarith)]
  linarith

/-- The chance of an exceptional sample is smaller than any power of 1/n. -/
theorem rare_small (hc : 0 < c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, (4*(n:ℝ)^3)^2*(2*Real.exp (-2*(n:ℝ)*(w n/2)^2)) ≤ 1 := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 18 (c^2/8) (by positivity)).const_mul 32
  rw [mul_zero] at h1
  have h2 := h1.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [h2.eventually_le_const one_pos,eventually_gt_atTop 0,
    hw.eventually_const_lt (show c/2 < c by linarith)] with n hn hn0 hwn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  refine le_trans ?_ hn
  simp only [Function.comp_def]
  set x := (n:ℝ)^(1/3:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have e : x^3 = n := by
    unfold x; rw [← rpow_natCast,← rpow_mul hn'.le]; norm_num
  have e2 : x^(18:ℝ) = (n:ℝ)^6 := by
    rw [← e]
    calc
      _ = x^18 := by exact_mod_cast rpow_natCast x 18
      _ = _ := by ring
  rw [e2]
  have h3 : (c/2)^2 ≤ (x*w n)^2 := pow_le_pow_left₀ (by positivity) hwn.le 2
  have h4 : Real.exp (-2*(n:ℝ)*(w n/2)^2) ≤ Real.exp (-(c^2/8)*x) := by
    apply Real.exp_le_exp.mpr
    have : (n:ℝ)*w n^2 = x*(x*w n)^2 := by rw [← e]; ring
    nlinarith [mul_le_mul_of_nonneg_left h3 hx.le]
  have : 0 ≤ (n:ℝ)^6 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 this]

theorem loss_moments (hf : H1Density f) (h : Regime a p c w Δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ fit : (Fin n → ℝ) → Bins,
      Measurable (fun X => histLoss f X (fit X)) →
      (∀ X, NearMax (w n) (Δ n) (Extreme.Fast.criterion a p X) (fit X)) →
      RiskBounds (iidLaw (densLaw f) n) (scaledLoss f fit ((n:ℝ)^(2/3:ℝ))) M M := by
  classical
  obtain ⟨U,hU,hUb⟩ := dens_top hf
  obtain ⟨A,hA,hsc⟩ := h.scales
  obtain ⟨K,hK,hgap⟩ := crude_gap a p A (U+1) h.a0 h.p0 hA.le (by positivity)
  obtain ⟨V,hV,ε,hε,hnoise⟩ := h1_noise hf
  have hE : 0 ≤ h1Energy f := energy_nonneg _
  have hc := h.c0
  let u := 8*A*h1Energy f+2*K
  let q := 2/c
  have hu : 0 ≤ u := by unfold u; positivity
  have hq : 0 < q := by unfold q; positivity
  refine ⟨max (u+1*(2*q*V+1)) (2*u^2+2*1^2*(2*(4*q^2*V)+2*1)),le_max_of_le_left (by positivity),?_⟩
  filter_upwards [hsc,width_window hc hε h.width,rare_small hc h.width,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop U] with n hn hn2 hrare hnU fit hm hfit
  obtain ⟨hs,hw1,ht,-⟩ := hn
  obtain ⟨h2n,-,hwε,hnw,-,hrq⟩ := hn2
  have hw := hs.w0
  have hr := hs.r0
  have : NeZero n := ⟨by omega⟩
  have := hf.prob
  have := law_prob hf n
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨Y,hY,hall⟩ := hnoise n h2n _ hw hwε hnw
  rw [hf.law_ext] at hY hall
  set r := (n:ℝ)^(2/3:ℝ)
  let S := {X : Fin n → ℝ | w n/2 < discrepancy (densLaw f) X}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_discrepancy _)
  have hPS : (iidLaw (densLaw f) n).real S ≤ 2*Real.exp (-2*(n:ℝ)*(w n/2)^2) :=
    dkw (densLaw f) (by positivity)
  have hJ : 1 ≤ 4*(n:ℝ)^3 := by linarith [one_le_pow₀ hn1 (n := 3)]
  have hrn : r ≤ n := by
    simpa using rpow_le_rpow_of_exponent_le hn1 (by norm_num : (2/3:ℝ) ≤ 1)
  have hinv : 1/w n ≤ n := (div_le_iff₀ hw).mpr hnw
  have hbad := riskBounds_ind hS hJ ((mul_le_mul_of_nonneg_left hPS (by positivity)).trans hrare)
  have hY2 : RiskBounds (iidLaw (densLaw f) n) (fun X => 2*r*Y X) (2*q*V) (4*q^2*V) := by
    refine ⟨hY.int.const_mul _,?_,?_,?_⟩
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hY.mean (by positivity)).trans ?_
      rw [show 2*r*(V/(n*w n)) = 2*(r/(n*w n))*V by ring]
      gcongr
    · simp_rw [mul_pow]; exact hY.int_sq.const_mul _
    · simp_rw [mul_pow]
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hY.second (by positivity)).trans ?_
      rw [show 2^2*r^2*(V/(n*w n)^2) = 4*(r/(n*w n))^2*V by rw [div_pow]; ring]
      gcongr
  have henv := riskBounds_add hY2 hbad
  refine (moments_of_envelope (u := u) (v := 1) (hm.const_mul r).aestronglyMeasurable zero_le_one
    ?_ henv).mono (le_max_left _ _) (le_max_right _ _)
  filter_upwards [hall] with X hX
  refine ⟨mul_nonneg hr (histLoss_nonneg _ _ _),?_⟩
  have hB := hfit X
  have hY0 : 0 ≤ Y X := by
    obtain ⟨C,hC,hs',-⟩ := exists_fine hB.valid hw
    exact (Finset.sum_nonneg fun e he => div_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (hC.1.proper e he).2.1.le)).trans (hX C hC hs')
  change r*histLoss f X (fit X) ≤ _
  by_cases hXS : X ∈ S
  · rw [indicator_of_mem hXS]
    have h1 := loss_cap hf hw hUb hB.valid X
    have h2 : (1/w n+U)^2 ≤ (2*(n:ℝ))^2 := by
      have : 0 ≤ 1/w n := by positivity
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : r*histLoss f X (fit X) ≤ n*(2*(n:ℝ))^2 :=
      mul_le_mul hrn (h1.trans h2) (histLoss_nonneg _ _ _) (by positivity)
    have : 0 ≤ 2*r*Y X := by positivity
    linarith
  · rw [indicator_of_notMem hXS]
    have h1 := crude_loss (y := Y X) hf hs hB
      (fun C hC => hgap hs hw1 ht (cap_off hf hw hUb hXS) hC) hX
    unfold u; linarith

/-- Theorem 1 for every fitting power a ≥ 0: the scaled expected loss of any measurable
near-maximiser has the same limit as least squares. -/
theorem power_mise_limit (hf : H1Density f) (h : Regime a p c w Δ)
    {fit : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hm : ∀ᶠ n in atTop, Measurable fun X => histLoss f X (fit n X))
    (hfit : ∀ᶠ n in atTop, ∀ X, NearMax (w n) (Δ n) (Extreme.Fast.criterion a p X) (fit n X)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*mise f (fit n)) atTop (𝓝 (miseConstant f c p)) := by
  obtain ⟨M,hM,hmom⟩ := loss_moments hf h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η,hη,hclose⟩ := Local.mean_close (L := miseConstant f c p) hM (half_pos hε)
  filter_upwards [hmom,whp_total hf h (by positivity : 0 < ε/2/2) η hη,hm,hfit] with n h1 h2 h3 h4
  have := law_prob hf n
  have hbad := (measureReal_mono (μ := iidLaw (densLaw f) n) (s₁ := {X | ε/2/2 <
      |(n:ℝ)^(2/3:ℝ)*histLoss f X (fit n X)-miseConstant f c p|}) (fun X hX => ?_)
    (measure_ne_top _ _)).trans h2
  swap
  · exact fun hX' => (lt_of_lt_of_le hX (hX' _ (h4 X))).false
  have h5 := hclose (h1 _ h3 h4) (h3.const_mul _)
    (fun X => ⟨mul_nonneg (by positivity) (histLoss_nonneg _ _ _),le_rfl⟩)
    hbad
  rw [Real.dist_eq]
  unfold mise
  rw [← integral_const_mul]
  exact h5.trans_lt (by linarith)

/-- A fixed tolerance is allowed for fitting powers up to two. -/
theorem fixed_regime (ha : 0 ≤ a) (ha' : a ≤ 2) (hp : 0 ≤ p) (hc : 0 < c) (hd : 0 ≤ δ)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) : Regime a p c w (fun _ => δ) := by
  have h0 : Regime 1 p c w (fun _ => 0) :=
    ⟨zero_le_one,hp,hc,hw,fun _ => le_rfl,fun _ => by simp,fun h => (lt_irrefl _ h).elim⟩
  refine ⟨ha,hp,hc,hw,fun _ => hd,fun _ => by simpa using h0.width_zero.mul_const δ,fun _ => ⟨δ,?_⟩⟩
  filter_upwards [width_window hc one_pos hw] with n hn
  exact le_mul_of_one_le_right hd (one_le_rpow_of_pos_of_le_one_of_nonpos hn.2.1 hn.2.2.1 (by linarith))

/-- The rule of the entry, chosen from the sample alone, with a tolerance of one unit. -/
theorem powerEstimator_mise_limit (hf : H1Density f) (ha : 0 ≤ a) (ha' : a ≤ 2) (hc : 0 < c)
    (hp : 0 ≤ p) (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*mise f (Extreme.Fast.powerEstimator a w (fun _ => p) n))
      atTop (𝓝 (miseConstant f c p)) := by
  have h : ∀ᶠ n in atTop, _ := (width_window hc one_pos hw).mono fun n hn =>
    Extreme.Fast.powerEstimator_spec (price := fun _ => p) ha hn.2.1 hn.2.2.1 hp
  exact power_mise_limit hf (fixed_regime ha ha' hp hc zero_le_one hw)
    (h.mono fun n hn => by
      have h1 := Extreme.Fast.coded_realized_measurable hn.1 1 (ext f)
      simp_rw [fun X => Extreme.Fast.realized_one hf.dens.cont (hn.2 X).valid.1 X,← histLoss_ext] at h1
      exact h1) (h.mono fun n hn => hn.2)

end OracleCount.WidthPower
