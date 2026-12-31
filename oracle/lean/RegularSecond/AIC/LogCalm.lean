module
public import RegularSecond.AIC.LogGap

/-! # One event for the whole likelihood search, and orders of magnitude
See oracle/notes/regular-ranking.md sections 13.1 and 15.15. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n : ℕ} {c C F : ℝ} {X : Fin n → ℝ}

/-- The order of the best fixed risk. -/
def order (n : ℕ) := (n:ℝ)^(1/3:ℝ)/n

theorem order_pos (hn : 0 < n) : 0 < order n := by unfold order; positivity

theorem order_log (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, order n * log n ^ k ≤ ε := by
  filter_upwards [log_pow_le k (1/ε) (by norm_num : (0:ℝ) < 2/3),eventually_gt_atTop 0]
    with n h hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  rw [one_div,inv_mul_le_iff₀ he] at h
  rw [order,div_mul_eq_mul_div,div_le_iff₀ np]
  calc _ ≤ (n:ℝ)^(1/3:ℝ)*(ε*(n:ℝ)^(2/3:ℝ)) := by gcongr
    _ = ε*((n:ℝ)^(1/3:ℝ)*(n:ℝ)^(2/3:ℝ)) := by ring
    _ = _ := by rw [← rpow_add np]; norm_num

theorem order_cube (hn : 0 < n) : order n * (n:ℝ)^(2/3:ℝ) = 1 := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  rw [order,div_mul_eq_mul_div,← rpow_add np]
  rw [show (1/3:ℝ)+2/3 = 1 by norm_num,rpow_one,div_self np.ne']

theorem scale_order (hf : UnitH1 f f') {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, unitScale f f' n ≤ ε * order n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  set M := (slopeEnergy f'/6)^(1/3:ℝ)
  have hM : 0 < M := by unfold M; positivity
  filter_upwards [scale_small hf (show 0 < ε/(3/2*M) by positivity)] with n h
  refine h.trans (le_of_eq ?_)
  rw [floorRisk,bestCount_eq hA,order]
  change ε/(3/2*M)*(3/2*(M*_)/_) = _
  field_simp

theorem rate_log (hf : UnitH1 f f') {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, tiltRate f f' n * log n ≤ ε := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  set M := (slopeEnergy f'/6)^(1/3:ℝ)
  have hM : 0 < M := by unfold M; positivity
  set z := √(∫ x in (0:ℝ)..1, f x ^ 2)
  have hz : 0 < z := norm_pos_of hf
  filter_upwards [log_pow_le 3 (z^2/(ε^2*M)) (by norm_num : (0:ℝ)<1/3),
    log_pow_le 0 M (by norm_num : (0:ℝ)<2/3),
    (tendsto_bestCount hA).eventually_ge_atTop 1,log_ge 1,eventually_gt_atTop 0]
    with n h h' h1 hl hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have bp : 0 < bestCount f' n := by linarith
  have be : bestCount f' n = M*(n:ℝ)^(1/3:ℝ) := bestCount_eq hA n
  have le : bestCount f' n ≤ n := by
    rw [be]
    rw [pow_zero,mul_one] at h'
    calc _ ≤ (n:ℝ)^(2/3:ℝ)*(n:ℝ)^(1/3:ℝ) := by gcongr
      _ = _ := by rw [← rpow_add np]; norm_num
  have lg : log (bestCount f' n) ≤ log n := log_le_log bp le
  have lg0 := log_nonneg h1
  have eq : tiltRate f f' n = z*√(bestCount f' n * log (bestCount f' n))/bestCount f' n := by
    unfold tiltRate unitScale
    field_simp
    exact mul_comm _ _
  apply le_of_sq_le_sq _ he.le
  rw [eq,mul_pow,div_pow,mul_pow,sq_sqrt (mul_nonneg bp.le lg0)]
  have e2 : z^2*(bestCount f' n*log (bestCount f' n))/bestCount f' n^2*log n^2 =
      z^2*log (bestCount f' n)*log n^2/bestCount f' n := by field_simp
  rw [e2,div_le_iff₀ bp]
  calc
    _ ≤ z^2*log n*log n^2 := by gcongr
    _ = (ε^2*M)*(z^2/(ε^2*M)*log n^3) := by field_simp
    _ ≤ (ε^2*M)*(n:ℝ)^(1/3:ℝ) := by gcongr
    _ = _ := by rw [be]; ring

theorem off_menu (hn : 2 ≤ n) (hl : 1 ≤ log (n:ℝ)) (hm : 0 < m) (h : m ∉ menu n) :
    (order n * log n^2 ≤ 1/(m:ℝ)^2 ∧ (m:ℝ)/n ≤ order n) ∨ order n * log n ≤ (m:ℝ)/n := by
  have np : (0:ℝ) < n := by positivity
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  set x := (n:ℝ)^(1/3:ℝ)
  have xp : 0 < x := by unfold x; positivity
  have e : x^3 = n := by
    unfold x; rw [← rpow_natCast,← rpow_mul np.le]; norm_num
  by_cases a : x/log n ≤ m
  · right
    have b : x*log n < m := not_le.mp fun b => h ⟨a,b⟩
    rw [order,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right b.le np.le
  · left
    have b : (m:ℝ)*log n ≤ x := ((lt_div_iff₀ (by linarith)).mp (not_le.mp a)).le
    constructor
    · rw [order,le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
        div_le_one np]
      change x*log n^2*(m:ℝ)^2 ≤ _
      calc _ = x*((m:ℝ)*log n)^2 := by ring
        _ ≤ x*x^2 := by gcongr
        _ = n := by rw [← e]; ring
    · exact div_le_div_of_nonneg_right (by nlinarith) np.le

/-- Everything the likelihood argument uses about one sample. -/
structure Calm (f f' : ℝ → ℝ) (C : ℝ) (n : ℕ) (X : Fin n → ℝ) : Prop where
  inside : Inside X
  spread : ∀ m : ℕ, 0 < m → m ≤ n^4 →
    |chi f m X - m/n| ≤ C*(unitScale f f' n + tiltRate f f' n*(m/n))
  drift : ∀ m : ℕ, 0 < m → m ≤ n^4 →
    |slant f m X| ≤ C*(unitScale f f' n +
      tiltRate f f' n*OracleCount.RegularSecond.bias f (1/m) 0)
  cell : ∀ m : ℕ, 0 < m → m ≤ n^4 → ∀ j ∈ range m,
    xi f m X j ^ 2 ≤ 4*(n*pr f m j + 4*(20*log n))*(20*log n)
  entropy : |entropic f X - ∫ x in (0:ℝ)..1, f x * log (f x)| ≤ C*√(log n/n)
  close : ∀ m ∈ menu n, close f m X

theorem Strong.of_ae {P : ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (h : ∀ n, ∀ᵐ X ∂sampleLaw f n, P n X) : Strong f P := by
  refine ⟨1,one_pos,.of_forall fun n => ?_⟩
  have : (sampleLaw f n).real {X | ¬ P n X} = 0 := by
    rw [measureReal_def,ae_iff.mp (h n),ENNReal.toReal_zero]
  rw [this]; positivity

theorem calm_strong (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∃ C : ℝ, 0 < C ∧ Strong f (Calm f f' C) := by
  obtain ⟨A,hA,a⟩ := chi_control hf hc hb
  obtain ⟨B,hB,b⟩ := slant_control hf hc hb
  obtain ⟨D,hD,d⟩ := entropy_control hf hc hb
  have e : Strong f fun n X => ∀ m ∈ menu n, close f m X := by
    refine ⟨2,two_pos,?_⟩
    filter_upwards [all_close hf hc hb,eventually_ge_atTop 1] with n h hn
    have := hf.isProbability_sample n
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine le_trans (le_of_eq ?_) (h.trans (show 2/(n:ℝ)^18 ≤ 2/(n:ℝ)^12 by gcongr; norm_num))
    congr 1
    ext X
    simp
  have all := ((((Strong.of_ae hf.ae_mem).combine hf a).combine hf b).combine hf
    (cell_control hf)).combine hf (d.combine hf e)
  refine ⟨A+B+D,by positivity,all.mono hf ?_⟩
  filter_upwards [unitScale_pos hf,rate_small hf one_pos] with n hg ha
  refine .of_forall fun X h => ?_
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5,h6⟩ := h
  refine ⟨h1,fun m hm hm' => (h2 m hm hm').trans ?_,fun m hm hm' => (h3 m hm hm').trans ?_,
    h4,h5.trans ?_,h6⟩
  · have := ha.1
    gcongr; linarith
  · refine mul_le_mul_of_nonneg_right (by linarith)
      (add_nonneg hg.le (mul_nonneg ha.1.le (bias_nonneg _ _ _)))
  · gcongr; linarith

/-- The two notions of bias have the same order. -/
theorem bias_compare (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hF : 1 ≤ F) (hB : ∀ y, f y ≤ F) (hm : 0 < m) :
    c/(4*F^2) * OracleCount.RegularSecond.bias f (1/m) 0 ≤ bias f m := by
  have H : 0 < (1:ℝ)/m := by positivity
  have cF : c ≤ F := (hb 1 (by simp)).trans (hB 1)
  let g := avg f (1/m) 0
  have ig : Integrable g := integrable_avg H hf.integrable
  have il : Integrable (fun x => f x * logResidual f m x) := by
    refine (hf.integrable.mul_const (F/c)).mono'
      (hf.measurable.mul (measurable_residual hf m)).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul,norm_of_nonneg (hf.nonneg x)]
    exact mul_le_mul_of_nonneg_left (residual_le hf hc hb hB hm x).1 (hf.nonneg x)
  have i2 := (hf.memLp.sub (memLp_avg (a := 0) H hf.memLp)).integrable_sq
  have e : (∫ x, f x * logResidual f m x) = bias f m := by
    rw [hf.integral_eq (g := fun y => f y * logResidual f m y) (by intro y hy; simp [hy])]
    exact (mean_bias hf hc hb hm).1
  have e' : (∫ x, (f x * logResidual f m x - (f x - g x))) = bias f m := by
    have : (∫ x, (f x - g x)) = 0 := by
      rw [integral_sub hf.integrable ig,integral_avg H hf.integrable,sub_self]
    have a := integral_sub il (hf.integrable.sub ig)
    simp only [Pi.sub_apply] at a
    rw [a,this,sub_zero,e]
  rw [← e',OracleCount.RegularSecond.bias,← integral_const_mul]
  refine integral_mono_ae (i2.const_mul _) (il.sub (hf.integrable.sub ig)) ?_
  have : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with x h0
  change c/(4*F^2)*(f x - g x)^2 ≤ f x * logResidual f m x - (f x - g x)
  have F2 : (1:ℝ) ≤ F^2 := one_le_pow₀ hF
  by_cases hx : x ∈ Set.Ioc (0:ℝ) 1
  · obtain ⟨a,b,_⟩ := avg_bounds hf hb hB hm hx
    have fp := hc.trans_le (hb x hx)
    have gp := hc.trans_le a
    have w := forward_lower (L := F/c) fp gp ((one_le_div hc).mpr cF) (b.trans (by
      rw [div_mul_eq_mul_div,le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left (hb x hx) (by linarith)))
    have u : f x * logResidual f m x - (f x - g x) = forward (f x) (g x) := by
      unfold forward logResidual; ring
    rw [u]
    refine le_trans ?_ w
    rw [show (g x - f x)^2 = (f x - g x)^2 by ring,div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have q : 4*(F/c)*f x*c ≤ 4*F^2 := by
      rw [show 4*(F/c)*f x*c = 4*F*f x by field_simp]
      nlinarith [hB x]
    calc c*(f x-g x)^2*(4*(F/c)*f x) = (f x-g x)^2*(4*(F/c)*f x*c) := by ring
      _ ≤ _ := by gcongr
  · rw [residual_zero hf hm hx]
    have f0 : f x = 0 := by
      apply hf.outside
      intro h
      exact hx ⟨lt_of_le_of_ne h.1 (Ne.symm h0),h.2⟩
    have g0 : 0 ≤ g x := div_nonneg (integral_nonneg hf.nonneg) H.le
    have gF : g x ≤ F := by
      unfold g avg mass
      apply (div_le_iff₀ H).mpr
      refine (setIntegral_mono hf.integrable.integrableOn
        (integrableOn_const (volume_cell_ne_top _)) hB).trans_eq ?_
      rw [setIntegral_const, volume_cell H,smul_eq_mul,mul_comm]
    rw [f0,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg g0 (sub_nonneg.mpr gF),mul_le_mul cF gF g0 (by linarith : 0 ≤ F)]

/-- Relative size of the empirical masses. -/
theorem Calm.ratio (h : Calm f f' C n X) (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hn : 2 ≤ n) (hm : 0 < m) (hm' : m ≤ n^4) :
    ∀ j ∈ range m, masses (data m X) j ≤ (2+100/c*(m/n*log n))*pr f m j := by
  intro j hj
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have lp := log_pos h1
  have l := (div_le_iff₀ mp).mp (pr_lower hf hb hm hj)
  have pp := hf.pr_nonneg m j
  have b := h.cell m hm hm' j hj
  set x := 20*log n
  have xp : 0 < x := by unfold x; positivity
  have b' : xi f m X j ≤ n*pr f m j + 5*x := by
    apply (abs_le_of_sq_le_sq' _ (by positivity)).2
    nlinarith [mul_nonneg np.le pp,sq_nonneg ((n:ℝ)*pr f m j - x)]
  have e : masses (data m X) j = pr f m j + xi f m X j/n := by
    simp only [masses,data,dite_eq_left (mem_range.mp hj),xi]
    field_simp; ring
  rw [e]
  have d : xi f m X j/n ≤ pr f m j + 5*x/n := by
    rw [div_le_iff₀ np,add_mul,div_mul_cancel₀ _ np.ne']; linarith
  have d' : 5*x/n ≤ 100/c*(m/n*log n)*pr f m j := by
    unfold x
    rw [show 100/c*((m:ℝ)/n*log n)*pr f m j = (pr f m j*m)*(100/c*log n)/n by ring]
    apply div_le_div_of_nonneg_right _ np.le
    calc _ = c*(100/c*log n) := by field_simp; ring
      _ ≤ _ := by gcongr
  linarith

/-- Up to a small multiple of n/log n all relative errors are at most 1/64. -/
theorem Calm.small (h : Calm f f' C n X) (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hn : 2 ≤ n) (hm : 0 < m) (hm' : m ≤ n^4)
    (hs : m/n*log n ≤ c/655360) :
    ∀ j ∈ range m, |masses (data m X) j - pr f m j| ≤ 1/64*pr f m j := by
  intro j hj
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have lp := log_pos h1
  have l := (div_le_iff₀ mp).mp (pr_lower hf hb hm hj)
  have pp := hf.pr_nonneg m j
  have b := h.cell m hm hm' j hj
  have e : masses (data m X) j - pr f m j = xi f m X j/n := by
    simp only [masses,data,dite_eq_left (mem_range.mp hj),xi]
    field_simp
  have y : 20*log n ≤ n*pr f m j/32768 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ np] at hs
    have := mul_le_mul_of_nonneg_left hs pp
    have : c*log n ≤ c*(n*pr f m j/655360) := by
      calc _ ≤ pr f m j*m*log n := by gcongr
        _ = pr f m j*(m*log n) := by ring
        _ ≤ _ := this.trans_eq (by ring)
    have := le_of_mul_le_mul_left this hc
    linarith
  rw [e,abs_div,Nat.abs_cast,div_le_iff₀ np]
  apply abs_le_of_sq_le_sq _ (by positivity)
  set v := (n:ℝ)*pr f m j
  have vp : 0 ≤ v := mul_nonneg np.le pp
  have xp : 0 < 20*log (n:ℝ) := by positivity
  rw [show 1/64*pr f m j*n = v/64 by unfold v; ring]
  refine b.trans ?_
  calc _ ≤ 4*(v+4*(v/32768))*(v/32768) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg v]

theorem log_quarter {x : ℝ} (hx : 1 ≤ x) : log x ≤ 4*√(√x) := by
  have p : 0 < √(√x) := by positivity
  have e : x = (√(√x))^4 := by
    rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,sq_sqrt (by positivity),sq_sqrt (by linarith)]
  have := log_le_sub_one_of_pos p
  calc log x = 4*log (√(√x)) := by conv_lhs => rw [e,log_pow]; norm_num
    _ ≤ _ := by linarith

end OracleCount.RegularSecond.AIC.LogScore
