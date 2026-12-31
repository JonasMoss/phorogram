module
public import RegularSecond.AIC.LogFlat

/-! # Expected loss of classical AIC and of the perfect likelihood corrections
See oracle/notes/regular-ranking.md sections 15 and 15.15. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n : ℕ} {c C F A : ℝ} {X : Fin n → ℝ}
  {P : ∀ n : ℕ, (Fin n → ℝ) → Prop}

/-- Convergence in probability, domination on a strong event and a crude bound give
convergence of the means. -/
theorem mean_limit (hf : UnitH1 f f') {Z : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {g : ℕ → ℝ}
    {Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} {t M D : ℝ} (hD : 0 < D) (hM : 0 < M)
    (hg : ∀ᶠ n : ℕ in atTop, 1/(n:ℝ) ≤ g n)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (Z n) (sampleLaw f n)) (hQ : Strong f Q)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, |Z n X| ≤ D*n)
    (hq : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, Q n X → |Z n X - t*g n| ≤ M*g n)
    (hl : ∀ ε : ℝ, 0 < ε → Likely f fun n X => Q n X → |Z n X - t*g n| ≤ ε*g n) :
    (∀ᶠ n in atTop, Integrable (Z n) (sampleLaw f n)) ∧
      Tendsto (fun n => (∫ X, Z n X ∂sampleLaw f n)/g n) atTop (𝓝 t) := by
  have int : ∀ᶠ n in atTop, Integrable (Z n) (sampleLaw f n) := by
    filter_upwards [hm,hb] with n h b
    have := hf.isProbability_sample n
    exact (integrable_const (D*(n:ℝ))).mono' h (by simpa only [Real.norm_eq_abs] using b)
  refine ⟨int,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨K,hK,q⟩ := hQ
  have small : Tendsto (fun n => (sampleLaw f n).real
      {X | ¬ (Q n X → |Z n X - t*g n| ≤ ε/4*g n)}) atTop (𝓝 0) := by
    have a := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hl (ε/4) (by positivity))
    rw [ENNReal.toReal_zero] at a
    exact a
  filter_upwards [int,hg,hb,hq,q,small.eventually_le_const (show 0 < ε/(4*M) by positivity),
    (tendsto_const_div_atTop_nhds_zero_nat ((D+|t|)*K)).eventually_le_const
      (show 0 < ε/4 by positivity),eventually_ge_atTop 1]
    with n int hg hb hq q s d hn
  have := hf.isProbability_sample n
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have gp : 0 < g n := lt_of_lt_of_le (by positivity) hg
  set μ := sampleLaw f n
  set T := toMeasurable μ {X | ¬ (Q n X → |Z n X - t*g n| ≤ ε/4*g n)}
  set E := toMeasurable μ {X | ¬ Q n X}
  have mT : MeasurableSet T := measurableSet_toMeasurable _ _
  have mE : MeasurableSet E := measurableSet_toMeasurable _ _
  have rT : μ.real T ≤ ε/(4*M) := by
    simpa only [T,measureReal_def,measure_toMeasurable] using s
  have rE : μ.real E ≤ K/(n:ℝ)^12 := by
    simpa only [E,measureReal_def,measure_toMeasurable] using q
  let U := fun X => ε/4*g n + (T.indicator (fun _ => M*g n) X +
    E.indicator (fun _ => D*n + |t| * g n) X)
  have iU : Integrable U μ := (integrable_const _).add
    (((integrable_const _).indicator mT).add ((integrable_const _).indicator mE))
  have bound : ∀ᵐ X ∂μ, |Z n X - t*g n| ≤ U X := by
    filter_upwards [hb,hq] with X b1 b2
    have t0 : 0 ≤ T.indicator (fun _ => M*g n) X :=
      Set.indicator_nonneg (fun _ _ => by positivity) _
    have e0 : 0 ≤ E.indicator (fun _ => D*n + |t| * g n) X :=
      Set.indicator_nonneg (fun _ _ => by positivity) _
    have g0 : 0 ≤ ε/4*g n := by positivity
    by_cases hX : Q n X
    · by_cases hT : |Z n X - t*g n| ≤ ε/4*g n
      · change _ ≤ _ + (_ + _); linarith
      · have : X ∈ T := subset_toMeasurable _ _ (show ¬ (_ → _) from fun h => hT (h hX))
        change _ ≤ _ + (_ + _)
        rw [Set.indicator_of_mem this]
        linarith [b2 hX]
    · have : X ∈ E := subset_toMeasurable _ _ hX
      change _ ≤ _ + (_ + _)
      rw [Set.indicator_of_mem this]
      have := abs_sub (Z n X) (t*g n)
      rw [abs_mul t,abs_of_pos gp] at this
      linarith
  have iZ : Integrable (fun X => Z n X - t*g n) μ := int.sub (integrable_const _)
  have a : |(∫ X, Z n X ∂μ) - t*g n| ≤ ∫ X, U X ∂μ := by
    have e : (∫ X, Z n X ∂μ) - t*g n = ∫ X, (Z n X - t*g n) ∂μ := by
      rw [integral_sub int (integrable_const _)]; simp
    rw [e]
    exact (abs_integral_le_integral_abs).trans (integral_mono_ae iZ.abs iU bound)
  have b : (∫ X, U X ∂μ) = ε/4*g n + (μ.real T*(M*g n) + μ.real E*(D*n + |t| * g n)) := by
    have i1 : Integrable (T.indicator (fun _ => M*g n)) μ := (integrable_const _).indicator mT
    have i2 : Integrable (E.indicator (fun _ => D*n + |t| * g n)) μ :=
      (integrable_const _).indicator mE
    have e1 := integral_add (integrable_const (ε/4*g n)) (i1.add i2)
    have e2 := integral_add i1 i2
    simp only [Pi.add_apply] at e1
    change (∫ X, U X ∂μ) = _ at e1
    rw [e1,e2,integral_indicator_const _ mT,integral_indicator_const _ mE]
    simp
  have x : μ.real T*(M*g n) ≤ ε/4*g n := by
    calc _ ≤ ε/(4*M)*(M*g n) := by gcongr
      _ = _ := by field_simp
  have y : μ.real E*(D*n + |t| * g n) ≤ ε/4*g n := by
    have ng : 1 ≤ n*g n := by rwa [div_le_iff₀ np,mul_comm] at hg
    calc
      _ ≤ K/(n:ℝ)^12*(D*n*(n*g n) + |t| * n^2*g n) := by
        have u : D*n ≤ D*n*(n*g n) := le_mul_of_one_le_right (by positivity) ng
        have v : |t| * g n ≤ |t| * n^2 * g n := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ n1)) gp.le
        exact mul_le_mul rE (add_le_add u v) (by positivity) (by positivity)
      _ = (D+|t|)*K/(n:ℝ)^10*g n := by field_simp
      _ ≤ (D+|t|)*K/(n:ℝ)*g n := by gcongr; exact le_self_pow₀ n1 (by norm_num)
      _ ≤ _ := by gcongr
  rw [Real.dist_eq,show (∫ X, Z n X ∂μ)/g n - t = ((∫ X, Z n X ∂μ) - t*g n)/g n by field_simp,
    abs_div,abs_of_pos gp,div_lt_iff₀ gp]
  have := mul_pos he gp
  linarith

theorem gain_small (h : 0 < fisher f f') {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, gain f f' n ≤ ε*level f f' n := by
  have ha := optimum_top h
  have t := ((isLittleO_log_id_atTop.comp_tendsto ha).bound (show 0 < ε^2 by positivity))
  filter_upwards [t,ha.eventually_ge_atTop 1,eventually_gt_atTop 0] with n u a1 hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp,id,Real.norm_eq_abs] at u
  set a := optimum f f' n
  have ap : 0 < a := by linarith
  rw [abs_of_nonneg (log_nonneg a1),abs_of_pos ap] at u
  have r : √(a*log a) ≤ ε*a := by
    apply sqrt_le_iff.mpr ⟨by positivity,?_⟩
    calc _ ≤ a*(ε^2*a) := by gcongr
      _ = _ := by ring
  change √(a*log a)/(2*n) ≤ ε*(3*a/(4*n))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right r (show 0 ≤ 4*(n:ℝ) by positivity)
  have : 0 < ε*a*n := by positivity
  linarith

theorem gain_large (h : 0 < fisher f f') : ∀ᶠ n : ℕ in atTop, 1/(n:ℝ) ≤ gain f f' n := by
  filter_upwards [(optimum_top h).eventually_ge_atTop 4,
    (tendsto_log_atTop.comp (optimum_top h)).eventually_ge_atTop 1,eventually_gt_atTop 0]
    with n a b hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have : 2 ≤ √(optimum f f' n*log (optimum f f' n)) := by
    apply le_sqrt_of_sq_le
    simp only [Function.comp] at b
    nlinarith
  unfold gain gainScale
  rw [div_le_div_iff₀ np (by positivity)]
  nlinarith

theorem level_order (h : 0 < fisher f f') :
    ∃ α : ℝ, 0 < α ∧ ∀ n : ℕ, level f f' n = α*order n := by
  refine ⟨3/4*(fisher f f'/6)^(1/3:ℝ),by positivity,fun n => ?_⟩
  unfold level floorValue optimum order
  rw [show fisher f f'*n/6 = fisher f f'/6*n by ring,mul_rpow (by positivity) (by positivity)]
  ring

/-- On the common event the best count beats every count outside the menu. -/
theorem local_win (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hC : 0 < C) (hS : Strong f (Quiet f f' C)) :
    ∀ᶠ n in atTop, ∀ X : Fin n → ℝ, Quiet f f' C n X →
      (∀ m, 0 < m → m ∉ menu n → kl f (best f f' n) X < kl f m X ∧
        2*level f f' n ≤ kl f m X) ∧
      ∀ r m, Wins (fun {n} m X => @observed n f r 0 m X) X m → menuWin n (scores f r X) m := by
  have hf1 := hf.toUnitH1
  have h := fisher_pos hf1 hc hb
  obtain ⟨K,hK,fo⟩ := follow hf hc hb hC
  obtain ⟨α,ha,le⟩ := level_order h
  filter_upwards [fo,away hf1 hc hb hC hS (show 0 < (2+4*K)*2*α by positivity),
    critical_flat hf hc hb one_pos,best_band h,best_menu h,gain_small h (show (0:ℝ) < 1/2 by norm_num),
    rate_small hf1 one_pos,menu_pos,eventually_gt_atTop 0,gain_pos (optimum_top h)]
    with n fo aw flat bb bm gs ra pos hn gp X hX
  have J := order_pos hn
  have L : 0 < level f f' n := by rw [le]; positivity
  change 0 < gain f f' n at gp
  obtain ⟨p,q⟩ := fo X hX _ bm
  have cu : curve f n (best f f' n) ≤ 3/2*level f f' n := by
    have := (abs_le.mp (flat _ bb)).2
    change _ - level f f' n ≤ 1*gain f f' n at this
    linarith
  have c0 : 0 ≤ curve f n (best f f' n) := by
    unfold curve
    have := (mean_bias hf1 hc hb (pos _ bm)).2.1
    positivity
  have w : K*(gain f f' n + tiltRate f f' n*curve f n (best f f' n)) ≤ K*(2*level f f' n) := by
    gcongr
    have : tiltRate f f' n*curve f n (best f f' n) ≤ curve f n (best f f' n) :=
      mul_le_of_le_one_left c0 ra.2
    linarith
  have top : 3/2*level f f' n + K*(2*level f f' n) < (2+4*K)*2*α*order n ∧
      2*level f f' n ≤ (2+4*K)*2*α*order n := by
    rw [show (2+4*K)*2*α*order n = 4*(α*order n) + 8*K*(α*order n) by ring,← le]
    have := mul_pos hK L
    constructor <;> linarith
  constructor
  · intro m hm out
    have := (aw X hX m hm out).1
    have := (abs_le.mp p).2
    constructor <;> linarith
  · intro r m hw
    have hm : m ∈ menu n := by
      by_contra out
      have a := (aw X hX m hw.1 out).2 r
      have b := (abs_le.mp (q r)).2
      have d := hw.2 (best f f' n) (pos _ bm)
      simp only at d
      linarith
    exact ⟨hm,fun i hi => hw.2 i (pos i hi)⟩

theorem kl_bounds (hf : UnitH1 f f') (hc : 0 < c) (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Inside X → ∀ m, 0 < m →
      0 ≤ kl f m X ∧ kl f m X ≤ (entropyInt f+1)*n := by
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_le_const hc,
    eventually_gt_atTop 1] with n h hn X hX m hm
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn.le
  have M := mass_facts hf hc hb hm (by omega) hX
  constructor
  · rw [kl_split]
    exact add_nonneg (mean_bias hf hc hb hm).2.1 (gapTest_nonneg hc hm hn h M)
  · have t := test_le hm hn M
    have e := entropyInt_pos hf hc hb
    have l := log_le_sub_one_of_pos (show (0:ℝ) < n by linarith)
    change entropyInt f + test f m X ≤ _
    nlinarith

theorem risk_level (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, |logRisk f n - level f f' n| ≤ ε*gain f f' n ∧
      |(∫ X, kl f (best f f' n) X ∂sampleLaw f n) - logRisk f n| ≤ ε*gain f f' n := by
  have hf1 := hf.toUnitH1
  have h := fisher_pos hf1 hc hb
  obtain ⟨C,hC,hS⟩ := quiet_strong hf1 hc hb
  obtain ⟨K,hK,prob⟩ := id hS
  have prob' : Tendsto (fun n : ℕ => K/(n:ℝ)^12) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop)
  filter_upwards [local_win hf hc hb hC hS,follow_mean hf1 hc hb (show 0 < ε/4 by positivity),
    menu_floor hf hc hb (show 0 < ε/4 by positivity),
    critical_flat hf hc hb (show 0 < ε/4 by positivity),best_band h,best_menu h,menu_pos,
    prob,prob'.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),kl_bounds hf1 hc hb,
    gain_pos (optimum_top h),eventually_gt_atTop 0]
    with n lw fm mf flat bb bm pos p p' kb gp hn
  have := hf1.isProbability_sample n
  change 0 < gain f f' n at gp
  have fl := abs_le.mp (flat _ bb)
  change -(ε/4*gain f f' n) ≤ curve f n (best f f' n) - level f f' n ∧
    curve f n (best f f' n) - level f f' n ≤ ε/4*gain f f' n at fl
  have up := abs_le.mp (fm _ bm)
  have L0 : 0 ≤ level f f' n := by unfold level floorValue optimum; positivity
  have eg := mul_pos he gp
  have each (m : ℕ) (hm : 0 < m) :
      level f f' n - ε/2*gain f f' n ≤ ∫ X, kl f m X ∂sampleLaw f n := by
    by_cases mm : m ∈ menu n
    · linarith [mf m mm,(abs_le.mp (fm m mm)).1]
    · have := expect_lower (integrable_kl hf1 m n) (by
        filter_upwards [hf1.ae_mem n] with Y hY using (kb Y hY m hm).1)
        (fun Y hY => ((lw Y hY).1 m hm mm).2) (show (1/2:ℝ) ≤ 1 by norm_num) (p.trans p')
      linarith
  have bdd : BddBelow (Set.range fun m : {m : ℕ // 0 < m} => ∫ X, kl f m X ∂sampleLaw f n) :=
    ⟨_,by rintro _ ⟨m,rfl⟩; exact each m m.2⟩
  have hi : logRisk f n ≤ ∫ X, kl f (best f f' n) X ∂sampleLaw f n :=
    ciInf_le bdd ⟨best f f' n,pos _ bm⟩
  have lo : level f f' n - ε/2*gain f f' n ≤ logRisk f n := by
    have : Nonempty {m : ℕ // 0 < m} := ⟨⟨1,one_pos⟩⟩
    exact le_ciInf fun m => each m m.2
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem Strong.likely (h : Strong f P) (hf : UnitH1 f f') : Likely f P := by
  obtain ⟨K,hK,p⟩ := h
  refine tendsto_zero_of_le (C := K) ?_
  filter_upwards [p,eventually_ge_atTop 1] with n p hn
  have := hf.isProbability_sample n
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [← ENNReal.ofReal_toReal (measure_ne_top (sampleLaw f n) _)]
  exact ENNReal.ofReal_le_ofReal (p.trans
    (div_le_div_of_nonneg_left hK.le (by positivity) (le_self_pow₀ n1 (by norm_num))))

theorem measurable_kl (f : ℝ → ℝ) (m n : ℕ) : Measurable (@kl n f m) := by
  have h : Measurable (@data n m) := by
    apply Measurable.of_eval
    intro j
    let g : ℕ → Fin (n+1) := fun i => ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩
    convert (measurable_of_countable g).comp (measurable_count (1/m) 0 n (j.val:ℤ)) using 1
    funext X
    exact Fin.ext (min_eq_left (count_le _ _ X _)).symm
  exact measurable_const.add ((measurable_of_countable (fun v : Fin m → Fin (n+1) =>
      -empirical m (pr f m) (evaluated n m (masses v)))).comp h)

/-- The unrestricted expected hindsight gain has leading term `gain`. -/
theorem gain_limit (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    Tendsto (fun n => logGain f n/gain f f' n) atTop (𝓝 1) := by
  have hf1 := hf.toUnitH1
  have h := fisher_pos hf1 hc hb
  obtain ⟨C,hC,hS⟩ := quiet_strong hf1 hc hb
  obtain ⟨M,hM,nr⟩ := near hf hc hb hC
  have ent := entropyInt_pos hf1 hc hb
  let I := fun (n : ℕ) (X : Fin n → ℝ) => ⨅ m : {m : ℕ // 0 < m}, kl f m X
  have key : ∀ᶠ n in atTop, ∀ X : Fin n → ℝ, Inside X → Quiet f f' C n X →
      ∃ i, menuWin n (losses f X) i ∧ I n X = kl f i X := by
    filter_upwards [local_win hf hc hb hC hS,menu_winners h,menu_pos,best_menu h,
      kl_bounds hf1 hc hb] with n lw mw pos bm kb X hx hX
    obtain ⟨i,hi⟩ := mw (losses f X)
    have : Nonempty {m : ℕ // 0 < m} := ⟨⟨1,one_pos⟩⟩
    refine ⟨i,hi,le_antisymm (ciInf_le (f := fun m : {m : ℕ // 0 < m} => kl f m X)
      ⟨0,by rintro _ ⟨m,rfl⟩; exact (kb X hx m m.2).1⟩ ⟨i,pos i hi.1⟩) (le_ciInf fun m => ?_)⟩
    by_cases mm : m.1 ∈ menu n
    · exact hi.2 m mm
    · exact (hi.2 _ bm).trans (((lw X hX).1 m m.2 mm).1.le)
  have mI (n : ℕ) : Measurable (I n) := Measurable.iInf fun m => measurable_kl f m n
  have lim := mean_limit hf1 (Z := fun n X => kl f (best f f' n) X - I n X) (g := gain f f')
    (t := 1) (M := M+1) (D := entropyInt f+1) (by positivity) (by positivity) (gain_large h)
    (.of_forall fun n => ((measurable_kl f _ n).sub (mI n)).aestronglyMeasurable) hS (by
      filter_upwards [kl_bounds hf1 hc hb,menu_pos,best_menu h] with n kb pos bm
      filter_upwards [hf1.ae_mem n] with X hx
      have : Nonempty {m : ℕ // 0 < m} := ⟨⟨1,one_pos⟩⟩
      have a : 0 ≤ I n X := le_ciInf fun m => (kb X hx m m.2).1
      have b : I n X ≤ kl f (best f f' n) X :=
        ciInf_le (f := fun m : {m : ℕ // 0 < m} => kl f m X)
          ⟨0,by rintro _ ⟨m,rfl⟩; exact (kb X hx m m.2).1⟩ ⟨_,pos _ bm⟩
      rw [abs_of_nonneg (by linarith)]
      linarith [(kb X hx _ (pos _ bm)).2]) (by
      filter_upwards [key,nr,gain_pos (optimum_top h)] with n k u gp
      filter_upwards [hf1.ae_mem n] with X hx hX
      obtain ⟨i,hi,e⟩ := k X hx hX
      have := abs_le.mp (u X hX i (.inl hi))
      change 0 < gain f f' n at gp
      rw [e,abs_le]
      constructor <;> linarith) (by
      intro ε he
      refine ((menu_gain hf hc hb (best_band h) he).and
        (Strong.likely (Strong.of_ae hf1.ae_mem) hf1)).imp ?_
      filter_upwards [key] with n k X hX q
      obtain ⟨i,hi,e⟩ := k X hX.2 q
      rw [e,one_mul]
      exact hX.1 i hi)
  have gp : ∀ᶠ n in atTop, 0 < gain f f' n := gain_pos (optimum_top h)
  have rest : Tendsto (fun n => ((∫ X, kl f (best f f' n) X ∂sampleLaw f n) - logRisk f n)/
      gain f f' n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [risk_level hf hc hb (half_pos he),gp] with n a g
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos g,div_lt_iff₀ g]
    nlinarith [a.2,mul_pos he g]
  have t := lim.2.sub rest
  rw [sub_zero] at t
  refine t.congr' ?_
  filter_upwards [lim.1,gp] with n i g
  have iI : Integrable (I n) (sampleLaw f n) := by
    have := (integrable_kl hf1 (best f f' n) n).sub i
    refine this.congr (.of_forall fun X => ?_)
    simp
  change _ = (logRisk f n - ∫ X, I n X ∂sampleLaw f n)/_
  rw [integral_sub (integrable_kl hf1 _ n) iI]
  ring

/-- The expected hindsight gain is positive and of smaller order than the hindsight risk. -/
theorem likelihood_separated (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) : Separated (logRisk f) (logGain f) := by
  have h := fisher_pos hf.toUnitH1 hc hb
  intro ε he
  have t := gain_limit hf hc hb
  filter_upwards [t.eventually_const_lt zero_lt_one,
    t.eventually_lt_const (by norm_num : (1:ℝ)<2),gain_pos (optimum_top h),
    risk_level hf hc hb one_pos,gain_small h (show 0 < ε/(3+3*ε) by positivity)]
    with n lo hi g r s
  change 0 < gain f f' n at g
  have l := (div_pos_iff_of_pos_right g).mp lo
  have u := (div_lt_iff₀ g).mp hi
  refine ⟨l,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at s
  have r := (abs_le.mp r.1).1
  have := mul_lt_mul_of_pos_left u he
  have := mul_le_mul_of_nonneg_left r he.le
  nlinarith

theorem cost_of (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (r : Option Bool) :
    logCost f (fun {n} m X => @observed n f r 0 m X) := by
  intro p hw hp
  have hf1 := hf.toUnitH1
  have h := fisher_pos hf1 hc hb
  obtain ⟨C,hC,hS⟩ := quiet_strong hf1 hc hb
  obtain ⟨M,hM,nr⟩ := near hf hc hb hC
  have ent := entropyInt_pos hf1 hc hb
  have gp : ∀ᶠ n in atTop, 0 < gain f f' n := gain_pos (optimum_top h)
  have hw' : Strong f fun n X => Quiet f f' C n X ∧ (Inside X ∧
      Wins (fun {n} m X => @observed n f r 0 m X) X (p n X)) := by
    refine hS.mono hf1 ?_
    filter_upwards [hw] with n a
    filter_upwards [a,hf1.ae_mem n] with X b d e using ⟨e,d,b⟩
  have lim := mean_limit hf1 (Z := fun n X => kl f (p n X) X - kl f (best f f' n) X)
    (g := gain f f') (t := 1/2) (M := M+1) (D := entropyInt f+1) (by positivity) (by positivity)
    (gain_large h)
    (hp.mono fun n a => a.sub (measurable_kl f _ n).aestronglyMeasurable) hw' (by
      filter_upwards [kl_bounds hf1 hc hb,menu_pos,best_menu h,hw] with n kb pos bm w
      filter_upwards [hf1.ae_mem n,w] with X hx w
      have a := kb X hx _ (pos _ bm)
      have b := kb X hx _ w.1
      rw [abs_le]
      constructor <;> linarith) (by
      filter_upwards [local_win hf hc hb hC hS,nr,gp] with n lw u gp
      refine .of_forall fun X hX => ?_
      have := abs_le.mp (u X hX.1 _ (.inr ⟨r,(lw X hX.1).2 r _ hX.2.2⟩))
      rw [abs_le]
      constructor <;> linarith) (by
      intro ε he
      refine (menu_cost hf hc hb r (best_band h) he).imp ?_
      filter_upwards [local_win hf hc hb hC hS] with n lw X hX q
      have := hX _ ((lw X q.1).2 r _ q.2.2)
      rwa [show 1/2*gain f f' n = gainScale (optimum f f') n/2 by unfold gain; ring])
  have rest : Tendsto (fun n => ((∫ X, kl f (best f f' n) X ∂sampleLaw f n) - logRisk f n)/
      gain f f' n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [risk_level hf hc hb (half_pos he),gp] with n a g
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos g,div_lt_iff₀ g]
    nlinarith [a.2,mul_pos he g]
  have int : ∀ᶠ n in atTop, Integrable (fun X => kl f (p n X) X) (sampleLaw f n) := by
    filter_upwards [lim.1] with n i
    refine (i.add (integrable_kl hf1 (best f f' n) n)).congr (.of_forall fun X => ?_)
    simp
  have hg := likelihood_separated hf hc hb
  have pos := hg 1 one_pos
  have t : Tendsto (fun n => (meanLoss f (fun {n} => @kl n f) p n - logRisk f n)/logGain f n)
      atTop (𝓝 (1/2)) := by
    have a := (lim.2.add rest).div (gain_limit hf hc hb) one_ne_zero
    rw [add_zero,div_one] at a
    refine a.congr' ?_
    filter_upwards [int,gp,pos] with n i g l
    simp only [Pi.div_apply,meanLoss]
    rw [integral_sub i (integrable_kl hf1 _ n)]
    have := l.1.ne'
    field_simp
    ring
  refine ⟨?_,t,?_⟩
  · filter_upwards [int,pos,t.eventually_const_lt (by positivity : (0:ℝ) < 1/2)] with n i g h
    exact ⟨i,sub_pos.mp ((div_pos_iff_of_pos_right g.1).mp h)⟩
  have z : Tendsto (fun n => logGain f n/(logRisk f n - logGain f n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hg ε he,pos] with n h a
    have h' : 0 < logRisk f n - logGain f n := by linarith [a.1,a.2]
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos h.1 h')]
    exact (div_lt_iff₀ h').mpr h.2
  have u := ((t.add_const 1).mul z).add_const 1
  rw [mul_zero, zero_add] at u
  refine u.congr' ?_
  filter_upwards [pos] with n h
  have a := h.1.ne'
  have b : logRisk f n - logGain f n ≠ 0 := by linarith [h.1,h.2]
  field_simp
  ring

/-- Classical AIC over all positive counts costs half the expected hindsight gain. -/
theorem classical_cost (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) : logCost f (@classical) := by
  have e : (fun {n : ℕ} (m : ℕ) (X : Fin n → ℝ) => observed f none 0 m X) = @classical := by
    funext n m X; simp [observed]
  rw [← e]
  exact cost_of hf hc hb none

/-- So does either perfect likelihood correction. -/
theorem perfect_cost (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (b : Bool) : logCost f (fun {n} => @ideal n f b) := by
  have e : (fun {n : ℕ} (m : ℕ) (X : Fin n → ℝ) => observed f (some b) 0 m X) =
      fun {n : ℕ} => @ideal n f b := by
    funext n m X; simp [observed]
  rw [← e]
  exact cost_of hf hc hb (some b)

end OracleCount.RegularSecond.AIC.LogScore
