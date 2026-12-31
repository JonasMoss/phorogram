module
public import RegularSecond.AIC.LogSwing

/-! # No likelihood winner off the menu
See oracle/notes/regular-ranking.md sections 13.1 and 15.15. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n : ℕ} {c C F A : ℝ} {X : Fin n → ℝ}

def entropyInt (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x * log (f x)

theorem entropyInt_pos (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) : 0 < entropyInt f := by
  obtain ⟨F,hF,hB⟩ := hf.bounded
  obtain ⟨d,hd,h⟩ := unit_bias_lower hf
  have a := bias_compare hf hc hb hF hB one_pos
  have p : pr f 1 0 = 1 := by simpa using hf.sum_pr one_pos
  have e : bias f 1 = entropyInt f := by
    unfold bias base empirical entropyInt
    simp [p]
  have b := h 1 one_pos
  rw [← e]
  refine lt_of_lt_of_le ?_ a
  have : 0 < OracleCount.RegularSecond.bias f (1/(1:ℕ)) 0 := lt_of_lt_of_le (by positivity) b
  positivity

theorem expect_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {P : Ω → Prop} {z δ : ℝ} (hi : Integrable Z μ) (h0 : ∀ᵐ x ∂μ, 0 ≤ Z x)
    (hz : ∀ x, P x → z ≤ Z x) (hδ : δ ≤ 1) (hp : μ.real {x | ¬ P x} ≤ δ) :
    (1-δ)*z ≤ ∫ x, Z x ∂μ := by
  rcases le_or_gt z 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) h).trans (integral_nonneg_of_ae h0)
  have a := mul_meas_ge_le_integral_of_nonneg h0 hi z
  have b : 1 ≤ μ.real {x | z ≤ Z x} + μ.real {x | ¬ P x} := by
    refine le_trans ?_ (measureReal_union_le _ _)
    rw [show {x | z ≤ Z x} ∪ {x | ¬ P x} = Set.univ by
      ext x; by_cases h : P x <;> simp [h,hz x]]
    simp
  refine le_trans ?_ a
  nlinarith

theorem integrable_test (hf : UnitH1 f f') (m n : ℕ) : Integrable (@test n f m) (sampleLaw f n) :=
  statistic hf (fun u => -empirical m (pr f m) (evaluated n m u))
theorem integrable_train (hf : UnitH1 f f') (b : Bool) (m n : ℕ) :
    Integrable (@train n b m) (sampleLaw f n) :=
  statistic hf (fun u => -empirical m u (if b then evaluated n m u else u))
theorem integrable_linear (hf : UnitH1 f f') (m n : ℕ) :
    Integrable (@linear n f m) (sampleLaw f n) :=
  statistic hf (fun u => -empirical m u (pr f m))
theorem integrable_kl (hf : UnitH1 f f') (m n : ℕ) : Integrable (@kl n f m) (sampleLaw f n) := by
  have := hf.isProbability_sample n
  exact (integrable_const _).add (integrable_test hf m n)

def meanTrain (f : ℝ → ℝ) (n m : ℕ) := ∫ X, gapTrain f m X ∂sampleLaw f n
def meanTest (f : ℝ → ℝ) (n m : ℕ) := ∫ X, gapTest f m X ∂sampleLaw f n

theorem mean_test (hf : UnitH1 f f') :
    (∫ X, test f m X ∂sampleLaw f n) = base f m + meanTest f n m := by
  have := hf.isProbability_sample n
  have e : meanTest f n m = (∫ X, test f m X ∂sampleLaw f n) - base f m := by
    unfold meanTest gapTest
    rw [integral_sub (integrable_test hf m n) (integrable_const _),integral_const]
    simp
  linarith

theorem mean_train (hf : UnitH1 f f') (hm : 0 < m) (hn : 0 < n) :
    (∫ X, train false m X ∂sampleLaw f n) = base f m - meanTrain f n m := by
  have := hf.isProbability_sample n
  have e : meanTrain f n m = base f m - (∫ X, train false m X ∂sampleLaw f n) := by
    unfold meanTrain gapTrain
    rw [integral_sub (integrable_linear hf m n) (integrable_train hf false m n),
      linear_mean hf hm hn]
  linarith

theorem mean_kl (hf : UnitH1 f f') :
    (∫ X, kl f m X ∂sampleLaw f n) = bias f m + meanTest f n m := by
  have := hf.isProbability_sample n
  unfold kl
  rw [integral_add (integrable_const _) (integrable_test hf m n),integral_const,mean_test hf]
  simp [bias]; ring

theorem ideal_split (hf : UnitH1 f f') (hm : 0 < m) (hn : 0 < n) (X : Fin n → ℝ) :
    ideal f false m X + entropic f X =
      bias f m + slant f m X - gapTrain f m X + meanTrain f n m + meanTest f n m := by
  unfold ideal
  rw [centered (integrable_train hf false m n) (integrable_test hf m n),
    mean_test hf,mean_train hf hm hn]
  unfold slant gapTrain; ring

theorem ideal_mean (hf : UnitH1 f f') (X : Fin n → ℝ) :
    ideal f false m X + entropic f X =
      (∫ Y, kl f m Y ∂sampleLaw f n) +
        (train false m X - ∫ Y, train false m Y ∂sampleLaw f n) +
        (entropic f X - entropyInt f) := by
  unfold ideal
  rw [centered (integrable_train hf false m n) (integrable_test hf m n),mean_kl hf,mean_test hf]
  unfold bias entropyInt; ring

/-- Everything used about one sample, for all three likelihood scores. -/
structure Quiet (f f' : ℝ → ℝ) (C : ℝ) (n : ℕ) (X : Fin n → ℝ) : Prop where
  calm : Calm f f' C n X
  swing : ∀ m : ℕ, 0 < m → m ≤ n^2 →
      (∫ Y, train false m Y ∂sampleLaw f n) - 20*log n*√(log n/n) ≤ train false m X
  mix : ∀ m : ℕ, 0 < m → |ideal f true m X - ideal f false m X| ≤ 2/(n-1:ℝ)

theorem quiet_strong (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∃ C : ℝ, 0 < C ∧ Strong f (Quiet f f' C) := by
  obtain ⟨C,hC,h⟩ := calm_strong hf hc hb
  refine ⟨C,hC,(h.combine hf (swing hf)).mono hf ?_⟩
  filter_upwards [eventually_gt_atTop 1] with n hn
  filter_upwards [ideal_difference hf hn] with X hx u
  exact ⟨u.1,u.2,hx⟩

theorem root_log {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, log n^2*√(log n/n) ≤ ε := by
  filter_upwards [log_pow_le 5 (1/ε^2) (one_pos : (0:ℝ) < 1),eventually_gt_atTop 0] with n h hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have l0 : 0 ≤ log (n:ℝ) := log_natCast_nonneg n
  apply le_of_sq_le_sq _ he.le
  rw [mul_pow,sq_sqrt (by positivity)]
  rw [rpow_one,one_div,inv_mul_le_iff₀ (by positivity)] at h
  rw [show (log (n:ℝ)^2)^2*(log n/n) = log n^5/n by ring,div_le_iff₀ np]
  exact h

set_option maxHeartbeats 1600000 in
/-- On the common event every count outside the menu has all scores and the loss above
any fixed multiple of the best risk. -/
theorem away (hf : UnitH1 f f') (hc : 0 < c) (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x)
    {C : ℝ} (hC : 0 < C) (hS : Strong f (Quiet f f' C)) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n in atTop, ∀ X : Fin n → ℝ, Quiet f f' C n X → ∀ m : ℕ, 0 < m → m ∉ menu n →
      A*order n ≤ kl f m X ∧ ∀ r : Option Bool, A*order n ≤ observed f r 0 m X + entropic f X := by
  obtain ⟨F,hF,hB⟩ := hf.bounded
  obtain ⟨d,hd,low⟩ := unit_bias_lower hf
  obtain ⟨K,hK,prob⟩ := hS
  have ent := entropyInt_pos hf hc hb
  have k := cut_pos hc
  have k1 : cut c ≤ 1 := min_le_left _ _
  have H := heavy_pos hc
  have P := price_pos hc
  set q := c/(4*F^2)*d
  have qp : 0 < q := by unfold q; positivity
  set B := A+20
  have Bp : 0 < B := by unfold B; linarith
  set Z := (4/cut c + 8*heavy c^2*(1+1/c)^2) + 8*B + 2*B/q + 12*B/cut c^2 + 4*B/price c +
    4*B/entropyInt f + (5*F+1)
  have parts : (4/cut c + 8*heavy c^2*(1+1/c)^2) ≤ Z ∧ 8*B ≤ Z ∧ 2*B/q ≤ Z ∧
      12*B/cut c^2 ≤ Z ∧ 4*B/price c ≤ Z ∧ 4*B/entropyInt f ≤ Z ∧ 5*F+1 ≤ Z := by
    have a1 : 0 < 4/cut c + 8*heavy c^2*(1+1/c)^2 := by positivity
    have a2 : 0 < 2*B/q := by positivity
    have a3 : 0 < 12*B/cut c^2 := by positivity
    have a4 : 0 < 4*B/price c := by positivity
    have a5 : 0 < 4*B/entropyInt f := by positivity
    unfold Z
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  obtain ⟨z1,z2,z3,z4,z5,z6,z7⟩ := parts
  have Zp : 0 < Z := by linarith
  have prob' : Tendsto (fun n : ℕ => K/(n:ℝ)^12) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop)
  have rt : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [regime hf hc hC hF Zp,prob,prob'.eventually_le_const (by norm_num : (0:ℝ) < 1/16),
    root_log (show 0 < 7/16*price c/(20+C) by positivity),
    root_log (show 0 < entropyInt f/(4*C) by positivity),root_log (inv_pos.mpr hC),
    rt.eventually_ge_atTop (max 6 (20*F/entropyInt f))]
    with n r p p' s1 s2 s3 s4 X hX m hm out
  have := hf.isProbability_sample n
  have n2 := r.two
  have n0 : 0 < n := by omega
  have np : (0:ℝ) < n := by exact_mod_cast n0
  have l1 := r.one
  have lp : 0 < log (n:ℝ) := by linarith
  have J := order_pos n0
  have iv := inv_order (n := n) (by omega)
  have lg := r.large
  have zn : ∀ y ≤ Z, 0 ≤ y → y*(order n*log n^2) ≤ 1 := fun y hy h =>
    (mul_le_mul_of_nonneg_right hy (by positivity)).trans r.gone
  have JB : B*order n ≤ 1 := by
    have := zn (8*B) z2 (by positivity)
    have : order n ≤ order n*log n^2 := le_mul_of_one_le_right J.le (one_le_pow₀ l1)
    nlinarith
  have rl0 : 0 ≤ √(log (n:ℝ)/n) := sqrt_nonneg _
  have rl1 : √(log (n:ℝ)/n) ≤ log n^2*√(log n/n) :=
    le_mul_of_one_le_left rl0 (one_le_pow₀ l1)
  have E := abs_le.mp hX.calm.entropy
  change -(C*√(log (n:ℝ)/n)) ≤ entropic f X - entropyInt f ∧ _ at E
  have E1 : C*√(log (n:ℝ)/n) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (rl1.trans s3) hC.le
    rwa [mul_inv_cancel₀ hC.ne'] at this
  have E2 : C*√(log (n:ℝ)/n) ≤ entropyInt f/4 := by
    refine (mul_le_mul_of_nonneg_left (rl1.trans s2) hC.le).trans_eq (by field_simp)
  have q1 {Y : Fin n → ℝ} : Quiet f f' C n Y → ∀ m : ℕ, 0 < m → m ≤ n^4 → Level f c n m Y :=
    fun h m hm hm' => h.calm.level r hf hc hC hb hF hB hm hm'
  have good := p.trans p'
  have nonn {m : ℕ} (hm : 0 < m) : 0 ≤ meanTrain f n m ∧ 0 ≤ meanTest f n m := by
    constructor
    · refine integral_nonneg_of_ae ?_
      filter_upwards [hf.ae_mem n] with Y hY
      exact gapTrain_nonneg hm (mass_facts hf hc hb hm n0 hY)
    · refine integral_nonneg_of_ae ?_
      filter_upwards [hf.ae_mem n] with Y hY
      exact gapTest_nonneg hc hm (by omega) r.atom (mass_facts hf hc hb hm n0 hY)
  have lowT {m : ℕ} (hm : 0 < m) {z : ℝ} (h : ∀ Y, Quiet f f' C n Y → z ≤ gapTrain f m Y) :
      15/16*z ≤ meanTrain f n m := by
    have a := expect_lower (μ := sampleLaw f n) (Z := gapTrain f m)
      ((integrable_linear hf m n).sub (integrable_train hf false m n)) (by
        filter_upwards [hf.ae_mem n] with Y hY
        exact gapTrain_nonneg hm (mass_facts hf hc hb hm n0 hY)) h (by norm_num) good
    rwa [show (1:ℝ)-1/16 = 15/16 by norm_num] at a
  have lowS {m : ℕ} (hm : 0 < m) {z : ℝ} (h : ∀ Y, Quiet f f' C n Y → z ≤ gapTest f m Y) :
      15/16*z ≤ meanTest f n m := by
    have a := expect_lower (μ := sampleLaw f n) (Z := gapTest f m)
      ((integrable_test hf m n).sub (integrable_const _)) (by
        filter_upwards [hf.ae_mem n] with Y hY
        exact gapTest_nonneg hc hm (by omega) r.atom (mass_facts hf hc hb hm n0 hY)) h
          (by norm_num) good
    rwa [show (1:ℝ)-1/16 = 15/16 by norm_num] at a
  suffices core : (A+10)*order n ≤ kl f m X ∧
      (A+10)*order n ≤ classical m X + entropic f X ∧
      (A+10)*order n ≤ ideal f false m X + entropic f X by
    obtain ⟨u,v,w⟩ := core
    have mix : 2/(n-1:ℝ) ≤ 4*order n := by
      have : (2:ℝ) ≤ n := by exact_mod_cast n2
      refine le_trans ?_ (mul_le_mul_of_nonneg_left iv (by norm_num))
      rw [mul_one_div,div_le_div_iff₀ (by linarith) np]; linarith
    refine ⟨by linarith,fun o => ?_⟩
    have g := (abs_le.mp (hX.mix m hm)).1
    rcases o with _|_|_ <;> simp only [observed,zero_mul,sub_zero] <;> linarith
  by_cases hm' : m ≤ n^2
  · have hm4 : m ≤ n^4 := hm'.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    have L := q1 hX m hm hm4
    have ce := L.chi_le
    have cl := L.classical_ge (by omega)
    have kl' := L.kl_ge
    have is := ideal_split hf hm n0 X
    obtain ⟨t0,u0⟩ := nonn hm
    have dr := L.drift
    have ρ0 : (0:ℝ) ≤ m/n := by positivity
    have b0 := L.bias0
    rcases off_menu n2 l1 hm out with ⟨h1,h2⟩|h
    · have big : 2*B*order n ≤ bias f m := by
        have a := (mul_le_mul_of_nonneg_left (low m hm)
          (show 0 ≤ c/(4*F^2) by positivity)).trans (bias_compare hf hc hb hF hB hm)
        have b : q*(order n*log n^2) ≤ bias f m := by
          refine le_trans ?_ a
          rw [show c/(4*F^2)*(d/(m:ℝ)^2) = q*(1/(m:ℝ)^2) by unfold q; ring]
          exact mul_le_mul_of_nonneg_left h1 qp.le
        have e : 2*B ≤ log (n:ℝ)*q := (div_le_iff₀ qp).mp (z3.trans lg)
        have e' : log (n:ℝ)*q ≤ log n^2*q := by
          apply mul_le_mul_of_nonneg_right _ qp.le
          nlinarith
        refine le_trans ?_ b
        calc _ ≤ (log (n:ℝ)^2*q)*order n := mul_le_mul_of_nonneg_right (by linarith) J.le
          _ = _ := by ring
      unfold B at big
      refine ⟨by linarith [kl'.1],by linarith,by rw [is]; linarith⟩
    · have hr : 8*B*order n ≤ m/n := by
        refine le_trans ?_ h
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (z2.trans lg) J.le
      by_cases hs : (m:ℝ)/n*log n ≤ cut c
      · obtain ⟨a1,a2,a3⟩ := hX.calm.half L hf hc hb n2 hm hm4 hs
        have T := lowT hm fun Y hY => (hY.calm.half (q1 hY m hm hm4) hf hc hb n2 hm hm4 hs).2.1
        have S := lowS hm fun Y hY => (hY.calm.half (q1 hY m hm hm4) hf hc hb n2 hm hm4 hs).2.2
        unfold B at hr
        have := mul_pos hA J
        refine ⟨by linarith [kl'.2],by linarith,by rw [is]; linarith⟩
      · have hs' := (not_le.mp hs).le
        have a := hX.calm.coarse r L hf hc hb hm hm' z1 hs'
        have S := lowS hm fun Y hY =>
          hY.calm.coarse r (q1 hY m hm hm4) hf hc hb hm hm' z1 hs'
        have pr' : 4*B*order n ≤ price c/log n := by
          have := zn (4*B/price c) z5 (by positivity)
          rw [div_mul_eq_mul_div,div_le_one P] at this
          rw [le_div_iff₀ lp]
          refine le_trans ?_ this
          rw [mul_assoc]
          gcongr
          nlinarith
        refine ⟨by unfold B at pr'; nlinarith [kl'.2],?_,?_⟩
        · have y0 : 0 ≤ chi f m X := by linarith [L.train0,ce.1]
          have y1 : chi f m X ≤ m/n + order n + C*tiltRate f f' n*(m/n) := by
            have := (abs_le.mp (hX.calm.spread m hm hm4)).2
            rw [mul_add] at this
            linarith [r.small]
          have w := classical_heavy J.le k k1 l1 hs' r.slow y0 y1
          have v : B*order n ≤ cut c^2/(12*log n^2) := by
            have := zn (12*B/cut c^2) z4 (by positivity)
            rw [div_mul_eq_mul_div,div_le_one (by positivity)] at this
            rw [le_div_iff₀ (by positivity)]
            linarith
          unfold B at v
          linarith [L.train]
        · have sw : (∫ Y, train false m Y ∂sampleLaw f n) - 20*log n*√(log n/n) ≤
              train false m X := hX.swing m hm hm'
          have x : (20+C)*(log n*√(log n/n)) ≤ 7/16*(price c/log n) := by
            rw [← mul_div_assoc,le_div_iff₀ lp]
            have := (le_div_iff₀ (by positivity : 0 < 20+C)).mp s1
            linarith
          have x' : √(log (n:ℝ)/n) ≤ log n*√(log n/n) := le_mul_of_one_le_left rl0 l1
          have x'' := mul_le_mul_of_nonneg_left x' hC.le
          rw [ideal_mean hf,mean_kl hf]
          unfold B at pr'
          have := mul_pos hA J
          linarith
  · have hm2 := not_le.mp hm'
    have R6 : 6 ≤ √(n:ℝ) := (le_max_left _ _).trans s4
    have R7 := (le_max_right _ _).trans s4
    have rp : 0 < √(n:ℝ) := by linarith
    have fine {Y : Fin n → ℝ} (hY : Inside Y) := kl_fine hf hc hb hF hB n2 hm2 hY
    have sF : 5*F/√(n:ℝ) ≤ entropyInt f/4 := by
      rw [div_le_iff₀ ent] at R7
      rw [div_le_iff₀ rp]; linarith
    have sF' : 5*F/√(n:ℝ) ≤ 5*F := div_le_self (by linarith) (by linarith)
    unfold B at JB
    refine ⟨?_,?_,?_⟩
    · have a := fine hX.calm.inside
      change entropyInt f + _ - _ ≤ _ at a
      linarith
    · have a := classical_fine hf hc hb n2 (by linarith) hm2 hX.calm.inside
      have : 12 ≤ √(n:ℝ)*(√n-4) := by nlinarith
      linarith
    · have M := mass_facts hf hc hb hm n0 hX.calm.inside
      have a := (train_bounds hm n0 M).1
      have b : (∫ Y, train false m Y ∂sampleLaw f n) ≤ log n - log m := by
        have := integral_mono_ae (integrable_train hf false m n)
          (integrable_const (log (n:ℝ) - log m)) (by
          filter_upwards [hf.ae_mem n] with Y hY
          exact (train_bounds hm n0 (mass_facts hf hc hb hm n0 hY)).2)
        simpa using this
      have e : entropyInt f + log n - 5*F/√n ≤ ∫ Y, kl f m Y ∂sampleLaw f n := by
        have := integral_mono_ae (integrable_const (entropyInt f + log n - 5*F/√n))
          (integrable_kl hf m n) (by
          filter_upwards [hf.ae_mem n] with Y hY using fine hY)
        simpa using this
      have w : 4*B*order n ≤ entropyInt f := by
        have := zn (4*B/entropyInt f) z6 (by positivity)
        rw [div_mul_eq_mul_div,div_le_one ent] at this
        refine le_trans ?_ this
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right J.le (one_le_pow₀ l1))
          (by positivity)
      unfold B at w
      rw [ideal_mean hf]
      have := mul_pos hA J
      linarith

end OracleCount.RegularSecond.AIC.LogScore
