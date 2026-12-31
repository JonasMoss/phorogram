module
public import FactorFour.Bounds
public import FactorFour.Positive
public import HistogramAIC.Calibration
public import HaarRisk.PaperKmt
import Mathlib.Tactic

/-! With a fixed number of fitted bins the expected gap between test and training score is
four times the extra loss caused by fitting. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot HistogramAIC HaarRisk Information Penalised
variable {k n : ℕ} {w η : ℝ} {s : Fin (k+1) → ℝ} {f : ℝ → ℝ} {Q : (Fin (k+1) → ℝ) → ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin n → ℝ} {Y : Ω → ℝ → ℝ} {D Z : Ω → ℝ} {r : ℝ}

/-- The error terms vanish in mean. -/
theorem rest_mean [NeZero n] (hf : Density f) (h : CountComparison μ f n r X Y D Z)
    {K₁ K₂ S θ : ℝ} (hK₁ : 0 ≤ K₁) (hS : 0 ≤ S) (hθ : 0 < θ) (hr : r ≤ θ^2) :
    haveI := hf.prob
    let m := widthScale n
    let R := fun ω => rest K₁ K₂ S θ m (discrepancy (densLaw f) (X ω)) (m*m/n*D ω) (Z ω)
    Integrable R μ ∧ (∫ ω, R ω ∂μ) ≤ K₁/m + 4*S*θ + K₂/m := by
  have := hf.prob
  let m := widthScale n
  have hm : 0 < m := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)) _
  have hs : MeasurePreserving X μ (sampleLaw f n) := h.sample
  have hi : Integrable (fun ω => discrepancy (densLaw f) (X ω) ^ 2) μ :=
    (hs.integrable_comp (disc_int hf n).aestronglyMeasurable).mpr (disc_int hf n)
  have hd : (∫ ω, discrepancy (densLaw f) (X ω) ^ 2 ∂μ) ≤ 1/(n:ℝ) := by
    rw [mp_int hs (disc_int hf n).aestronglyMeasurable]
    exact discrepancy_second _
  have ha := (hi.const_mul (m^2)).const_mul K₁
  have hb : Integrable (fun ω => 2*S*((m*m/n*D ω)^2/θ + θ)) μ :=
    ((h.error.div_const θ).add (integrable_const θ)).const_mul _
  have hc : Integrable (fun ω => K₂*(Z ω^2/m)) μ := (h.normal.div_const m).const_mul K₂
  have hab : Integrable (fun ω => K₁*(m^2*discrepancy (densLaw f) (X ω)^2) +
    2*S*((m*m/n*D ω)^2/θ + θ)) μ := ha.add hb
  refine ⟨hab.add hc,?_⟩
  unfold rest
  dsimp only
  rw [integral_add hab hc,integral_add ha hb,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add (h.error.div_const θ) (integrable_const θ),integral_div,
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_div,h.second]
  have h1 : (∫ ω, (m*m/n*D ω)^2 ∂μ)/θ ≤ θ := by
    rw [div_le_iff₀ hθ]; exact (h.bound.trans hr).trans_eq (sq θ)
  have h2 : m^2*(∫ ω, discrepancy (densLaw f) (X ω)^2 ∂μ) ≤ 1/m := by
    refine (mul_le_mul_of_nonneg_left hd (sq_nonneg m)).trans_eq ?_
    rw [← scale_cube n]; change m^2*(1/m^3) = 1/m; field_simp
  have h3 := mul_le_mul_of_nonneg_left h2 hK₁
  have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h1 θ) (show 0 ≤ 2*S by positivity)
  have e1 : K₁*(1/m) = K₁/m := by ring
  have e2 : K₂*(1/m) = K₂/m := by ring
  change K₁*(m^2*_) + 2*S*(_+θ) + K₂*(1/m) ≤ K₁/m + 4*S*θ + K₂/m
  linarith

omit [IsProbabilityMeasure μ] in
theorem coupled [NeZero n] (hf : Density f) (h : CountComparison μ f n r X Y D Z) :
    haveI := hf.prob
    ∀ᵐ ω ∂μ, Coupled f (widthScale n) (X ω) (Y ω) (discrepancy (densLaw f) (X ω))
      (widthScale n*widthScale n/n*D ω) (Z ω) := by
  have hm : 0 < widthScale n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)) _
  filter_upwards [h.diff] with ω hω
  refine ⟨fun x hx => G_le hf _ hx,fun x hx => ?_⟩
  rw [abs_mul,abs_of_pos hm,show widthScale n*widthScale n/n*D ω =
    widthScale n*(widthScale n/n*D ω) by ring]
  exact mul_le_mul_of_nonneg_left (hω x hx) hm.le

/-- Mean excess loss of the fit. -/
def meanRisk (f : ℝ → ℝ) (s : Fin (k+1) → ℝ) (T : (Fin n → ℝ) → Fin (k+1) → ℝ) : ℝ :=
  ∫ X, risk f s X (T X) ∂sampleLaw f n
/-- Mean improvement of the training score. -/
def meanGain (f : ℝ → ℝ) (s : Fin (k+1) → ℝ) (T : (Fin n → ℝ) → Fin (k+1) → ℝ) : ℝ :=
  ∫ X, gain f s X (T X) ∂sampleLaw f n

theorem risk_int (hf : Density f) (hw : 0 < w) {T : (Fin n → ℝ) → Fin (k+1) → ℝ}
    (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w) :
    Integrable (fun X => risk f s X (T X)) (sampleLaw f n) := by
  have := hf.prob
  exact (loss_int hf hw hT hm).sub (integrable_const _)

theorem gain_int (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hn : 0 < n)
    {T : (Fin n → ℝ) → Fin (k+1) → ℝ} (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w) :
    Integrable (fun X => gain f s X (T X)) (sampleLaw f n) :=
  (reference_mean hf hw hs hn).1.sub (score_int hf hw hT hm)

/-- Both sides of the comparison, in mean. -/
theorem mean_bounds (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hη : Room k w s η)
    {c : ℝ} (hc : Coercive f k w s c) {d : ℝ} {E : Paths k → ℝ} (hd : 0 < d)
    (hE : Integrable E (paths k)) (ht : ∀ᵐ p ∂paths k, Tame f s η d (E p) p)
    {q e : ℝ} (hq : |q| ≤ 1/2) (he : 0 < e) (he' : e ≤ 1/8) :
    ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ T : (Fin n → ℝ) → Fin (k+1) → ℝ, Measurable T → (∀ X, T X ∈ Cuts k w) →
      widthScale n^2 * (meanGain f s T - q * meanRisk f s T) ≤
        value f s η (widthScale n) (1+q-2*e) + R n ∧
      ∀ o : ℝ, (∀ X, ∀ u ∈ Cuts k w, score X (fitted X (T X)) ≤ score X (fitted X u) + o) →
        value f s η (widthScale n) (1+2*e) ≤
          widthScale n^2 * meanGain f s T + widthScale n^2 * o + R n := by
  have := hf.prob
  obtain ⟨K₁,K₂,hK₁,_,hU⟩ := upper hf hw hs hη hc hq he he'
  obtain ⟨L₁,L₂,hL₁,_,hL⟩ := lower hf hw hs hη hc he
  obtain ⟨C,c₀,hC,hc₀,hk⟩ := exists_uniformKMT
  let S := ∑ j, |coef f s j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let θ := fun n => √(|kmtRate C c₀ n| + 1/widthScale n)
  have hθ : Tendsto θ atTop (𝓝 0) := by
    simpa [θ] using (((kmtRate_tendsto C c₀).abs.add (scale_top.const_div_atTop 1)).sqrt)
  let P := fun n => (K₁/widthScale n + 4*S*θ n + K₂/widthScale n)
  let P' := fun n => (L₁/widthScale n + 4*S*θ n + L₂/widthScale n)
  have hP : Tendsto P atTop (𝓝 0) := by
    simpa [P] using ((scale_top.const_div_atTop K₁).add (hθ.const_mul (4*S))).add
      (scale_top.const_div_atTop K₂)
  have hP' : Tendsto P' atTop (𝓝 0) := by
    simpa [P'] using ((scale_top.const_div_atTop L₁).add (hθ.const_mul (4*S))).add
      (scale_top.const_div_atTop L₂)
  refine ⟨fun n => max (P n) (P' n),by simpa using hP.max hP',?_⟩
  filter_upwards [eventually_gt_atTop 0,scale_top.eventually (eventually_ge_atTop 1)]
    with n hn hm1 T hT hTm
  have := NeZero.mk hn.ne'
  have hm : 0 < widthScale n := by linarith
  obtain ⟨Ω,_,μ,_,X,Y,D,Z,h⟩ := hk.compare hC hc₀ hf.h1 hn
  have hsX : MeasurePreserving X μ (sampleLaw f n) := h.sample
  have hθn : 0 < θ n := by unfold θ; positivity
  have hrate : kmtRate C c₀ n ≤ θ n^2 := by
    have : θ n^2 = |kmtRate C c₀ n| + 1/widthScale n := Real.sq_sqrt (by positivity)
    rw [this]; exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  have hgi := gain_int hf hw hs hn hT hTm
  have hri := risk_int (s := s) hf hw hT hTm
  have hgi' : Integrable (fun ω => gain f s (X ω) (T (X ω))) μ := (hsX.integrable_comp hgi.aestronglyMeasurable).mpr hgi
  have hcp := coupled hf h
  constructor
  · obtain ⟨iR,hR⟩ := rest_mean (K₂ := K₂) hf h hK₁ hS hθn hrate
    obtain ⟨iV,hV,aV⟩ := gaussian_value hf hw hs hη hd hE ht h hm1
      (show 0 < 1+q-2*e by linarith [(abs_le.mp hq).1])
    have hi := (hgi.sub (hri.const_mul q)).const_mul (widthScale n^2)
    have hi' := (hsX.integrable_comp hi.aestronglyMeasurable).mpr hi
    have hle := integral_mono_ae hi' (iV.add iR) (by
      filter_upwards [hcp,aV] with ω h1 h2
      exact hU n (X ω) (Y ω) _ _ _ _ _ hm hθn h1 h2 _ (hTm _))
    have e1 := mp_int hsX hi.aestronglyMeasurable
    simp only [Function.comp_def] at hle
    rw [e1] at hle
    simp only [Pi.add_apply] at hle
    rw [integral_add iV iR,hV] at hle
    have e2 : (∫ X, widthScale n^2 * ((fun X => gain f s X (T X)) - fun X => q * risk f s X (T X)) X
        ∂sampleLaw f n) = widthScale n^2 * (meanGain f s T - q * meanRisk f s T) := by
      rw [integral_const_mul]
      simp only [Pi.sub_apply]
      rw [integral_sub hgi (hri.const_mul q),integral_const_mul]
      rfl
    rw [e2] at hle
    exact hle.trans (by linarith [hR,le_max_left (P n) (P' n)])
  · intro o hT'
    obtain ⟨iR,hR⟩ := rest_mean (K₂ := L₂) hf h hL₁ hS hθn hrate
    obtain ⟨iV,hV,_⟩ := gaussian_value hf hw hs hη hd hE ht h hm1 (show 0 < 1+2*e by linarith)
    have i1 : Integrable (fun ω => widthScale n^2 * gain f s (X ω) (T (X ω)) +
      widthScale n^2 * o) μ := (hgi'.const_mul _).add (integrable_const _)
    have hle := integral_mono_ae iV (i1.add iR) (by
      filter_upwards [hcp] with ω h1
      exact hL n (X ω) (Y ω) _ _ _ _ _ hm hθn h1 (T (X ω)) o (hT' _))
    simp only [Pi.add_apply] at hle
    rw [hV,integral_add i1 iR,integral_add (hgi'.const_mul _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul] at hle
    have e1 := mp_int hsX hgi.aestronglyMeasurable
    have e2 : (∫ ω, gain f s (X ω) (T (X ω)) ∂μ) = meanGain f s T := e1
    change _ ≤ widthScale n^2 * (∫ ω, gain f s (X ω) (T (X ω)) ∂μ) + _ + _ at hle
    rw [e2] at hle
    exact hle.trans (by linarith [hR,le_max_right (P n) (P' n)])

theorem gap_eq (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hn : 0 < n)
    {T : (Fin n → ℝ) → Fin (k+1) → ℝ} (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w) :
    meanGap f T = meanRisk f s T + meanGain f s T := by
  have := hf.prob
  have hgi := gain_int (s := s) hf hw hs hn hT hm
  have hri := risk_int (s := s) hf hw hT hm
  obtain ⟨h1,h2⟩ := reference_mean hf hw hs hn
  have he : ∀ X : Fin n → ℝ, test f (fitted X (T X)) - score X (fitted X (T X)) =
      (risk f s X (T X) + gain f s X (T X)) +
        (test f (average f s) - score X (average f s)) := fun X => by
    have a : loss f (fitted X (T X)) = _ := loss_step hf _ _
    have b : loss f (average f s) = _ := loss_step hf _ _
    unfold risk gain
    rw [a,b]
    unfold fitted average
    ring
  have i2 : Integrable (fun X : Fin n → ℝ => test f (average f s) - score X (average f s))
    (sampleLaw f n) := (integrable_const _).sub h1
  have i1 : Integrable (fun X => risk f s X (T X) + gain f s X (T X)) (sampleLaw f n) := hri.add hgi
  unfold meanGap meanRisk meanGain
  simp only [he]
  rw [integral_add i1 i2,integral_add hri hgi,integral_sub (integrable_const _) h1,h2,
    integral_const,probReal_univ,one_smul,sub_self,add_zero]

theorem risk_eq (hf : Density f) (hw : 0 < w)
    {T : (Fin n → ℝ) → Fin (k+1) → ℝ} (hT : Measurable T) (hm : ∀ X, T X ∈ Cuts k w) :
    meanRisk f s T = meanLoss f T - loss f (average f s) := by
  have := hf.prob
  unfold meanRisk meanLoss risk
  rw [integral_sub (loss_int hf hw hT hm) (integrable_const _),integral_const,probReal_univ,one_smul]

/-- The limits with the scale written as widthScale n = n^(1/3). -/
theorem limits (hf : Density f) (hw : 0 < w) (hk : 2 ≤ k) (hb : BestCuts f k w s) :
    ∃ C > 0, ∀ (o : ℕ → ℝ) (T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ),
      Tendsto (fun n => widthScale n^2 * o n) atTop (𝓝 0) → (∀ n, Fits w (o n) (T n)) →
      Tendsto (fun n => widthScale n^2 * meanRisk f s (T n)) atTop (𝓝 (C/3)) ∧
      Tendsto (fun n => widthScale n^2 * meanGain f s (T n)) atTop (𝓝 C) := by
  have hs := hb.mem
  obtain ⟨c,hc⟩ := coercive hf hw hb
  obtain ⟨η,hη⟩ := exists_room hw hb
  obtain ⟨Q,_,hQs,_,hQa⟩ := expansion hf hw hb
  have hQ : Approx f s Q := ⟨hQs,hQa⟩
  obtain ⟨d,hd,E,hE,ht⟩ := exists_tame hf hc hη
  let C := constant f s Q
  have hC : 0 < C := constant_pos hf hw hk hb hη hQ hd hE ht
  refine ⟨C,hC,fun o T ho hT => ?_⟩
  let a := fun n => widthScale n^2 * meanRisk f s (T n)
  let b := fun n => widthScale n^2 * meanGain f s (T n)
  have hup (q : ℝ) (hq : |q| ≤ 1/2) {y : ℝ} (hy : shrink (1+q) * C < y) :
      ∀ᶠ n in atTop, b n - q * a n < y := by
    have hq0 : 0 < 1+q := by linarith [(abs_le.mp hq).1]
    have hcont : Tendsto (fun e : ℝ => shrink (1+q-2*e) * C) (𝓝[>] 0) (𝓝 (shrink (1+q) * C)) := by
      have h1 : Tendsto (fun e : ℝ => 1+q-2*e) (𝓝 0) (𝓝 (1+q)) := by
        have : Continuous fun e : ℝ => 1+q-2*e := by fun_prop
        simpa using this.tendsto 0
      exact ((h1.rpow_const (p := (-1/3:ℝ)) (Or.inl hq0.ne')).mul_const C).mono_left nhdsWithin_le_nhds
    obtain ⟨e,h1,h2,h3⟩ := ((hcont.eventually_lt_const hy).and
      ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
        ((eventually_le_nhds (show (0:ℝ) < 1/8 by norm_num)).filter_mono nhdsWithin_le_nhds))).exists
    have h2' : 0 < e := h2
    obtain ⟨R,hR,hev⟩ := mean_bounds hf hw hs hη hc hd hE ht hq h2' h3
    have hv := (value_limit hf hw hs hη hQ hd hE ht
      (show 0 < 1+q-2*e by linarith [(abs_le.mp hq).1])).add hR
    rw [add_zero] at hv
    filter_upwards [hev,hv.eventually_lt_const h1] with n h4 h5
    have := (h4 (T n) (hT n).meas (hT n).mem).1
    unfold a b
    linarith
  have hlow {y : ℝ} (hy : y < C) : ∀ᶠ n in atTop, y < b n := by
    have hcont : Tendsto (fun e : ℝ => shrink (1+2*e) * C) (𝓝[>] 0) (𝓝 C) := by
      have h1 : Tendsto (fun e : ℝ => 1+2*e) (𝓝 0) (𝓝 1) := by
        have : Continuous fun e : ℝ => 1+2*e := by fun_prop
        simpa using this.tendsto 0
      have h2 := ((h1.rpow_const (p := (-1/3:ℝ)) (Or.inl one_ne_zero)).mul_const C)
      rw [Real.one_rpow,one_mul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨e,h1,h2,h3⟩ := ((hcont.eventually_const_lt hy).and
      ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
        ((eventually_le_nhds (show (0:ℝ) < 1/8 by norm_num)).filter_mono nhdsWithin_le_nhds))).exists
    have h2' : 0 < e := h2
    obtain ⟨R,hR,hev⟩ := mean_bounds hf hw hs hη hc hd hE ht (q := 0) (by norm_num) h2' h3
    have hv := ((value_limit hf hw hs hη hQ hd hE ht (show 0 < 1+2*e by linarith)).sub hR).sub ho
    rw [sub_zero,sub_zero] at hv
    filter_upwards [hev,hv.eventually_const_lt h1] with n h4 h5
    have := (h4 (T n) (hT n).meas (hT n).mem).2 (o n) (hT n).near
    unfold b
    linarith
  have h1 : shrink (1+0) * C = C := by simp [shrink]
  let V := fun (n : ℕ) (q : ℝ) => min (-b n + q * a n) (-(shrink (1+q) * C))
  have hlim (q : ℝ) (hq : |q| ≤ 1/2) :
      Tendsto (fun n => V n q) atTop (𝓝 (-C * (1+q)^(-1/3:ℝ))) := by
    have e1 : -C * (1+q)^(-1/3:ℝ) = -(shrink (1+q) * C) := by unfold shrink; ring
    rw [e1]
    refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
    · filter_upwards [hup q hq (show shrink (1+q)*C < -y by linarith)] with n hn
      exact lt_min (by linarith) hy
    · exact Eventually.of_forall fun n => (min_le_right _ _).trans_lt hy
  have hdlim : Tendsto (fun n => -b n - V n 0) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
    · refine Eventually.of_forall fun n => hy.trans_le ?_
      have : V n 0 ≤ -b n + 0 * a n := min_le_left _ _
      linarith
    · filter_upwards [hlow (show C - y < C by linarith)] with n hn
      have : -b n - y < V n 0 := lt_min (by linarith) (by rw [h1]; linarith)
      linarith
  obtain ⟨r1,r2,_⟩ := cube_root_correction hlim hdlim
    (fun n => ⟨(min_le_left _ _).trans (by linarith),by linarith⟩)
    (fun n q _ => min_le_left _ _)
  exact ⟨r1,r2⟩

theorem scale_sq (n : ℕ) : (n:ℝ)^(2/3:ℝ) = widthScale n^2 := by
  rw [widthScale,← Real.rpow_natCast,← Real.rpow_mul n.cast_nonneg]; norm_num

/-- **The factor four.** Let f be a positive continuously differentiable density and let s be
the unique and well determined best cuts of k ≥ 2 bins of width at least w > 0. There is a
number m > 0 with the following property. Fit k bins to n observations by least squares, up to
an error o n with n^(2/3) o n → 0 in the training score. Then the expected loss exceeds the
smallest loss by about m n^(-2/3), and the expected gap between the test and the training score
is about 4 m n^(-2/3). -/
theorem factor_four (hf : Density f) (hw : 0 < w) (hk : 2 ≤ k) (hb : BestCuts f k w s) :
    ∃ m > 0, ∀ (o : ℕ → ℝ) (T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ),
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * o n) atTop (𝓝 0) → (∀ n, Fits w (o n) (T n)) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (meanLoss f (T n) - loss f (average f s)))
        atTop (𝓝 m) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * meanGap f (T n)) atTop (𝓝 (4*m)) := by
  obtain ⟨C,hC,h⟩ := limits hf hw hk hb
  refine ⟨C/3,by positivity,fun o T ho hT => ?_⟩
  simp only [scale_sq] at ho ⊢
  obtain ⟨h1,h2⟩ := h o T ho hT
  constructor
  · simpa only [risk_eq hf hw (hT _).meas (hT _).mem] using h1
  · have h3 := h1.add h2
    rw [show C/3+C = 4*(C/3) by ring] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [gap_eq hf hw hb.mem hn (hT n).meas (hT n).mem,mul_add]

end OracleCount.FactorFour
