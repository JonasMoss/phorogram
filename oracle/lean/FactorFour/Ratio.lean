module
public import FactorFour.Bounds
public import FactorFour.Positive
public import HistogramAIC.Calibration
public import HaarRisk.PaperKmt
import Mathlib.Tactic

/-! The factor four for any way of fitting whose loss and training gain have the expansion
`Scores`. Least squares and likelihood are both of this form. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot HistogramAIC HaarRisk Information Penalised
variable {k n : ℕ} {w η : ℝ} {P : Problem k} {f : ℝ → ℝ} {Q : (Fin (k+1) → ℝ) → ℝ}

/-- The excess loss and the training gain of the fit with cuts t on the sample X. -/
abbrev Curve (k : ℕ) := ∀ n : ℕ, (Fin n → ℝ) → (Fin (k+1) → ℝ) → ℝ

/-- The size of the errors when the empirical process is at most δ. -/
def slack (n : ℕ) (δ : ℝ) : ℝ := (1 + Real.log n) * (δ^2 + 1/(n:ℝ)^2)

/-- Up to small errors the gain is noise minus the excess loss of the best histogram with the
same cuts, and the risk is that excess loss. -/
def Scores (P : Problem k) (w : ℝ) (risk gain : Curve k) : Prop :=
  ∀ e > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (δ q : ℝ), |q| ≤ 1/2 →
    (∀ i, X i ∈ Ico (0:ℝ) 1) → (∀ x ∈ Icc (0:ℝ) 1, |G P.f X x| ≤ δ) → ∀ t ∈ Cuts k w,
      |gain n X t - q * risk n X t - (noise P X t - (1+q) * excess P t)| ≤
        e * excess P t + K * slack n δ

theorem slack_ge (hn : 0 < n) (δ : ℝ) : δ^2 ≤ slack n δ := by
  have h : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h2 : 0 ≤ 1/(n:ℝ)^2 := by positivity
  unfold slack
  nlinarith [sq_nonneg δ,mul_nonneg h (add_nonneg (sq_nonneg δ) h2)]

/-- Almost surely every observation lies in [0,1). -/
theorem sample_in (hf : Density f) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∀ i, X i ∈ Ico (0:ℝ) 1 := by
  have := hf.prob
  have h : ∀ᵐ x ∂densLaw f, x ∈ Ico (0:ℝ) 1 := by
    unfold densLaw
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (Measure.ae_ne volume 1)]
      with x hx h1
    exact ⟨hx.1.le,hx.2.lt_of_ne h1⟩
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae h

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin n → ℝ} {Y : Ω → ℝ → ℝ} {D Z : Ω → ℝ} {r : ℝ}

/-- The error terms vanish in mean. -/
theorem rest_mean [NeZero n] (hf : Density f) (h : CountComparison μ f n r X Y D Z)
    {K₁ K₂ S θ : ℝ} (hK₁ : 0 ≤ K₁) (hS : 0 ≤ S) (hθ : 0 < θ) (hr : r ≤ θ^2) :
    haveI := hf.prob
    let m := widthScale n
    let R := fun ω => rest K₁ K₂ S θ m (√(slack n (discrepancy (densLaw f) (X ω)))) (m*m/n*D ω) (Z ω)
    Integrable R μ ∧ (∫ ω, R ω ∂μ) ≤ K₁*(2*((1+Real.log n)/m)) + 4*S*θ + K₂/m := by
  have := hf.prob
  let m := widthScale n
  have hm : 0 < m := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)) _
  have hs : MeasurePreserving X μ (sampleLaw f n) := h.sample
  have hi : Integrable (fun ω => discrepancy (densLaw f) (X ω) ^ 2) μ :=
    (hs.integrable_comp (disc_int hf n).aestronglyMeasurable).mpr (disc_int hf n)
  have hd : (∫ ω, discrepancy (densLaw f) (X ω) ^ 2 ∂μ) ≤ 1/(n:ℝ) := by
    rw [mp_int hs (disc_int hf n).aestronglyMeasurable]
    exact discrepancy_second _
  have hn : 0 < n := NeZero.pos n
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hsq (ω : Ω) : √(slack n (discrepancy (densLaw f) (X ω)))^2 =
      slack n (discrepancy (densLaw f) (X ω)) :=
    Real.sq_sqrt ((sq_nonneg _).trans (slack_ge hn _))
  have hi' : Integrable (fun ω => √(slack n (discrepancy (densLaw f) (X ω)))^2) μ := by
    simp only [hsq]
    exact (hi.add (integrable_const _)).const_mul _
  have ha := (hi'.const_mul (m^2)).const_mul K₁
  have hb : Integrable (fun ω => 2*S*((m*m/n*D ω)^2/θ + θ)) μ :=
    ((h.error.div_const θ).add (integrable_const θ)).const_mul _
  have hc : Integrable (fun ω => K₂*(Z ω^2/m)) μ := (h.normal.div_const m).const_mul K₂
  have hab : Integrable (fun ω => K₁*(m^2*√(slack n (discrepancy (densLaw f) (X ω)))^2) +
    2*S*((m*m/n*D ω)^2/θ + θ)) μ := ha.add hb
  refine ⟨hab.add hc,?_⟩
  unfold rest
  dsimp only
  rw [integral_add hab hc,integral_add ha hb,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add (h.error.div_const θ) (integrable_const θ),integral_div,
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_div,h.second]
  have h1 : (∫ ω, (m*m/n*D ω)^2 ∂μ)/θ ≤ θ := by
    rw [div_le_iff₀ hθ]; exact (h.bound.trans hr).trans_eq (sq θ)
  have h2 : m^2*(∫ ω, √(slack n (discrepancy (densLaw f) (X ω)))^2 ∂μ) ≤
      2*((1+Real.log n)/m) := by
    simp only [hsq]
    have e : (∫ ω, slack n (discrepancy (densLaw f) (X ω)) ∂μ) =
        (1+Real.log n)*((∫ ω, discrepancy (densLaw f) (X ω)^2 ∂μ) + 1/(n:ℝ)^2) := by
      unfold slack
      rw [integral_const_mul,integral_add hi (integrable_const _),integral_const,probReal_univ,
        one_smul]
    have h3 : 1/(n:ℝ)^2 ≤ 1/n := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add hd h3) (show 0 ≤ 1+Real.log n by positivity)
    rw [e]
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg m)).trans_eq ?_
    rw [← scale_cube n]; change m^2*(_*(1/m^3+1/m^3)) = _; field_simp; ring
  have h3 := mul_le_mul_of_nonneg_left h2 hK₁
  have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h1 θ) (show 0 ≤ 2*S by positivity)
  have e2 : K₂*(1/m) = K₂/m := by ring
  change K₁*(m^2*_) + 2*S*(_+θ) + K₂*(1/m) ≤ _ + 4*S*θ + K₂/m
  linarith

omit [IsProbabilityMeasure μ] in
theorem coupled [NeZero n] (hf : Density f) (h : CountComparison μ f n r X Y D Z) :
    haveI := hf.prob
    ∀ᵐ ω ∂μ, Coupled f (widthScale n) (X ω) (Y ω) (√(slack n (discrepancy (densLaw f) (X ω))))
      (widthScale n*widthScale n/n*D ω) (Z ω) := by
  have hm : 0 < widthScale n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)) _
  filter_upwards [h.diff] with ω hω
  refine ⟨fun x hx => (G_le hf _ hx).trans (Real.le_sqrt_of_sq_le (slack_ge (NeZero.pos n) _)),fun x hx => ?_⟩
  rw [abs_mul,abs_of_pos hm,show widthScale n*widthScale n/n*D ω =
    widthScale n*(widthScale n/n*D ω) by ring]
  exact mul_le_mul_of_nonneg_left (hω x hx) hm.le

theorem scale_sq (n : ℕ) : (n:ℝ)^(2/3:ℝ) = widthScale n^2 := by
  rw [widthScale,← Real.rpow_natCast,← Real.rpow_mul n.cast_nonneg]; norm_num

/-- log n is of smaller order than n^(1/3). -/
theorem log_scale : Tendsto (fun n : ℕ => Real.log n/widthScale n) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop

/-- Everything known about the problem that the comparison uses. -/
structure Setting (P : Problem k) (w η c d : ℝ) (E : Paths k → ℝ) : Prop where
  dens : Density P.f
  pos : 0 < w
  mem : P.s ∈ Cuts k w
  cont : ContinuousOn P.D (Cuts k w)
  room : Room k w P.s η
  coer : Coercive P w c
  dpos : 0 < d
  int : Integrable E (paths k)
  tame : ∀ᵐ p ∂paths k, Tame P η d (E p) p

/-- Both sides of the comparison, in mean. -/
theorem mean_bounds {c d : ℝ} {E : Paths k → ℝ} (hP : Setting P w η c d E) {risk gain : Curve k}
    (hS : Scores P w risk gain) {q e : ℝ} (hq : |q| ≤ 1/2) (he : 0 < e) (he' : e ≤ 1/8) :
    ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ T : (Fin n → ℝ) → Fin (k+1) → ℝ, (∀ X, T X ∈ Cuts k w) →
      Integrable (fun X => risk n X (T X)) (sampleLaw P.f n) →
      Integrable (fun X => gain n X (T X)) (sampleLaw P.f n) →
      widthScale n^2 * ((∫ X, gain n X (T X) ∂sampleLaw P.f n) -
          q * ∫ X, risk n X (T X) ∂sampleLaw P.f n) ≤
        value P η (widthScale n) (1+q-2*e) + R n ∧
      ∀ o : ℝ, (∀ᵐ X ∂sampleLaw P.f n, ∀ u ∈ Cuts k w, gain n X u ≤ gain n X (T X) + o) →
        value P η (widthScale n) (1+2*e) ≤
          widthScale n^2 * (∫ X, gain n X (T X) ∂sampleLaw P.f n) + widthScale n^2 * o + R n := by
  obtain ⟨hf,hw,hs,hD,hη,hc,hd,hE,ht⟩ := hP
  have := hf.prob
  obtain ⟨K,hK,hev⟩ := hS e he
  obtain ⟨K₁,K₂,hK₁,_,hU⟩ := upper hf hw hs hD hη hc hq he he' hK
  obtain ⟨L₁,L₂,hL₁,_,hL⟩ := lower hf hw hs hη hc he hK
  obtain ⟨C,c₀,hC,hc₀,hk⟩ := exists_uniformKMT
  let S := ∑ j, |P.coef j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let θ := fun n => √(|kmtRate C c₀ n| + 1/widthScale n)
  have hθ : Tendsto θ atTop (𝓝 0) := by
    simpa [θ] using (((kmtRate_tendsto C c₀).abs.add (scale_top.const_div_atTop 1)).sqrt)
  have hlog : Tendsto (fun n : ℕ => 2*((1+Real.log n)/widthScale n)) atTop (𝓝 0) := by
    simpa [add_div] using ((scale_top.const_div_atTop 1).add log_scale).const_mul 2
  let A := fun n : ℕ => (K₁*(2*((1+Real.log n)/widthScale n)) + 4*S*θ n + K₂/widthScale n)
  let A' := fun n : ℕ => (L₁*(2*((1+Real.log n)/widthScale n)) + 4*S*θ n + L₂/widthScale n)
  have hA : Tendsto A atTop (𝓝 0) := by
    simpa [A] using ((hlog.const_mul K₁).add (hθ.const_mul (4*S))).add
      (scale_top.const_div_atTop K₂)
  have hA' : Tendsto A' atTop (𝓝 0) := by
    simpa [A'] using ((hlog.const_mul L₁).add (hθ.const_mul (4*S))).add
      (scale_top.const_div_atTop L₂)
  refine ⟨fun n => max (A n) (A' n),by simpa using hA.max hA',?_⟩
  filter_upwards [hev,eventually_gt_atTop 0,scale_top.eventually (eventually_ge_atTop 1)]
    with n hsc hn hm1 T hTm hri hgi
  have := NeZero.mk hn.ne'
  have hm : 0 < widthScale n := by linarith
  obtain ⟨Ω,_,μ,_,X,Y,D,Z,h⟩ := hk.compare hC hc₀ hf.h1 hn
  have hsX : MeasurePreserving X μ (sampleLaw P.f n) := h.sample
  have hθn : 0 < θ n := by unfold θ; positivity
  have hrate : kmtRate C c₀ n ≤ θ n^2 := by
    have : θ n^2 = |kmtRate C c₀ n| + 1/widthScale n := Real.sq_sqrt (by positivity)
    rw [this]; exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  have hin := hsX.quasiMeasurePreserving.ae (sample_in hf n)
  have hgi' : Integrable (fun ω => gain n (X ω) (T (X ω))) μ := (hsX.integrable_comp hgi.aestronglyMeasurable).mpr hgi
  have hcp := coupled hf h
  constructor
  · obtain ⟨iR,hR⟩ := rest_mean (K₂ := K₂) hf h hK₁ hS hθn hrate
    obtain ⟨iV,hV,aV⟩ := gaussian_value hf hw hs hη hd hE ht h hm1
      (show 0 < 1+q-2*e by linarith [(abs_le.mp hq).1])
    have hi := (hgi.sub (hri.const_mul q)).const_mul (widthScale n^2)
    have hi' := (hsX.integrable_comp hi.aestronglyMeasurable).mpr hi
    have hle := integral_mono_ae hi' (iV.add iR) (by
      filter_upwards [hcp,aV,hin] with ω h1 h2 h3
      refine hU n (X ω) (Y ω) _ _ _ _ _ hm hθn h1 h2 _ (hTm (X ω)) _ ?_
      have h4 := (abs_le.mp (hsc (X ω) _ q hq h3 (fun x hx => G_le hf (X ω) hx) _ (hTm (X ω)))).2
      rw [Real.sq_sqrt ((sq_nonneg _).trans (slack_ge hn _))]
      simp only [Pi.sub_apply]
      linarith)
    have e1 := mp_int hsX hi.aestronglyMeasurable
    simp only [Function.comp_def] at hle
    rw [e1] at hle
    simp only [Pi.add_apply] at hle
    rw [integral_add iV iR,hV] at hle
    have e2 : (∫ X, widthScale n^2 * ((fun X => gain n X (T X)) - fun X => q * risk n X (T X)) X
        ∂sampleLaw P.f n) = widthScale n^2 * ((∫ X, gain n X (T X) ∂sampleLaw P.f n) -
          q * ∫ X, risk n X (T X) ∂sampleLaw P.f n) := by
      rw [integral_const_mul]
      simp only [Pi.sub_apply]
      rw [integral_sub hgi (hri.const_mul q),integral_const_mul]
    rw [e2] at hle
    exact hle.trans (by linarith [hR,le_max_left (A n) (A' n)])
  · intro o hT'
    obtain ⟨iR,hR⟩ := rest_mean (K₂ := L₂) hf h hL₁ hS hθn hrate
    obtain ⟨iV,hV,_⟩ := gaussian_value hf hw hs hη hd hE ht h hm1 (show 0 < 1+2*e by linarith)
    have i1 : Integrable (fun ω => widthScale n^2 * gain n (X ω) (T (X ω)) +
      widthScale n^2 * o) μ := (hgi'.const_mul _).add (integrable_const _)
    have hle := integral_mono_ae iV (i1.add iR) (by
      filter_upwards [hcp,hin,hsX.quasiMeasurePreserving.ae hT'] with ω h1 h3 h5
      refine (hL n (X ω) (Y ω) _ _ _ _ _ hm hθn h1 (gain n (X ω) (T (X ω)) + o)
        fun u hu => ?_).trans_eq (by simp only [Pi.add_apply]; ring)
      have h4 := (abs_le.mp (hsc (X ω) _ 0 (by norm_num) h3 (fun x hx => G_le hf (X ω) hx) _ hu)).1
      rw [Real.sq_sqrt ((sq_nonneg _).trans (slack_ge hn _))]
      have h6 := h5 u hu
      linarith)
    simp only [Pi.add_apply] at hle
    rw [hV,integral_add i1 iR,integral_add (hgi'.const_mul _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul] at hle
    have e1 := mp_int hsX hgi.aestronglyMeasurable
    have e2 : (∫ ω, gain n (X ω) (T (X ω)) ∂μ) = ∫ X, gain n X (T X) ∂sampleLaw P.f n := e1
    change _ ≤ widthScale n^2 * (∫ ω, gain n (X ω) (T (X ω)) ∂μ) + _ + _ at hle
    rw [e2] at hle
    exact hle.trans (by linarith [hR,le_max_right (A n) (A' n)])

/-- The limits, with the constant written out. -/
theorem limits_at {c d : ℝ} {E : Paths k → ℝ} (hP : Setting P w η c d E) (hQ : Approx P Q)
    {risk gain : Curve k} (hS : Scores P w risk gain)
    (o : ℕ → ℝ) (T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ)
    (ho : Tendsto (fun n => widthScale n^2 * o n) atTop (𝓝 0)) (hTm : ∀ n X, T n X ∈ Cuts k w)
    (hT : ∀ᶠ n in atTop, Integrable (fun X => risk n X (T n X)) (sampleLaw P.f n) ∧
        Integrable (fun X => gain n X (T n X)) (sampleLaw P.f n) ∧
        ∀ᵐ X ∂sampleLaw P.f n, ∀ u ∈ Cuts k w, gain n X u ≤ gain n X (T n X) + o n) :
    Tendsto (fun n => widthScale n^2 * ∫ X, risk n X (T n X) ∂sampleLaw P.f n) atTop
      (𝓝 (constant P Q/3)) ∧
    Tendsto (fun n => widthScale n^2 * ∫ X, gain n X (T n X) ∂sampleLaw P.f n) atTop
      (𝓝 (constant P Q)) := by
  have hP' := hP
  obtain ⟨hf,hw,hs,hD,hη,hc,hd,hE,ht⟩ := hP'
  let C := constant P Q
  let a := fun n => widthScale n^2 * ∫ X, risk n X (T n X) ∂sampleLaw P.f n
  let b := fun n => widthScale n^2 * ∫ X, gain n X (T n X) ∂sampleLaw P.f n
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
    obtain ⟨R,hR,hev⟩ := mean_bounds hP hS hq h2' h3
    have hv := (value_limit hf hD hη hQ hd hE ht
      (show 0 < 1+q-2*e by linarith [(abs_le.mp hq).1])).add hR
    rw [add_zero] at hv
    filter_upwards [hT,hev,hv.eventually_lt_const h1] with n h7 h4 h5
    have := (h4 (T n) (hTm n) h7.1 h7.2.1).1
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
    obtain ⟨R,hR,hev⟩ := mean_bounds hP hS (q := 0) (by norm_num) h2' h3
    have hv := ((value_limit hf hD hη hQ hd hE ht (show 0 < 1+2*e by linarith)).sub hR).sub ho
    rw [sub_zero,sub_zero] at hv
    filter_upwards [hT,hev,hv.eventually_const_lt h1] with n h7 h4 h5
    have := (h4 (T n) (hTm n) h7.1 h7.2.1).2 (o n) h7.2.2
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

/-- The limits with the scale written as widthScale n = n^(1/3). -/
theorem limits (hf : Density P.f) (hw : 0 < w) (hk : 2 ≤ k) (hr : Regular P.D w P.s)
    (hb : BestFor P.D w P.s) (hj : ∀ j, j ≠ 0 → j ≠ Fin.last k → P.coef j ≠ 0)
    {risk gain : Curve k} (hS : Scores P w risk gain) :
    ∃ C > 0, ∀ (o : ℕ → ℝ) (T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ),
      Tendsto (fun n => widthScale n^2 * o n) atTop (𝓝 0) → (∀ n X, T n X ∈ Cuts k w) →
      (∀ᶠ n in atTop, Integrable (fun X => risk n X (T n X)) (sampleLaw P.f n) ∧
        Integrable (fun X => gain n X (T n X)) (sampleLaw P.f n) ∧
        ∀ᵐ X ∂sampleLaw P.f n, ∀ u ∈ Cuts k w, gain n X u ≤ gain n X (T n X) + o n) →
      Tendsto (fun n => widthScale n^2 * ∫ X, risk n X (T n X) ∂sampleLaw P.f n) atTop (𝓝 (C/3)) ∧
      Tendsto (fun n => widthScale n^2 * ∫ X, gain n X (T n X) ∂sampleLaw P.f n) atTop (𝓝 C) := by
  have hs := hb.mem
  have hD := hr.cont
  obtain ⟨c,hc⟩ := coercive hw hr hb
  obtain ⟨η,hη⟩ := exists_room hw hb
  obtain ⟨Q,_,hQs,_,hQa⟩ := expansion hr hb
  have hQ : Approx P Q := ⟨hQs,hQa⟩
  obtain ⟨d,hd,E,hE,ht⟩ := exists_tame hf hc hη
  exact ⟨constant P Q,constant_pos hf hD hw hk hs hj hη hQ hd hE ht,
    limits_at ⟨hf,hw,hs,hD,hη,hc,hd,hE,ht⟩ hQ hS⟩

end OracleCount.FactorFour
