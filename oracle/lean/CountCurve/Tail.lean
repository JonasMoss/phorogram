import CountCurve.Row

/-! # The mean of a fixed step function minus f, over an independent sample

`mean_tail` is an exponential bound for the mean of a bounded function. `step_tail` applies it to a
step function with small loss: its mean error over an independent sample is that of f itself, up to
an amount that is small with exponentially high probability. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot

private theorem mgf_step {P : Measure ℝ} [IsProbabilityMeasure P] {h : ℝ → ℝ} (hm : Measurable h)
    {M V l : ℝ} (hM : ∀ x, |h x| ≤ M) (hV : ∫ x, h x^2 ∂P ≤ V) (hl0 : 0 ≤ l) (hl : l*(2*M) ≤ 1) :
    Integrable (fun x => Real.exp (l*(h x - ∫ x, h x ∂P))) P ∧
    ∫ x, Real.exp (l*(h x - ∫ x, h x ∂P)) ∂P ≤ Real.exp (l^2*V) := by
  have hb : ∀ g : ℝ → ℝ, Measurable g → (∃ B, ∀ x, |g x| ≤ B) → Integrable g P := fun g hg ⟨B, hB⟩ =>
    Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun x => hB x)
  have ih : Integrable h P := hb h hm ⟨M, hM⟩
  have ih2 : Integrable (fun x => h x^2) P := hb _ (hm.pow_const 2) ⟨M^2, fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
  have hmM : |∫ x, h x ∂P| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := h) (C := M) (ae_of_all _ hM)
    simpa using this
  obtain ⟨m, hmdef⟩ : ∃ m, m = ∫ x, h x ∂P := ⟨_, rfl⟩
  rw [← hmdef] at hmM ⊢
  have hx : ∀ x, |l*(h x - m)| ≤ 1 := fun x => by
    rw [abs_mul, abs_of_nonneg hl0]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hl0) hl
    linarith [abs_sub (h x) m, hM x]
  have hem : Measurable fun x => Real.exp (l*(h x - m)) := by fun_prop
  have ie : Integrable (fun x => Real.exp (l*(h x - m))) P := hb _ hem ⟨Real.exp 1, fun x => by
    rw [Real.abs_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hx x))⟩
  refine ⟨ie, ?_⟩
  have i1 : Integrable (fun x => (1 - l*m + l^2*m^2) + (l - 2*l^2*m)*h x) P :=
    (integrable_const _).add (ih.const_mul _)
  have i2 : Integrable (fun x => l^2*h x^2) P := ih2.const_mul _
  have h2 := integral_mono ie (i1.add i2) fun x => by
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hx x))).2
    show Real.exp (l*(h x - m)) ≤ ((1 - l*m + l^2*m^2) + (l - 2*l^2*m)*h x) + l^2*h x^2
    linarith [show (l*(h x - m))^2 = l^2*m^2 - 2*l^2*m*h x + l^2*h x^2 by ring]
  have e3 : ∫ x, (((1 - l*m + l^2*m^2) + (l - 2*l^2*m)*h x) + l^2*h x^2) ∂P =
      (1 - l*m + l^2*m^2) + (l - 2*l^2*m)*m + l^2*∫ x, h x^2 ∂P := by
    rw [integral_add i1 i2, integral_add (integrable_const _) (ih.const_mul _),
      integral_const_mul, integral_const_mul, ← hmdef]
    simp
  replace h2 := h2.trans_eq e3
  have h3 := Real.add_one_le_exp (l^2*V)
  linarith [mul_le_mul_of_nonneg_left hV (sq_nonneg l), sq_nonneg (l*m),
    show (l*m)^2 = l^2*m^2 by ring, show (l - 2*l^2*m)*m = l*m - 2*(l^2*m^2) by ring]

theorem mean_tail {P : Measure ℝ} [IsProbabilityMeasure P] {h : ℝ → ℝ} (hm : Measurable h)
    {M V l : ℝ} (hM : ∀ x, |h x| ≤ M) (hV : ∫ x, h x^2 ∂P ≤ V) {n : ℕ} (hn : 0 < n) (s : ℝ)
    (hl0 : 0 ≤ l) (hl : l*(2*M) ≤ 1) :
    (Measure.pi fun _ : Fin n => P).real {Y | s ≤ (∑ i, h (Y i))/n - ∫ x, h x ∂P} ≤
      Real.exp (-(l*s*n) + l^2*V*n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨ie, h1⟩ := mgf_step hm hM hV hl0 hl
  obtain ⟨m, hmdef⟩ : ∃ m, m = ∫ x, h x ∂P := ⟨_, rfl⟩
  rw [← hmdef] at ie h1 ⊢
  have h0 : 0 ≤ ∫ x, Real.exp (l*(h x - m)) ∂P := integral_nonneg fun _ => (Real.exp_pos _).le
  have e2 : ∀ Y : Fin n → ℝ, ∏ i, Real.exp (l*(h (Y i) - m)) =
      Real.exp (l*n*((∑ i, h (Y i))/n - m)) := fun Y => by
    rw [← Real.exp_sum]; congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have i3 : Integrable (fun Y : Fin n → ℝ => ∏ i, Real.exp (l*(h (Y i) - m)))
      (Measure.pi fun _ => P) :=
    Integrable.fintype_prod (ι := Fin n) (E := ℝ) (μ := fun _ => P)
      (f := fun _ x => Real.exp (l*(h x - m))) fun _ => ie
  have i4 : ∫ Y : Fin n → ℝ, ∏ i, Real.exp (l*(h (Y i) - m)) ∂(Measure.pi fun _ => P) =
      (∫ x, Real.exp (l*(h x - m)) ∂P)^n := by
    rw [integral_fintype_prod_eq_pow (fun x => Real.exp (l*(h x - m))), Fintype.card_fin]
  have h4 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun Y : Fin n → ℝ =>
    Finset.prod_nonneg fun i _ => (Real.exp_pos (l*(h (Y i) - m))).le) i3 (Real.exp (l*n*s))
  rw [i4] at h4
  have h5 : (∫ x, Real.exp (l*(h x - m)) ∂P)^n ≤ Real.exp (l^2*V*n) := by
    refine (pow_le_pow_left₀ h0 h1 n).trans_eq ?_
    rw [← Real.exp_natCast_mul]; ring_nf
  have h6 : {Y : Fin n → ℝ | s ≤ (∑ i, h (Y i))/n - m} ⊆
      {Y | Real.exp (l*n*s) ≤ ∏ i, Real.exp (l*(h (Y i) - m))} := fun Y hY => by
    simp only [mem_ofPred_eq, e2] at hY ⊢
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hY (by positivity))
  refine (measureReal_mono h6).trans ?_
  have h7 : Real.exp (-(l*s*n) + l^2*V*n) = Real.exp (l^2*V*n) / Real.exp (l*n*s) := by
    rw [← Real.exp_sub]; ring_nf
  rw [h7, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h4.trans h5

/-- Integrals against the law with density f. -/
theorem law_integral {f g : ℝ → ℝ} (H : Dens f g) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂densLaw f = ∫ x in (0:ℝ)..1, φ x * f x := by
  rw [densLaw, integral_withDensity_eq_integral_toReal_smul
    H.cont.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (H.nonneg x)]; ring

/-- The step function with heights g. -/
def stepFn {k : ℕ} (c : Fin (k+1) → ℝ) (g : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ i, (Ico (c i.castSucc) (c i.succ)).indicator (fun _ => g i) x

variable {k n : ℕ} {c : Fin (k+1) → ℝ} {g : Fin k → ℝ}

theorem stepFn_meas : Measurable (stepFn c g) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico

theorem stepFn_mem (hc : BinNumber.Cuts c) {i : Fin k} {x : ℝ}
    (hx : x ∈ Ico (c i.castSucc) (c i.succ)) : stepFn c g x = g i := by
  unfold stepFn
  rw [Finset.sum_eq_single i, indicator_of_mem hx]
  · intro j _ hj
    refine indicator_of_notMem (fun h => ?_) _
    rcases lt_or_gt_of_ne hj with e | e
    · exact (h.2.trans_le (hc.mono.monotone (Fin.succ_le_castSucc_iff.mpr e))).not_ge hx.1
    · exact (hx.2.trans_le (hc.mono.monotone (Fin.succ_le_castSucc_iff.mpr e))).not_ge h.1
  · simp

theorem stepFn_bound {M : ℝ} (hc : BinNumber.Cuts c) (hM0 : 0 ≤ M) (hM : ∀ i, |g i| ≤ M) (x : ℝ) :
    |stepFn c g x| ≤ M := by
  by_cases h : ∃ i : Fin k, x ∈ Ico (c i.castSucc) (c i.succ)
  · obtain ⟨i, hi⟩ := h; rw [stepFn_mem hc hi]; exact hM i
  · push Not at h
    have : stepFn c g x = 0 := Finset.sum_eq_zero fun i _ => indicator_of_notMem (h i) _
    rw [this, abs_zero]; exact hM0

/-- Integrals of a function of the step function and x, bin by bin. -/
theorem step_int (hc : BinNumber.Cuts c) {G : ℝ → ℝ → ℝ} (hG : ∀ r, Continuous (G r)) :
    ∫ x in (0:ℝ)..1, G (stepFn c g x) x = ∑ i, ∫ x in c i.castSucc..c i.succ, G (g i) x := by
  have e : ∀ i : Fin k, ∀ᵐ x, x ∈ uIoc (c i.castSucc) (c i.succ) →
      G (g i) x = G (stepFn c g x) x := fun i => by
    filter_upwards [Measure.ae_ne volume (c i.succ)] with x hx h
    rw [uIoc_of_le (hc.lt i).le] at h
    rw [stepFn_mem hc ⟨h.1.le, h.2.lt_of_ne hx⟩]
  have hi : ∀ j < k, IntervalIntegrable (fun x => G (stepFn c g x) x) volume
      (if h : j < k+1 then c ⟨j,h⟩ else 0) (if h : j+1 < k+1 then c ⟨j+1,h⟩ else 0) := fun j hj => by
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    exact ((hG (g ⟨j,hj⟩)).intervalIntegrable _ _).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (e ⟨j,hj⟩))
  have h := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [dite_eq_left (by omega), dite_eq_left (by omega)] at h
  have h0 : c ⟨0, by omega⟩ = 0 := hc.first
  have h1 : c ⟨k, by omega⟩ = 1 := hc.last
  rw [h0, h1] at h
  rw [← h, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]
  exact (intervalIntegral.integral_congr_ae (e i)).symm

/-- The mean of f itself over the sample, minus its expectation. -/
def center (f : ℝ → ℝ) (Y : Fin n → ℝ) : ℝ := (∑ i, ext f (Y i))/n - ∫ x in (0:ℝ)..1, ext f x^2

theorem massErr_step (hc : BinNumber.Cuts c) {f : ℝ → ℝ} (h : H1Density f) (hn : 0 < n)
    (Y : Fin n → ℝ) : ∑ i, g i * massErr f Y (c i.castSucc) (c i.succ) - center f Y =
      (∑ i, (stepFn c g (Y i) - ext f (Y i)))/n - ∫ x, (stepFn c g x - ext f x) ∂densLaw f := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have := h.prob
  have hE := h.dens
  have i1 : Integrable (stepFn c g) (densLaw f) := integrable_finsetSum _ fun i _ =>
    (integrable_const _).indicator measurableSet_Ico
  obtain ⟨F, hF⟩ : ∃ F, ∀ x, |ext f x| ≤ F := by
    obtain ⟨F, hF⟩ := density_bound h
    exact ⟨F, fun x => by rw [abs_of_nonneg (hE.nonneg x)]; exact hF x⟩
  have i2 : Integrable (ext f) (densLaw f) :=
    Integrable.of_bound hE.cont.aestronglyMeasurable F (ae_of_all _ hF)
  have e1 : ∫ x, ext f x ∂densLaw f = ∫ x in (0:ℝ)..1, ext f x^2 := by
    rw [← h.law_ext, law_integral hE]; simp only [sq]
  have e2 : ∫ x, stepFn c g x ∂densLaw f =
      ∑ i, g i * (prim f (c i.succ) - prim f (c i.castSucc)) := by
    unfold stepFn
    rw [integral_finsetSum _ fun i _ => (integrable_const _).indicator measurableSet_Ico]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    rw [← h.law_ext, densLaw_Ico hE (hc.mem _).1 (hc.lt i).le (hc.mem _).2,
      prim_ext (hc.mem _), prim_ext (hc.mem _)]
  have e3 : ∑ i, stepFn c g (Y i) = n * ∑ i, g i * sampleMass Y (c i.castSucc) (c i.succ) := by
    unfold stepFn
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold sampleMass
    rw [mul_left_comm, mul_div_cancel₀ _ hn', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [indicator, mem_Ico]
  rw [integral_sub i1 i2, Finset.sum_sub_distrib, e1, e2, e3, center]
  unfold massErr
  simp only [mul_sub, Finset.sum_sub_distrib]
  field_simp
  ring

/-- The mean square of a step function minus f is at most its loss times the largest height. -/
theorem step_sq {f : ℝ → ℝ} (h : H1Density f) {F : ℝ} (hF : ∀ x, ext f x ≤ F) {L : ℝ}
    (hC : BinNumber.Cuts c) (hL : ∑ i, ∫ x in c i.castSucc..c i.succ, (g i - ext f x)^2 ≤ L) :
    ∫ x, (stepFn c g x - ext f x)^2 ∂densLaw f ≤ F*L := by
  have hE := h.dens
  have hF0 : 0 ≤ F := (hE.nonneg 0).trans (hF 0)
  have hi : ∀ r a b, IntervalIntegrable (fun x => (r - ext f x)^2) volume a b := fun r a b =>
    Continuous.intervalIntegrable (by have := hE.cont; fun_prop) _ _
  let H := fun x => stepFn c g x - ext f x
  change ∫ x, H x^2 ∂densLaw f ≤ F*L
  rw [← h.law_ext, law_integral hE]
  have e : ∫ x in (0:ℝ)..1, H x^2 * ext f x =
      ∑ i, ∫ x in c i.castSucc..c i.succ, (g i - ext f x)^2 * ext f x :=
    step_int hC (G := fun r x => (r - ext f x)^2 * ext f x) fun r => by
      have := hE.cont; fun_prop
  rw [e]
  have : ∑ i, ∫ x in c i.castSucc..c i.succ, (g i - ext f x)^2 * ext f x ≤
      ∑ i, F * ∫ x in c i.castSucc..c i.succ, (g i - ext f x)^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (hC.lt i).le
      (Continuous.intervalIntegrable (by have := hE.cont; fun_prop) _ _)
      ((hi _ _ _).const_mul F) fun x _ => ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hF x) (sq_nonneg _)
  refine this.trans ?_
  rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hL hF0

/-- **A step function with small loss, scored on an independent sample.** -/
theorem step_tail {f : ℝ → ℝ} (h : H1Density f) {F : ℝ} (hF : ∀ x, ext f x ≤ F) (hn : 0 < n) {w L t : ℝ}
    (hw : 0 < w) (hc : WideCuts w c) (hL : stepLoss f c g ≤ L)
    (hsmall : 2*√(2*L) + 6*F*√w ≤ 1) : (sampleLaw f n).real
      {Y | t ≤ n*w*|∑ i, g i * massErr f Y (c i.castSucc) (c i.succ) - center f Y|} ≤
      2*Real.exp (-(t/√w) + F*(n*w*L)) := by
  have hC := hc.cuts hw
  have hE := h.dens
  have := h.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hF0 : 0 ≤ F := (hE.nonneg 0).trans (hF 0)
  have hL0 : 0 ≤ L := (stepLoss_nonneg hC).trans hL
  have hs := Real.sqrt_pos.mpr hw
  have hss := Real.mul_self_sqrt hw.le
  have fsq : ∀ x, ext f x^2 ≤ F^2 := fun x => pow_le_pow_left₀ (hE.nonneg x) (hF x) 2
  have hi : ∀ r a b, IntervalIntegrable (fun x => (r - ext f x)^2) volume a b := fun r a b =>
    Continuous.intervalIntegrable (by have := hE.cont; fun_prop) _ _
  rw [← stepLoss_ext hC] at hL
  -- the heights
  have hg : ∀ i, |g i| ≤ √(2*L)/√w + 2*F := fun i => by
    have h1 : ∫ x in c i.castSucc..c i.succ, (g i - ext f x)^2 ≤ L :=
      (Finset.single_le_sum (f := fun i => ∫ x in c i.castSucc..c i.succ, (g i - ext f x)^2)
        (fun j _ => intervalIntegral.integral_nonneg_of_forall (hC.lt j).le fun _ => sq_nonneg _)
        (Finset.mem_univ i)).trans hL
    have h2 := intervalIntegral.integral_mono_on (hC.lt i).le (intervalIntegrable_const
      (c := g i^2/2 - F^2)) (hi (g i) (c i.castSucc) (c i.succ)) fun x _ => by
        nlinarith [fsq x, sq_nonneg (g i - 2*ext f x)]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have h3 : (g i)^2 ≤ 2*L/w + 2*F^2 := by
      by_contra hlt
      have h4 : L/w < g i^2/2 - F^2 := by
        have := not_le.mp hlt
        have e : 2*L/w = 2*(L/w) := by ring
        linarith
      have h5 : w*(g i^2/2 - F^2) ≤ (c i.succ - c i.castSucc)*(g i^2/2 - F^2) :=
        mul_le_mul_of_nonneg_right (hc.wide i) (le_trans (by positivity) h4.le)
      rw [div_lt_iff₀ hw] at h4
      linarith
    refine abs_le_of_sq_le_sq (h3.trans ?_) (by positivity)
    have e : (√(2*L)/√w)^2 = 2*L/w := by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hw.le]
    nlinarith [mul_nonneg (show 0 ≤ √(2*L)/√w by positivity) hF0]
  let H := fun x => stepFn c g x - ext f x
  have hHm : Measurable H := stepFn_meas.sub hE.cont.measurable
  have hHb : ∀ x, |H x| ≤ √(2*L)/√w + 3*F := fun x => by
    have h1 := stepFn_bound hC (by positivity) hg x
    have h2 : |ext f x| ≤ F := by rw [abs_of_nonneg (hE.nonneg x)]; exact hF x
    have := abs_sub (stepFn c g x) (ext f x)
    simp only [H]; linarith
  have hHv : ∫ x, H x^2 ∂densLaw f ≤ F*L := step_sq h hF hC hL
  have hsm : √w*(2*(√(2*L)/√w + 3*F)) ≤ 1 := by
    have e : √w*(2*(√(2*L)/√w + 3*F)) = 2*√(2*L) + 6*F*√w := by
      field_simp; ring
    rw [e]; exact hsmall
  have key : ∀ H : ℝ → ℝ, Measurable H → (∀ x, |H x| ≤ √(2*L)/√w + 3*F) →
      ∫ x, H x^2 ∂densLaw f ≤ F*L → (sampleLaw f n).real {Y | t/(n*w) ≤ (∑ i, H (Y i))/n -
        ∫ x, H x ∂densLaw f} ≤ Real.exp (-(t/√w) + F*(n*w*L)) := fun H hm hb hv => by
    refine (mean_tail (P := densLaw f) hm hb hv hn (t/(n*w)) hs.le hsm).trans_eq ?_
    congr 1
    have e1 : √w*(t/(n*w))*n = t/√w := by
      rw [eq_div_iff hs.ne']
      field_simp
      rw [Real.sq_sqrt hw.le]; ring
    rw [e1, Real.sq_sqrt hw.le]; ring
  have k1 := key H hHm hHb hHv
  have k2 := key (fun x => -H x) hHm.neg (fun x => by rw [abs_neg]; exact hHb x)
    (by simpa using hHv)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans ((add_le_add k1 k2).trans_eq
    (by ring)))
  intro Y hY
  rw [mem_ofPred_eq, massErr_step hC h hn] at hY
  have hY' : t/(n*w) ≤ |(∑ i, H (Y i))/n - ∫ x, H x ∂densLaw f| := by
    rw [div_le_iff₀ (by positivity)]; linarith
  rcases le_abs.mp hY' with h1 | h1
  · exact .inl h1
  · right
    simp only [mem_ofPred_eq, Finset.sum_neg_distrib, integral_neg]
    linarith [neg_div (n:ℝ) (∑ i, H (Y i))]

end OracleCount.CountCurve
