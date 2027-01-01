module

public import StringLine.TailLimit

/-! # Reflection of the line

The reflected sample -X has density f(-x). A string for X on [l,u] becomes one for -X on [-u,-l], with
the same slope and histogram up to the finitely many knots (`Kind.flip`). So `tail_mean` also holds
for a left tail (`tail_left`). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts

variable {n m : ℕ} {f : ℝ → ℝ} {ε l u x : ℝ} {X : Fin n → ℝ} {k : Bool} {L U S s H T : ℝ → ℝ}
  {t w : ℕ → ℝ}

/-! ### Strings -/

/-- The step function with the value c i on the bin i. -/
def stepsOf (m : ℕ) (t c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, (Ico (t i) (t (i+1))).indicator (fun _ => c i) x

theorem stepsOf_eq (ht : Monotone t) (c : ℕ → ℝ) {i : ℕ} (hi : i < m) (hx : x ∈ Ico (t i) (t (i+1))) :
    stepsOf m t c x = c i := by
  rw [stepsOf, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi), indicator_of_mem hx]
  intro j _ hj
  refine indicator_of_notMem (fun h => ?_) _
  rcases lt_or_gt_of_ne hj with h1 | h1
  · exact (h.2.trans_le ((ht (show j+1 ≤ i by omega)).trans hx.1)).false
  · exact (hx.2.trans_le ((ht (show i+1 ≤ j by omega)).trans h.1)).false

theorem stepsOf_out (ht : Monotone t) (h0 : t 0 = l) (h1 : t m = u) (c : ℕ → ℝ) (hx : x ∉ Ico l u) :
    stepsOf m t c x = 0 := by
  refine Finset.sum_eq_zero fun i hi => indicator_of_notMem (fun h => hx ?_) _
  have hi := Finset.mem_range.mp hi
  exact ⟨(h0 ▸ ht (Nat.zero_le i)).trans h.1, h.2.trans_le (h1 ▸ ht (show i+1 ≤ m by omega))⟩

theorem excess_flip {i : ℕ} (hi : i < m) : excess ε m (fun i => -t (m-i)) (fun i => w (m-1-i)) i =
    excess ε m t w (m-1-i) := by
  have e1 : topR (fun i => w (m-1-i)) m i = topL w (m-1-i) := by
    unfold topR topL
    by_cases h : i+1 = m
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · beta_reduce
      rw [ite_eq_right h, ite_eq_right (show ¬(m-1-i = 0) by omega), show m-1-(i+1) = m-1-i-1 by omega]
  have e2 : topL (fun i => w (m-1-i)) i = topR w m (m-1-i) := by
    unfold topR topL
    by_cases h : i = 0
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · beta_reduce
      rw [ite_eq_right h, ite_eq_right (show ¬(m-1-i+1 = m) by omega),
        show m-1-(i-1) = m-1-i+1 by omega]
  unfold excess
  beta_reduce
  rw [e1, e2, show m-1-i+1 = m-i by omega, show m-(i+1) = m-1-i by omega]
  ring

/-- The reflected string. -/
theorem Drawn.flip (hD : Drawn L U ε l u s H S m t w) : ∃ s' H',
    Drawn (fun x => 1 - U (-x)) (fun x => 1 - L (-x)) ε (-u) (-l) s' H' (fun x => 1 - S (-x)) m
      (fun i => -t (m-i)) (fun i => w (m-1-i)) ∧
    ∀ᵐ x, s' x = s (-x) ∧ H' x = H (-x) := by
  have hF := hD.taut.flip 1
  set t' : ℕ → ℝ := fun i => -t (m-i) with ht'
  set w' : ℕ → ℝ := fun i => w (m-1-i) with hw'
  have hDr : Drawn (fun x => 1 - U (-x)) (fun x => 1 - L (-x)) ε (-u) (-l) (stepsOf m t' w')
      (stepsOf m t' fun i => w' i + excess ε m t' w' i) (fun x => 1 - S (-x)) m t' w' :=
    ⟨hF, by simp [hD.right], by simp [hD.left], fun i hi x hx => stepsOf_eq hF.mono _ hi hx,
      fun i hi x hx => stepsOf_eq hF.mono _ hi hx, fun x hx => stepsOf_out hF.mono hF.zero hF.one _ hx,
      fun x hx => stepsOf_out hF.mono hF.zero hF.one _ hx⟩
  refine ⟨_, _, hDr, ?_⟩
  have h0 : ∀ᵐ x : ℝ, ∀ i : ℕ, x ≠ t' i := ae_all_iff.mpr fun i => by simp [ae_iff, measure_singleton]
  filter_upwards [h0] with x hx
  by_cases hxI : x ∈ Ico (-u) (-l)
  · obtain ⟨i, hi, h1⟩ := hDr.bin hxI
    have h2 : -x ∈ Ico (t (m-1-i)) (t (m-1-i+1)) := by
      have g1 := h1.1.lt_of_ne (hx i).symm
      have g2 := h1.2
      simp only [ht'] at g1 g2
      rw [show m-1-i+1 = m-i by omega]
      rw [show m-(i+1) = m-1-i by omega] at g2
      constructor <;> linarith
    rw [hDr.slope i hi x h1, hDr.hist i hi x h1, hD.slope _ (by omega) _ h2,
      hD.hist _ (by omega) _ h2, excess_flip hi]
    exact ⟨rfl, rfl⟩
  · have h1 : -x ∉ Ico l u := fun h => by
      have g1 := hx 0
      have g2 := hx m
      rw [hF.zero] at g1; rw [hF.one] at g2
      exact hxI ⟨by linarith [h.2], lt_of_le_of_ne (by linarith [h.1]) g2⟩
    rw [hDr.slope_out x hxI, hDr.hist_out x hxI, hD.slope_out _ h1, hD.hist_out _ h1]
    exact ⟨rfl, rfl⟩

theorem cdf_flip (hn : 0 < n) (X : Fin n → ℝ) : upCdf (-X) = (fun x => 1 - loCdf X (-x)) ∧
    loCdf (-X) = fun x => 1 - upCdf X (-x) := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · funext x
    rw [eq_sub_iff_add_eq, upCdf, loCdf, ← add_div, ← Finset.sum_add_distrib, div_eq_one_iff_eq hn0]
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) fun i _ => ?_]
    · simp
    · rw [Pi.neg_apply]
      split_ifs <;> first | (exfalso; linarith) | norm_num
  · funext x
    rw [eq_sub_iff_add_eq, upCdf, loCdf, ← add_div, ← Finset.sum_add_distrib, div_eq_one_iff_eq hn0]
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) fun i _ => ?_]
    · simp
    · rw [Pi.neg_apply]
      split_ifs <;> first | (exfalso; linarith) | norm_num

theorem Kind.flip (hn : 0 < n) (h : Kind X ε k l u T) :
    ∃ T', Kind (-X) ε k (-u) (-l) T' ∧ ∀ᵐ x, T' x = T (-x) := by
  obtain ⟨s, H, S, m, t, w, hD, rfl⟩ := h
  obtain ⟨s', H', hD', h1⟩ := hD.flip
  obtain ⟨e1, e2⟩ := cdf_flip hn X
  rw [← e1, ← e2] at hD'
  refine ⟨cond k H' s', ⟨s', H', _, m, _, _, hD', rfl⟩, h1.mono fun x hx => ?_⟩
  cases k
  · exact hx.1
  · exact hx.2

theorem Within.flip (h : Within X l u) : Within (-X) (-u) (-l) := fun i =>
  ⟨neg_le_neg (h i).2, neg_le_neg (h i).1⟩

/-! ### The density and the law -/

/-- The reflected density. -/
def refl (f : ℝ → ℝ) (x : ℝ) : ℝ := f (-x)

theorem refl_refl (f : ℝ → ℝ) : refl (refl f) = f := by funext x; simp [refl]

theorem refl_deriv (f : ℝ → ℝ) (x : ℝ) : deriv (refl f) x = -deriv f (-x) := deriv_comp_neg f x

theorem refl_h1 (hf : LineH1 f) : LineH1 (refl f) := by
  refine ⟨⟨fun x => hf.density.nonneg _, hf.density.integrable.comp_neg,
    (integral_neg_eq_self f volume).trans hf.density.total, hf.density.sq.comp_neg⟩, fun a b => ?_, ?_⟩
  · have hg : IntervalIntegrable (fun x => -deriv f (-x)) volume a b := by
      have := (IntervalIntegrable.iff_comp_neg).mp (LineRisk.lineH1_int hf (-a) (-b))
      simp only [neg_neg] at this
      exact this.neg
    have h1 : AbsolutelyContinuousOnInterval (fun x => f (-a) + ∫ t in a..x, -deriv f (-t)) a b :=
      ((LipschitzWith.const (f (-a))).lipschitzOnWith (s := uIcc a b)
        |>.absolutelyContinuousOnInterval).add
        (hg.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc)
    refine h1.congr fun x _ => ?_
    beta_reduce
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (fun t => deriv f t),
      ← LineRisk.lineH1_ftc hf]
    simp [refl]
  · simp only [refl_deriv, neg_sq]
    exact hf.deriv_sq.comp_neg

theorem refl_cdf (hf : SquareDensity f) (x : ℝ) : lineCDF (refl f) x = 1 - lineCDF f (-x) := by
  have h1 : lineCDF (refl f) x = ∫ t in Ioi (-x), f t := integral_comp_neg_Iic x f
  rw [h1, lineCDF, ← hf.total, ← integral_add_compl measurableSet_Iic hf.integrable, compl_Iic]; ring

theorem refl_law (f : ℝ → ℝ) : tailLaw (refl f) = (tailLaw f).map (MeasurableEquiv.neg ℝ) := by
  ext A hA
  rw [MeasurableEquiv.map_apply, tailLaw, tailLaw, withDensity_apply _ hA]
  change _ = (volume.withDensity fun x => ENNReal.ofReal (f x)) (Neg.neg ⁻¹' A)
  rw [withDensity_apply _ (measurable_neg hA), ← lintegral_indicator hA,
    ← lintegral_indicator (measurable_neg hA),
    ← lintegral_neg_eq_self (fun x => (Neg.neg ⁻¹' A).indicator (fun x => ENNReal.ofReal (f x)) x)]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ A
  · rw [indicator_of_mem h, indicator_of_mem (by simpa using h)]; rfl
  · rw [indicator_of_notMem h, indicator_of_notMem (by simpa using h)]

theorem refl_sample (hf : SquareDensity f) (n : ℕ) :
    lineSample (refl f) n = (lineSample f n).map (MeasurableEquiv.neg (Fin n → ℝ)) := by
  have := hf.prob
  have h1 := Measure.pi_map_pi (μ := fun _ : Fin n => tailLaw f) (f := fun _ => MeasurableEquiv.neg ℝ)
    (fun _ => (MeasurableEquiv.neg ℝ).measurable.aemeasurable)
  rw [lineSample, lineSample, OracleCount.sampleLaw, refl_law, ← h1]
  rfl

/-! ### The left tail -/

/-- The reflected estimates. -/
theorem exists_refl {ε : ℕ → ℝ} (hf : SquareDensity f) {T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}
    (hT : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n, ∃ l u, Within X l u ∧ Kind X (ε n) k l u (T n X)) :
    ∃ T' : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ, (∀ᶠ n in atTop, ∀ᵐ Y ∂lineSample (refl f) n,
      ∃ l u, Within Y l u ∧ Kind Y (ε n) k l u (T' n Y)) ∧
      ∀ᶠ n in atTop, ∀ b, ∫⁻ Y, lineErr (refl f) (T' n Y) (Ici b) ∂lineSample (refl f) n =
        ∫⁻ X, lineErr f (T n X) (Iic (-b)) ∂lineSample f n := by
  classical
  let P (n : ℕ) (Y : Fin n → ℝ) (T' : ℝ → ℝ) : Prop :=
    (∃ l u, Within Y l u ∧ Kind Y (ε n) k l u T') ∧ ∀ᵐ x, T' x = T n (-Y) (-x)
  have h0 (n : ℕ) (Y : Fin n → ℝ) : ∃ T', (∃ T', P n Y T') → P n Y T' := by
    by_cases h : ∃ T', P n Y T'
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h1 => (h h1).elim⟩
  choose T' hT' using h0
  have key : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n, P n (-X) (T' n (-X)) := by
    filter_upwards [hT, eventually_gt_atTop 0] with n h hn
    filter_upwards [h] with X ⟨l, u, h1, h2⟩
    obtain ⟨T₁, h3, h4⟩ := h2.flip hn
    exact hT' n (-X) ⟨T₁, ⟨-u, -l, h1.flip, h3⟩, by rw [neg_neg]; exact h4⟩
  refine ⟨T', key.mono fun n h => ?_, key.mono fun n h b => ?_⟩
  · rw [refl_sample hf, (MeasurableEquiv.neg (Fin n → ℝ)).measurableEmbedding.ae_map_iff]
    exact h.mono fun X h1 => h1.1
  · rw [refl_sample hf, lintegral_map_equiv]
    refine lintegral_congr_ae (h.mono fun X h1 => ?_)
    have h2 := h1.2
    rw [neg_neg] at h2
    change lineErr (refl f) (T' n (-X)) (Ici b) = _
    unfold lineErr
    beta_reduce
    rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Iic,
      ← lintegral_neg_eq_self]
    refine lintegral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h2]
      with x hx
    rw [neg_neg] at hx
    by_cases hb : x ∈ Iic (-b)
    · rw [indicator_of_mem hb, indicator_of_mem (show -x ∈ Ici b from le_neg_of_le_neg hb), hx, refl, neg_neg]
    · rw [indicator_of_notMem hb, indicator_of_notMem fun h3 => hb (le_neg_of_le_neg (show b ≤ -x from h3))]

end OracleCount.StringLine
