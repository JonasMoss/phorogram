module

public import LineThreshold.Clip

/-! # Lower bounds for the loss on a window

`window_transfer`: an event of probability close to one for samples from the density on [0,1] gives
one for samples on the line, on which every histogram has a partition of [0,1] with about the same
loss as the histogram has on the window. `window_lower`: no histogram has a smaller loss on the
window than the limit of the oracle risk, up to ε. `window_gap`: histograms with at most l n^{1/3}
bins stay above this by a fixed amount if p is not constant on the window. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineThreshold
open GeneralPilot AlmostSure Threshold LineRisk HalfRisk SharpRisk
variable {p φ : ℝ → ℝ} {D : Set ℝ} {u v o W l : ℝ} {n : ℕ} {B : Bins} {X Y : Fin n → ℝ}

/-- An event for the images holds for the samples, with the outer probability. -/
theorem outer_le {μ Q ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {Φ : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ} (hΦ : MeasurePreserving Φ (μ.prod Q) ν)
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) {P : (Fin n → ℝ) → Prop}
    (h : ∀ᵐ V ∂Q, ∀ X, Φ (X, V) ∈ E → P X) : μ {X | ¬ P X} ≤ ν Eᶜ := by
  rw [← hΦ.measure_preimage hE.compl.nullMeasurableSet,
    Measure.prod_apply_symm (hΦ.measurable hE.compl)]
  calc μ {X | ¬ P X} = ∫⁻ _, μ {X | ¬ P X} ∂Q := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono_ae (h.mono fun V hV => measure_mono fun X hX => by
      exact fun hXE => hX (hV X hXE))

theorem loss_integrable (h : SquareDensity p) (X : Fin n → ℝ) (B : Bins) :
    Integrable fun x => (histogram X B x - p x)^2 := by
  have h1 : MemLp (histogram X B) 2 volume := by
    unfold histogram
    refine memLp_finsetSum _ fun e _ => ?_
    have hm : MeasurableSet (Ico e.1 e.2) := measurableSet_Ico
    have hv : volume (Ico e.1 e.2) ≠ ⊤ := by simp
    exact memLp_indicator_const 2 hm.nullMeasurableSet (sampleHeight X e.1 e.2) (Or.inr hv)
  have h2 : MemLp p 2 volume := (memLp_two_iff_integrable_sq h.integrable.1).mpr h.sq
  exact (h1.sub h2).integrable_sq

/-! ### One sample -/

/-- The scaled bins and the scaled histogram on [0,1]. -/
theorem exists_scaled (hW : 0 < W) (hl : 0 ≤ l) (hB : LineFit X B)
    (hXY : ∀ a b, l ≤ a → b ≤ 1 → sampleMass Y a b = sampleMass X (o+W*a) (o+W*b)) :
    ∃ C, FreePartition C ∧ C.card ≤ 2*B.card+2 ∧ ∀ e ∈ C, ∃ h,
      (∀ x ∈ Ico e.1 e.2, W * histogram X B (o+W*x) = h) ∧
        (l < e.1 → e.2 < 1 → h = sampleHeight Y e.1 e.2) := by
  classical
  have hW0 := hW.ne'
  have hle (a b : ℝ) : (a-o)/W ≤ b ↔ a ≤ o+W*b := by
    rw [div_le_iff₀ hW]; constructor <;> intro h <;> linarith
  have hlt (a b : ℝ) : b < (a-o)/W ↔ o+W*b < a := by
    rw [lt_div_iff₀ hW]; constructor <;> intro h <;> linarith
  have heq (a b : ℝ) (h : (a-o)/W = b) : a = o+W*b := by rw [← h]; field_simp; ring
  obtain ⟨C, hC, hcard, h⟩ := exists_consec (B := B.image fun b => ((b.1-o)/W, (b.2-o)/W))
    (by
      intro e he
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
      exact div_lt_div_of_pos_right (by linarith [hB.proper b hb]) hW)
    (by
      intro e he d hd
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      rcases hB.sep b hb c hc with h | h | h
      · exact .inl (by rw [h])
      · exact .inr (.inl (div_le_div_of_nonneg_right (by linarith) hW.le))
      · exact .inr (.inr (div_le_div_of_nonneg_right (by linarith) hW.le)))
  have hc : (B.image fun b => ((b.1-o)/W, (b.2-o)/W)).card ≤ B.card := Finset.card_image_le
  refine ⟨C, hC, hcard.trans (by omega), fun e he => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hC.proper e he
  rcases h e he with ⟨b, hb, h1, h2, h3, h4⟩ | h1
  · obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hb
    simp only at h1 h2 h3 h4
    refine ⟨W * sampleHeight X b.1 b.2, fun x hx => ?_, fun h5 h6 => ?_⟩
    · rw [hB.histogram_eq hbB ⟨(hle _ _).mp (h1.trans hx.1), (hlt _ _).mp (hx.2.trans_le h2)⟩]
    · have h7 := h3 (by linarith)
      have h8 := h4 h6
      rw [← h7, ← h8, sampleHeight, sampleHeight, h7, h8, hXY _ _ h5.le h6.le, ← heq _ _ h7,
        ← heq _ _ h8]
      rw [show e.2-e.1 = (b.2-b.1)/W by rw [← h7, ← h8]; ring]
      field_simp
  · refine ⟨0, fun x hx => ?_, fun h5 h6 => ?_⟩
    · rw [histogram_eq_zero fun b hb hxb => ?_, mul_zero]
      exact disjoint_left.mp (h1 _ (Finset.mem_image_of_mem _ hb)) hx
        ⟨(hle _ _).mpr hxb.1, (hlt _ _).mpr hxb.2⟩
    · rw [sampleHeight, hXY _ _ h5.le h6.le, sampleMass_card, Finset.card_eq_zero.mpr]
      · simp
      refine Finset.filter_eq_empty_iff.mpr fun i _ hi => ?_
      obtain ⟨b, hb, hib⟩ := hB.covers i
      have h7 := disjoint_left.mp (h1 _ (Finset.mem_image_of_mem _ hb))
      refine @h7 ((X i-o)/W) ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · rw [le_div_iff₀ hW]; linarith [hi.1]
      · rw [div_lt_iff₀ hW]; linarith [hi.2]
      · exact div_le_div_of_nonneg_right (by linarith [hib.1]) hW.le
      · exact div_lt_div_of_pos_right (by linarith [hib.2]) hW

/-! ### From [0,1] to the window -/

/-- **Transfer.** Here φ is the density of the window. -/
theorem window_transfer (h : Setting D p) (hu : 0 < p u) (huv : u < v) :
    ∃ (φ : ℝ → ℝ) (W : ℝ), H1Density φ ∧ 0 < W ∧
      (∫ y in (0:ℝ)..1, (φ y * |deriv φ y|)^(2/3:ℝ) = W * ∫ x in u..v, rate p x) ∧
      ((∃ x ∈ Icc u v, p x ≠ p u) → ∃ y ∈ Icc (0:ℝ) 1, φ y ≠ 1) ∧
      ∀ (Good : ∀ n : ℕ, (Fin n → ℝ) → Prop) (ε : ℝ), 0 < ε → Sure φ Good →
        Likely (tailLaw p) fun n X => ∃ Y, Good n Y ∧ ∀ B, LineFit X B →
          ∃ P, FreePartition P ∧ P.card ≤ 2*B.card+4 ∧ n * histLoss φ Y P ≤
            W * (n * ∫ x in u..v, (histogram X B x - p x)^2) + ε * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨φ, o, W, l, hφ, hext, hW, hl0, hl1, h1, h2, hflat, hwin, hag, hrate⟩ :=
    h.exists_unit hu huv
  have hD := hφ.dens
  rw [hext] at hD
  set γ := (Ioc (0:ℝ) 1).indicator (deriv φ)
  refine ⟨φ, W, hφ, hW, hrate, fun ⟨x, hx, hne⟩ => ?_, fun Good ε hε hGood => ?_⟩
  · by_contra! hall
    have h3 (x : ℝ) (hx : x ∈ Icc u v) : W * p x = 1 := by
      have h4 : (x-o)/W ∈ Icc l 1 := by
        constructor
        · rw [le_div_iff₀ hW]; linarith [hx.1]
        · rw [div_le_iff₀ hW]; linarith [hx.2]
      have h5 := hwin _ h4
      rw [hall _ ⟨hl0.trans h4.1, h4.2⟩, mul_div_cancel₀ _ hW.ne', add_sub_cancel] at h5
      exact h5.symm
    exact hne (mul_left_cancel₀ hW.ne' ((h3 x hx).trans (h3 u ⟨le_rfl, huv.le⟩).symm))
  -- the errors
  have hprim : Continuous fun t => ∫ x in (0:ℝ)..t, γ x ^ 2 :=
    intervalIntegral.continuous_primitive hD.sq 0
  have hsub (a b : ℝ) : ∫ x in a..b, γ x ^ 2 =
      (∫ x in (0:ℝ)..b, γ x ^ 2) - ∫ x in (0:ℝ)..a, γ x ^ 2 :=
    (intervalIntegral.integral_interval_sub_left (hD.sq 0 b) (hD.sq 0 a)).symm
  have hv0 : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) := pow_tendsto_zero (by norm_num)
  have e1 : Tendsto (fun n : ℕ => 4*(n:ℝ)^(1/75-1/3:ℝ) +
      4*((∫ x in l..l+2*(n:ℝ)^(-(1/3):ℝ), γ x ^ 2) + ∫ x in 1-2*(n:ℝ)^(-(1/3):ℝ)..1, γ x ^ 2))
      atTop (𝓝 0) := by
    have t1 := (hprim.tendsto (l+2*0)).comp ((hv0.const_mul 2).const_add l)
    have t2 := (hprim.tendsto (1-2*0)).comp ((hv0.const_mul 2).const_sub 1)
    have t3 := ((pow_tendsto_zero (show (1/75-1/3:ℝ) < 0 by norm_num)).const_mul 4).add
      (((t1.sub_const (∫ x in (0:ℝ)..l, γ x ^ 2)).add
        (t2.const_sub (∫ x in (0:ℝ)..1, γ x ^ 2))).const_mul 4)
    refine (t3.congr fun n => ?_).trans (le_of_eq ?_)
    · rw [hsub l, hsub (1-2*(n:ℝ)^(-(1/3):ℝ)) 1]; rfl
    · simp
  have := h.density.prob
  have := hφ.prob
  obtain ⟨C, hC⟩ := hGood.and (reg_sample hφ)
  have hbound : Tendsto (fun n : ℕ => ENNReal.ofReal (C/(n:ℝ)^2)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hC, e1.eventually_le_const hε, eventually_gt_atTop 0,
    hv0.eventually_le_const (show 0 < (1-l)/5 by linarith)] with n ⟨E, hE, hEp, hEY⟩ he hn hvl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : IsProbabilityMeasure (sampleLaw n (tailLaw p)) := by unfold sampleLaw; infer_instance
  obtain ⟨Q, _, Φ, hΦ, hc⟩ := exists_move hW hag n
  refine (outer_le hΦ hE (hc.mono fun V hV X hX => ?_)).trans
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ((measureReal_nonneg).trans hEp) |>.mpr
      hEp)
  obtain ⟨hgood, hreg⟩ := hEY _ hX
  refine ⟨Φ (X, V), hgood, fun B hB => ?_⟩
  obtain ⟨C, hC, hcard, hG⟩ := exists_scaled hW hl0 hB (hV X)
  have hint := loss_integrable h.density X B
  have hloss : ∫ y in l..1, (W * histogram X B (o+W*y) - φ y)^2 =
      W * ∫ x in u..v, (histogram X B x - p x)^2 := by
    have h3 := copy_integral o (W := W) (fun x => (histogram X B x - p x)^2) l 1
    rw [h1, h2] at h3
    rw [← h3, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hl1.le] at hy
    simp only [hwin y hy]; ring
  have hi : IntervalIntegrable (fun y => (W * histogram X B (o+W*y) - φ y)^2) volume l 1 := by
    refine (((copy_integrable o hW hint).const_mul (W^2)).intervalIntegrable
      (a := l) (b := 1)).congr fun y hy => ?_
    rw [uIoc_of_le hl1.le] at hy
    simp only [hwin y ⟨hy.1.le, hy.2⟩]; ring
  obtain ⟨P, hP, hPc, hPl⟩ := exists_part hD hn (Real.rpow_pos_of_pos hn' _)
    (Real.rpow_nonneg hn'.le _) hreg hC hl0 (by linarith) hflat hG hi
  refine ⟨P, hP, hPc.trans (by omega), hPl.trans ?_⟩
  rw [hloss, mul_sq_third hn]
  have h4 := mul_le_mul_of_nonneg_right he (show 0 ≤ (n:ℝ)^(1/3:ℝ) by positivity)
  have h5 : (n:ℝ)^(1/75-1/3:ℝ) * (n:ℝ)^(1/3:ℝ) = (n:ℝ)^(1/75:ℝ) := by
    rw [← Real.rpow_add hn']; norm_num
  rw [← h5]
  linarith

/-- The least loss on [0,1] is not below its limit. -/
theorem oracle_lower (hφ : H1Density φ) {ε : ℝ} (hε : 0 < ε) : Sure φ fun n Y =>
    (sharpC * (∫ x in (0:ℝ)..1, (φ x * |deriv φ x|)^(2/3:ℝ)) - ε) * (n:ℝ)^(1/3:ℝ) ≤
      n * oracleLoss φ Y := by
  set L := sharpC * ∫ x in (0:ℝ)..1, (φ x * |deriv φ x|)^(2/3:ℝ)
  obtain ⟨c, hc⟩ := oracle_near hφ
  refine (hc (ε/4) (by positivity)).mono ?_
  filter_upwards [mean_near hφ hc (ε := ε/4) (by positivity), eventually_gt_atTop 0,
    (oracle_tendsto hφ).eventually_const_le (show L-ε/4 < L by linarith)] with n h1 hn h2 X h3
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (n:ℝ)^(1/3:ℝ))
  have h5 : (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) = n := by
    rw [← Real.rpow_add hn']; norm_num
  rw [mul_right_comm, h5] at h4
  linarith [(abs_le.mp h1).2, (abs_le.mp h3).1]

/-- **No histogram is better on a window.** -/
theorem window_lower (h : Setting D p) (hu : 0 < p u) (huv : u < v) {ε : ℝ} (hε : 0 < ε) :
    Likely (tailLaw p) fun n X => ∀ B, LineFit X B →
      (sharpC * (∫ x in u..v, rate p x) - ε) * (n:ℝ)^(1/3:ℝ) ≤
        n * ∫ x in u..v, (histogram X B x - p x)^2 := by
  obtain ⟨φ, W, hφ, hW, hr, -, ht⟩ := window_transfer h hu huv
  have hε' : 0 < W*(ε/2) := by positivity
  refine (ht _ _ hε' (oracle_lower hφ hε')).mono (Eventually.of_forall fun n X hX B hB => ?_)
  obtain ⟨Y, h1, h2⟩ := hX
  obtain ⟨P, hP, -, h3⟩ := h2 B hB
  have h4 := mul_le_mul_of_nonneg_left (oracleLoss_le φ Y hP) n.cast_nonneg (α := ℝ)
  rw [hr] at h1
  refine le_of_mul_le_mul_left ?_ hW
  linarith

/-- **Few bins are worse on a window** where the density is not constant. -/
theorem window_gap (h : Setting D p) (hu : 0 < p u) (huv : u < v) (hne : ∃ x ∈ Icc u v, p x ≠ p u)
    (l : ℝ) : ∃ e : ℝ, 0 < e ∧ Likely (tailLaw p) fun n X => ∀ B, LineFit X B →
      (B.card:ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
      (sharpC * (∫ x in u..v, rate p x) + e) * (n:ℝ)^(1/3:ℝ) ≤
        n * ∫ x in u..v, (histogram X B x - p x)^2 := by
  obtain ⟨φ, W, hφ, hW, hr, hne', ht⟩ := window_transfer h hu huv
  obtain ⟨e, he, hfew⟩ := few_bins_sure hφ (hne' hne) (2*l+4)
  have he' : 0 < e/4 := by positivity
  refine ⟨e/W/2, by positivity, (ht _ _ he' ((oracle_lower hφ he').and hfew)).mono ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn X ⟨Y, ⟨h1, h1'⟩, h2⟩ B hB hcard
  obtain ⟨P, hP, hPc, h3⟩ := h2 B hB
  have hn1 : 1 ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have h4 := h1' P hP (by
    have : (P.card:ℝ) ≤ 2*B.card+4 := by exact_mod_cast hPc
    linarith)
  rw [hr] at h1
  refine le_of_mul_le_mul_left ?_ hW
  have h5 : W * ((sharpC * (∫ x in u..v, rate p x) + e/W/2) * (n:ℝ)^(1/3:ℝ)) =
      (sharpC * (W * ∫ x in u..v, rate p x) + e/2) * (n:ℝ)^(1/3:ℝ) := by field_simp
  rw [h5]
  linarith

end OracleCount.LineThreshold
