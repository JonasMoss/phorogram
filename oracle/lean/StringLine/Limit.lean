module

public import StringLine.Pieces

/-! # The limit of the risk on the line

`line_limit`: for a density in H¹(ℝ) with finitely many monotone pieces, n^{2/3} E ∫ (T-f)² tends to
G ∫ (f|f'|)^{2/3}, for the slope and the histogram T of the string. The compact part gives the limit,
and the two tails are small. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts

variable {f : ℝ → ℝ} {ε : ℕ → ℝ} {k : Bool} {T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}

/-- The integrand of the limit. -/
def rough (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x * |deriv f x|)^(2/3:ℝ)

theorem rough_nonneg (hf : SquareDensity f) (x : ℝ) : 0 ≤ rough f x :=
  Real.rpow_nonneg (mul_nonneg (hf.nonneg x) (abs_nonneg _)) _

theorem rough_le (hf : SquareDensity f) (x : ℝ) : rough f x ≤ f x + deriv f x^2 := by
  have := LineRisk.rpow_young (hf.nonneg x) (abs_nonneg (deriv f x))
  rwa [sq_abs] at this

theorem rough_int (hf : LineH1 f) : Integrable (rough f) := by
  have hm : Measurable (rough f) := ((LineRisk.lineH1_cont hf).measurable.mul
    (continuous_abs.measurable.comp (measurable_deriv f))).pow_const _
  refine (hf.density.integrable.add hf.deriv_sq).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (rough_nonneg hf.density x)]
  exact rough_le hf.density x

/-- The part of the limit outside a compact interval. -/
theorem rough_out (hf : LineH1 f) {κ e g : ℝ} (heg : e ≤ g) (h1 : 1 - lineCDF f g ≤ κ)
    (h2 : ∫ x in Ioi g, deriv f x ^ 2 ≤ κ) (h3 : lineCDF f e ≤ κ) (h4 : ∫ x in Iic e, deriv f x ^ 2 ≤ κ) :
    ∫ x, rough f x ≤ (∫ x in Icc e g, rough f x) + 4*κ := by
  have hd := hf.density
  have hr := rough_int hf
  have hs : Integrable fun x => f x + deriv f x^2 := hd.integrable.add hf.deriv_sq
  have hle := rough_le hd
  have e1 : ∫ x, rough f x = (∫ x in Iic e, rough f x) + ((∫ x in Ioc e g, rough f x) +
      ∫ x in Ioi g, rough f x) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hr.integrableOn hr.integrableOn,
      Ioc_union_Ioi_eq_Ioi heg, ← compl_Iic, integral_add_compl measurableSet_Iic hr]
  have g1 : ∫ x in Iic e, rough f x ≤ 2*κ := by
    refine (integral_mono hr.integrableOn hs.integrableOn hle).trans ?_
    rw [integral_add hd.integrable.integrableOn hf.deriv_sq.integrableOn]
    have : ∫ x in Iic e, f x = lineCDF f e := rfl
    linarith
  have g2 : ∫ x in Ioi g, rough f x ≤ 2*κ := by
    refine (integral_mono hr.integrableOn hs.integrableOn hle).trans ?_
    rw [integral_add hd.integrable.integrableOn hf.deriv_sq.integrableOn]
    have : ∫ x in Ioi g, f x = 1 - lineCDF f g := by
      rw [lineCDF, ← hd.total, ← integral_add_compl measurableSet_Iic hd.integrable, compl_Iic]; ring
    linarith
  rw [e1, integral_Icc_eq_integral_Ioc]; linarith

theorem refl_energy (f : ℝ → ℝ) (b : ℝ) :
    ∫ x in Ioi b, deriv (refl f) x ^ 2 = ∫ x in Iic (-b), deriv f x ^ 2 := by
  simp only [refl_deriv, neg_sq]
  exact integral_comp_neg_Ioi b fun x => deriv f x ^ 2

theorem lineErr_measurable (hf : Measurable f) {n : ℕ} {T : (Fin n → ℝ) → ℝ → ℝ}
    (hT : Measurable fun p : (Fin n → ℝ) × ℝ => T p.1 p.2) (K : Set ℝ) :
    Measurable fun X => lineErr f (T X) K := by
  exact Measurable.lintegral_prod_right' (f := fun p : (Fin n → ℝ) × ℝ =>
    ENNReal.ofReal ((T p.1 p.2 - f p.2)^2)) (by fun_prop)

/-- **The bounds for a choice of the ends.** -/
theorem line_bounds (hf : LineH1 f) (hp : Pieces f) (hε : Radius ε) (hT : ∀ᶠ n in atTop,
      Measurable (fun p : (Fin n → ℝ) × ℝ => T n p.1 p.2) ∧
      ∀ᵐ X ∂lineSample f n, ∃ l u, Within X l u ∧ Kind X (ε n) k l u (T n X)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 → ∀ᶠ n in atTop,
      scale n * ∫⁻ X, lineErr f (T n X) univ ∂lineSample f n ≤
        ENNReal.ofReal (tautG * ∫ x, rough f x) + ENNReal.ofReal (C*ν) ∧
      ENNReal.ofReal (tautG * ∫ x, rough f x) ≤
        scale n * ∫⁻ X, lineErr f (T n X) univ ∂lineSample f n + ENNReal.ofReal (C*ν) := by
  have hd := hf.density
  have hc := LineRisk.lineH1_cont hf
  obtain ⟨B, hB, hfB⟩ := lineH1_bdd hf
  obtain ⟨M, hM, hmean⟩ := tail_mean hε.rates hB
  have hG := tautG_pos
  have hK := hT.mono fun n h => h.2
  obtain ⟨T', hT', hTe⟩ := exists_refl hd hK
  refine ⟨2*M + 1 + 4*tautG, by positivity, fun ν hν hν1 => ?_⟩
  obtain ⟨c, b, r₃, g₁, r₄, g₂, q, θ₁, hR⟩ := right_end hd (fun c _ => hf.right c) hp hν
  obtain ⟨c', b', s₃, k₁, s₄, k₂, q', θ₂, hL⟩ := right_end (refl_h1 hf).density (fun c _ => (refl_h1 hf).right c) hp.refl hν
  replace hR := hR.anti (lt_min hR.small hL.small) (min_le_left _ _)
  replace hL := hL.anti hR.small (min_le_right _ _)
  set θ := min θ₁ θ₂
  have hν3 : ν^3 ≤ 1/8 := by
    calc ν^3 ≤ (1/2)^3 := by gcongr
      _ = _ := by norm_num
  have mR := hR.mass
  have mL := hL.mass
  have hm := lineCDF_mono hd
  have hbb : -b' ≤ b := by
    by_contra! h1
    rw [refl_cdf hd] at mL
    have g1 := hm h1.le
    have g2 := hm (show -b' ≤ -c' by linarith [hL.lt])
    have g3 := hm hR.lt.le
    linarith
  have o1 := hR.a3.1.trans hR.a3.2.1
  have o2 := hR.a4.1.trans hR.a4.2.1
  have o3 := hL.a3.1.trans hL.a3.2.1
  have o4 := hL.a4.1.trans hL.a4.2.1
  have hcore : Core f (deriv f) (-q') q :=
    ⟨hd, by linarith [hR.room, hL.room], hL.top, hR.top, LineRisk.lineH1_int hf _ _,
      LineRisk.lineH1_sq hf _ _, fun x _ => by linarith [LineRisk.lineH1_ftc hf (-q') x]⟩
  have hframe : Frame (lineCDF f) (-q') q θ (-b') b (-k₂) (-s₄) (-k₁) (-s₃) r₃ g₁ r₄ g₂ :=
    ⟨hR.small, by linarith [hL.room], hR.room, hbb, hL.a4.refl hd, hL.a3.refl hd, hR.a3, hR.a4,
      by have := hL.high; rw [refl_cdf hd] at this; linarith, hR.high⟩
  -- the compact part
  have L1 := inner_limit hcore hB hfB (unit_pieces hcore hp) hframe hε hK
  have L1' := (ENNReal.tendsto_nhds ENNReal.ofReal_ne_top).mp L1 (ENNReal.ofReal ν) (ENNReal.ofReal_pos.mpr hν)
  -- the tails
  have L2 := hmean f c ν b hR.tail hfB hν (by linarith) hR.pos (by linarith) mR hR.lt k T hK
  have L3 := hmean (refl f) c' ν b' hL.tail (fun x => hfB _) hν (by linarith) hL.pos (by linarith) mL
    hL.lt k T' hT'
  -- the limit over the compact part
  have hrK : ∫ x in Icc (-b') b, rough f x ≤ ∫ x, rough f x :=
    setIntegral_le_integral (rough_int hf) (ae_of_all _ fun x => rough_nonneg hd x)
  have hrK' := rough_out hf hbb (κ := ν^3) (by linarith [hm hR.lt.le])
    ((setIntegral_mono_set hf.deriv_sq.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun x (hx : x ∈ Ioi b) => (hR.lt.trans hx : x ∈ Ioi c))).trans hR.tail.energy)
    (by rw [refl_cdf hd] at mL; linarith [hm (show -b' ≤ -c' by linarith [hL.lt])])
    (by
      rw [← refl_energy]
      exact (setIntegral_mono_set (refl_h1 hf).deriv_sq.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
        (ae_of_all _ fun x (hx : x ∈ Ioi b') => (hL.lt.trans hx : x ∈ Ioi c'))).trans hL.tail.energy)
  have hr0 : 0 ≤ ∫ x in Icc (-b') b, rough f x :=
    integral_nonneg fun x => rough_nonneg hd x
  filter_upwards [L1', L2, L3, hTe, hT] with n a1 a2 a3 a4 a5
  rw [a4 b'] at a3
  have e1 : ENNReal.ofReal ((2*M+1+4*tautG)*ν) = ENNReal.ofReal (M*ν) + ENNReal.ofReal (M*ν) +
      ENNReal.ofReal ν + ENNReal.ofReal (4*tautG*ν) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  constructor
  · have hms (K : Set ℝ) := lineErr_measurable hc.measurable a5.1 K
    have h1 : ∫⁻ X, lineErr f (T n X) univ ∂lineSample f n ≤ ∫⁻ X, lineErr f (T n X) (Icc (-b') b)
        ∂lineSample f n + ∫⁻ X, lineErr f (T n X) (Ici b) ∂lineSample f n +
        ∫⁻ X, lineErr f (T n X) (Iic (-b')) ∂lineSample f n := by
      rw [← lintegral_add_left (hms _), ← lintegral_add_right _ (hms _)]
      refine lintegral_mono fun X => ?_
      refine le_trans (lintegral_mono_set (t := (Icc (-b') b ∪ Ici b) ∪ Iic (-b')) fun x _ => ?_)
        ((lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl))
      rcases le_total x (-b') with h | h
      · exact .inr h
      rcases le_total x b with h' | h'
      · exact .inl (.inl ⟨h, h'⟩)
      · exact .inl (.inr h')
    calc _ ≤ scale n * ∫⁻ X, lineErr f (T n X) (Icc (-b') b) ∂lineSample f n +
          scale n * ∫⁻ X, lineErr f (T n X) (Ici b) ∂lineSample f n +
          scale n * ∫⁻ X, lineErr f (T n X) (Iic (-b')) ∂lineSample f n := by
          rw [← mul_add, ← mul_add]; exact mul_le_mul_right h1 _
      _ ≤ (ENNReal.ofReal (tautG * ∫ x, rough f x) + ENNReal.ofReal ν) + ENNReal.ofReal (M*ν) +
          ENNReal.ofReal (M*ν) := by
          refine add_le_add (add_le_add (a1.2.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl)) a2) a3
          exact mul_le_mul_of_nonneg_left hrK hG.le
      _ ≤ (ENNReal.ofReal (tautG * ∫ x, rough f x) + ENNReal.ofReal ν) + ENNReal.ofReal (M*ν) +
          ENNReal.ofReal (M*ν) + ENNReal.ofReal (4*tautG*ν) := le_self_add
      _ = _ := by rw [e1]; ring
  · have h2 : ENNReal.ofReal (tautG * ∫ x, rough f x) ≤
        ENNReal.ofReal (tautG * ∫ x in Icc (-b') b, rough f x) + ENNReal.ofReal (4*tautG*ν) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hG.le hr0) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : ν^3 ≤ ν := by nlinarith [sq_nonneg ν]
      calc tautG * ∫ x, rough f x ≤ tautG*((∫ x in Icc (-b') b, rough f x) + 4*ν) := by
            gcongr; linarith
        _ = _ := by ring
    have h3 := tsub_le_iff_right.mp a1.1
    calc _ ≤ _ := h2
      _ ≤ (scale n * ∫⁻ X, lineErr f (T n X) univ ∂lineSample f n + ENNReal.ofReal ν) +
          ENNReal.ofReal (4*tautG*ν) := by
          refine add_le_add (h3.trans (add_le_add (mul_le_mul_right (lintegral_mono fun X => ?_) _) le_rfl))
            le_rfl
          exact lintegral_mono_set (subset_univ _)
      _ ≤ (scale n * ∫⁻ X, lineErr f (T n X) univ ∂lineSample f n + ENNReal.ofReal ν) +
          ENNReal.ofReal (4*tautG*ν) + (ENNReal.ofReal (M*ν) + ENNReal.ofReal (M*ν)) := le_self_add
      _ = _ := by rw [e1]; ring

/-- From bounds with a small parameter to a limit. -/
theorem tendsto_of_bounds {a : ℕ → ℝ≥0∞} {r : ℝ} (h : ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 →
    ∀ᶠ n in atTop, a n ≤ ENNReal.ofReal r + ENNReal.ofReal (C*ν) ∧
      ENNReal.ofReal r ≤ a n + ENNReal.ofReal (C*ν)) : Tendsto a atTop (𝓝 (ENNReal.ofReal r)) := by
  obtain ⟨C, hC, h1⟩ := h
  refine (ENNReal.tendsto_nhds ENNReal.ofReal_ne_top).mpr fun η hη => ?_
  obtain ⟨ν, hν, hν1, h2⟩ : ∃ ν : ℝ, 0 < ν ∧ ν ≤ 1/2 ∧ ENNReal.ofReal (C*ν) ≤ η := by
    rcases eq_or_ne η ⊤ with rfl | h
    · exact ⟨1/2, by norm_num, le_rfl, le_top⟩
    have h3 := ENNReal.toReal_pos hη.ne' h
    refine ⟨min (1/2) (η.toReal/C), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    refine ENNReal.ofReal_le_of_le_toReal ?_
    calc C*min (1/2) (η.toReal/C) ≤ C*(η.toReal/C) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  filter_upwards [h1 ν hν hν1] with n h
  exact ⟨tsub_le_iff_right.mpr (h.2.trans (add_le_add le_rfl h2)), h.1.trans (add_le_add le_rfl h2)⟩

/-- **The limit of the risk on the line.** -/
theorem line_limit (hf : LineH1 f) (hp : Pieces f) (hε : Radius ε) (hT : ∀ᶠ n in atTop,
      Measurable (fun p : (Fin n → ℝ) × ℝ => T n p.1 p.2) ∧
      ∀ᵐ X ∂lineSample f n, ∃ l u, Within X l u ∧ Kind X (ε n) k l u (T n X)) :
    Tendsto (fun n => scale n * ∫⁻ X, lineErr f (T n X) univ ∂lineSample f n) atTop
      (𝓝 (ENNReal.ofReal (tautG * ∫ x, rough f x))) :=
  tendsto_of_bounds (line_bounds hf hp hε hT)

end OracleCount.StringLine
