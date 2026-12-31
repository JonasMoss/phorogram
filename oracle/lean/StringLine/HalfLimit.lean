module

public import StringLine.HalfShape

/-! # The limit of the risk on the half line

`half_limit`: the string starts at 0 with the value 0. Then n^{2/3} E ∫ (T-f)² tends to
G ∫_0^∞ (f|f'|)^{2/3} for a density in H¹[0,∞) with finitely many monotone pieces. If f(0) = 0, this
is the result on the line. If f(0) > 0, the compact part is (0,b], and only the right tail is left. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts HalfRisk

variable {f : ℝ → ℝ} {ε : ℕ → ℝ} {k : Bool} {T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ}

theorem half_cdf_zero (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) : lineCDF (half f) x = 0 := by
  rw [lineCDF, integral_Iic_eq_integral_Iio, setIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)
    fun y hy => half_neg (lt_of_lt_of_le hy hx)]
  simp

/-- The integrand of the limit on (0,∞). -/
theorem half_rough_int (h : HalfH1 f) : IntegrableOn (rough (half f)) (Ioi 0) := by
  have hR := half_right h
  have hm : Measurable (rough (half f)) := (hR.meas.mul
    (continuous_abs.measurable.comp (measurable_deriv _))).pow_const _
  refine (hR.density.integrable.integrableOn.add hR.deriv_sq).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (rough_nonneg hR.density x)]
  exact rough_le hR.density x

theorem half_rough (f : ℝ → ℝ) :
    ∫ x in Ioi 0, rough (half f) x = ∫ x in Ici 0, (f x * |deriv f x|)^(2/3:ℝ) := by
  rw [integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [rough, half_eq (le_of_lt hx), half_deriv hx]

theorem half_rough_line (h0 : f 0 = 0) :
    ∫ x, rough (half f) x = ∫ x in Ioi 0, rough (half f) x := by
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rcases le_or_gt x 0 with hx | hx
  · rw [indicator_of_notMem (fun h : 0 < x => h.not_ge hx)]
    have : half f x = 0 := by
      rcases hx.lt_or_eq with h1 | rfl
      · exact half_neg h1
      · rw [half_eq le_rfl, h0]
    rw [rough, this, zero_mul, Real.zero_rpow (by norm_num)]
  · rw [indicator_of_mem (show x ∈ Ioi 0 from hx)]

/-- **The bounds for a choice of the right end.** -/
theorem half_bounds (h : HalfH1 f) (h0 : 0 < f 0) (hp : HalfPieces f) (hε : Radius ε)
    (hT : ∀ᶠ n in atTop, Measurable (fun p : (Fin n → ℝ) × ℝ => T n p.1 p.2) ∧
      ∀ᵐ X ∂lineSample (half f) n, ∃ u, Within X 0 u ∧ Kind X (ε n) k 0 u (T n X)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1/2 → ∀ᶠ n in atTop,
      scale n * ∫⁻ X, lineErr (half f) (T n X) univ ∂lineSample (half f) n ≤
        ENNReal.ofReal (tautG * ∫ x in Ioi 0, rough (half f) x) + ENNReal.ofReal (C*ν) ∧
      ENNReal.ofReal (tautG * ∫ x in Ioi 0, rough (half f) x) ≤
        scale n * ∫⁻ X, lineErr (half f) (T n X) univ ∂lineSample (half f) n + ENNReal.ofReal (C*ν) := by
  have hf := half_right h
  have hd := hf.density
  have hpl := hp.line h
  obtain ⟨B, hB, hfB'⟩ := hf.bdd
  have hfB (x : ℝ) : half f x ≤ B := by
    rcases le_or_gt 0 x with hx | hx
    · exact hfB' x hx
    · rw [half_neg hx]; exact hB.le
  obtain ⟨M, hM, hmean⟩ := tail_mean hε.rates hB
  have hG := tautG_pos
  have hK : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample (half f) n, ∃ l u, Within X l u ∧ l = 0 ∧
      Kind X (ε n) k l u (T n X) :=
    hT.mono fun n h => h.2.mono fun X ⟨u, h1, h2⟩ => ⟨0, u, h1, rfl, h2⟩
  refine ⟨M + 1 + 2*tautG, by positivity, fun ν hν hν1 => ?_⟩
  have hpos (c : ℝ) (hc : 0 < half f c) : 0 ≤ c := by
    by_contra! h1
    rw [half_neg h1] at hc; exact hc.false
  obtain ⟨c, b, r₃, g₁, r₄, g₂, q, θ, hR⟩ := right_end hd (fun c hc => hf.mono (hpos c hc)) hpl hν
  have hc0 := hpos c hR.pos
  have hν3 : ν^3 ≤ 1/8 := by
    calc ν^3 ≤ (1/2)^3 := by gcongr
      _ = _ := by norm_num
  have mR := hR.mass
  have hm := lineCDF_mono hd
  have o0 := hR.lt
  have o1 := hR.a3.1.trans hR.a3.2.1
  have o2 := hR.a4.1.trans hR.a4.2.1
  have o3 := hR.room
  have hcore : Core (half f) (deriv (half f)) 0 q :=
    ⟨hd, by linarith, by rwa [half_eq le_rfl], hR.top, hf.int _ _ le_rfl (by linarith),
      hf.sq_int le_rfl (by linarith), fun x hx => by linarith [hf.ftc 0 x le_rfl hx.1]⟩
  have hlow : lowEnd (half f) 0 = 0 := by rw [lowEnd, half_cdf_zero f le_rfl, zero_div, sub_zero]
  -- the compact part
  have L1 := inner_limit_of (K := Ioc 0 b) hcore hB hfB (unit_pieces hcore hpl) hR.small measurableSet_Ioc
    (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) hε (P := fun l => l = 0) (k := k) (by
      intro n hn e he he' X l u T hw hl ⟨s, H, S, m, t, w, hD, hTX⟩ hsup hX B' v h1 x hx
      subst hl
      obtain ⟨L', U', S', m', t', w', hD', hS0, hLU⟩ := unit_drawn hcore h1 hX hn he
      have hθ := hR.small
      have hF2 : 0 < lineCDF (half f) g₂ := by
        have := hm (show c ≤ g₂ by linarith)
        linarith
      have hu : g₂ ≤ u := by
        by_contra! h2
        have h3 := upCdf_high (X := X) hn fun i => (hw i).2.trans h2.le
        linarith [(walls_near hd X g₂).1, hR.high]
      have hends := hcore.ends
      rw [hlow] at hD' hS0
      have hS0' : S 0 = S' 0 := by
        rw [hD.left, hS0]; exact loCdf_low fun i => (hw i).1
      have key := couple_left (F := lineCDF (half f)) (θ := θ) hD hD' (a := q)
        (fun x hx => (hLU x hx).1.symm) (fun x hx => (hLU x hx).2.symm) hS0' hR.room
        (by linarith : 0 ≤ b) hu (by linarith)
        (fun x hx => (path_near hd hD ⟨by linarith [hx.1], hx.2.trans hu⟩ rfl rfl).trans (by linarith))
        (fun x hx => (path_near hd hD' ⟨by linarith [hx.1], by linarith [hx.2]⟩
          (hLU x ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
          (hLU x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2).trans (by linarith))
        hR.a3 hR.a4 ⟨hx.1.le, hx.2⟩
      rw [hTX, hlow]
      cases k
      · exact key.1
      · exact key.2) hK
  have L1' := (ENNReal.tendsto_nhds ENNReal.ofReal_ne_top).mp L1 (ENNReal.ofReal ν) (ENNReal.ofReal_pos.mpr hν)
  have L2 := hmean (half f) c ν b hR.tail hfB hν (by linarith) hR.pos (by linarith) mR hR.lt k T
    (hK.mono fun n h => h.mono fun X ⟨l, u, h1, _, h2⟩ => ⟨l, u, h1, h2⟩)
  -- the limit over the compact part
  have hri := half_rough_int h
  have hb0 : 0 ≤ b := by linarith
  have e0 : ∫ x in Ioi 0, rough (half f) x = (∫ x in Ioc 0 b, rough (half f) x) +
      ∫ x in Ioi b, rough (half f) x := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hri.mono_set Ioc_subset_Ioi_self)
      (hri.mono_set (Ioi_subset_Ioi hb0)), Ioc_union_Ioi_eq_Ioi hb0]
  have hr0 : 0 ≤ ∫ x in Ioc 0 b, rough (half f) x := integral_nonneg fun x => rough_nonneg hd x
  have hr1 : 0 ≤ ∫ x in Ioi b, rough (half f) x := integral_nonneg fun x => rough_nonneg hd x
  have hsb : IntegrableOn (fun x => deriv (half f) x^2) (Ioi b) := hf.deriv_sq.mono_set (Ioi_subset_Ioi hb0)
  have hr2 : ∫ x in Ioi b, rough (half f) x ≤ 2*ν^3 := by
    refine (integral_mono (hri.mono_set (Ioi_subset_Ioi hb0)) (hd.integrable.integrableOn.add hsb)
      (rough_le hd)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hd.integrable.integrableOn hsb]
    have e1 : ∫ x in Ioi b, half f x = 1 - lineCDF (half f) b := by
      rw [lineCDF, ← hd.total, ← integral_add_compl measurableSet_Iic hd.integrable, compl_Iic]; ring
    have e2 := (setIntegral_mono_set hR.tail.h1.deriv_sq (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun x (hx : x ∈ Ioi b) => (hR.lt.trans hx : x ∈ Ioi c))).trans hR.tail.energy
    linarith [hm hR.lt.le]
  filter_upwards [L1', L2, hT] with n a1 a2 a5
  have e1 : ENNReal.ofReal ((M+1+2*tautG)*ν) = ENNReal.ofReal (M*ν) +
      ENNReal.ofReal ν + ENNReal.ofReal (2*tautG*ν) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  constructor
  · have hms (K : Set ℝ) := lineErr_measurable hf.meas a5.1 K
    have h1 : ∫⁻ X, lineErr (half f) (T n X) univ ∂lineSample (half f) n ≤
        ∫⁻ X, lineErr (half f) (T n X) (Ioc 0 b) ∂lineSample (half f) n +
        ∫⁻ X, lineErr (half f) (T n X) (Ici b) ∂lineSample (half f) n := by
      rw [← lintegral_add_left (hms _)]
      refine lintegral_mono_ae (a5.2.mono fun X ⟨u, hw, hKi⟩ => ?_)
      obtain ⟨s, H, S, m, t, w, hD, hTX⟩ := hKi.or
      have z : lineErr (half f) (T n X) (Iic 0) = 0 := by
        rw [lineErr, setLIntegral_congr Iio_ae_eq_Iic.symm, setLIntegral_congr_fun measurableSet_Iio
          (g := fun _ => 0) fun x hx => ?_]
        · simp
        · have hx' : x ∉ Ico 0 u := fun h => h.1.not_gt hx
          have : T n X x = 0 := by
            rcases hTX with h | h <;> rw [h]
            · exact hD.slope_out x hx'
            · exact hD.hist_out x hx'
          beta_reduce
          rw [this, half_neg hx]; simp
      refine le_trans (lintegral_mono_set (t := (Iic 0 ∪ Ioc 0 b) ∪ Ici b) fun x _ => ?_)
        ((lintegral_union_le _ _ _).trans (add_le_add ((lintegral_union_le _ _ _).trans ?_) le_rfl))
      · rcases le_or_gt x 0 with h | h
        · exact .inl (.inl h)
        rcases le_total x b with h' | h'
        · exact .inl (.inr ⟨h, h'⟩)
        · exact .inr h'
      · exact (add_le_add z.le le_rfl).trans_eq (zero_add _)
    calc _ ≤ scale n * ∫⁻ X, lineErr (half f) (T n X) (Ioc 0 b) ∂lineSample (half f) n +
          scale n * ∫⁻ X, lineErr (half f) (T n X) (Ici b) ∂lineSample (half f) n := by
          rw [← mul_add]; exact mul_le_mul_right h1 _
      _ ≤ (ENNReal.ofReal (tautG * ∫ x in Ioi 0, rough (half f) x) + ENNReal.ofReal ν) +
          ENNReal.ofReal (M*ν) := by
          refine add_le_add (a1.2.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl)) a2
          exact mul_le_mul_of_nonneg_left (by rw [e0]; exact le_add_of_nonneg_right hr1) hG.le
      _ ≤ (ENNReal.ofReal (tautG * ∫ x in Ioi 0, rough (half f) x) + ENNReal.ofReal ν) +
          ENNReal.ofReal (M*ν) + ENNReal.ofReal (2*tautG*ν) := le_self_add
      _ = _ := by rw [e1]; ring
  · have h2 : ENNReal.ofReal (tautG * ∫ x in Ioi 0, rough (half f) x) ≤
        ENNReal.ofReal (tautG * ∫ x in Ioc 0 b, rough (half f) x) + ENNReal.ofReal (2*tautG*ν) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hG.le hr0) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : ν^3 ≤ ν := by nlinarith [sq_nonneg ν]
      calc _ ≤ tautG*((∫ x in Ioc 0 b, rough (half f) x) + 2*ν) := by
            rw [e0]; gcongr; linarith
        _ = _ := by ring
    have h3 := tsub_le_iff_right.mp a1.1
    calc _ ≤ _ := h2
      _ ≤ (scale n * ∫⁻ X, lineErr (half f) (T n X) univ ∂lineSample (half f) n + ENNReal.ofReal ν) +
          ENNReal.ofReal (2*tautG*ν) := by
          refine add_le_add (h3.trans (add_le_add (mul_le_mul_right (lintegral_mono fun X => ?_) _) le_rfl))
            le_rfl
          exact lintegral_mono_set (subset_univ _)
      _ ≤ (scale n * ∫⁻ X, lineErr (half f) (T n X) univ ∂lineSample (half f) n + ENNReal.ofReal ν) +
          ENNReal.ofReal (2*tautG*ν) + ENNReal.ofReal (M*ν) := le_self_add
      _ = _ := by rw [e1]; ring

/-- **The limit of the risk on the half line.** -/
theorem half_limit (h : HalfH1 f) (hp : HalfPieces f) (hε : Radius ε)
    (hT : ∀ᶠ n in atTop, Measurable (fun p : (Fin n → ℝ) × ℝ => T n p.1 p.2) ∧
      ∀ᵐ X ∂lineSample (half f) n, ∃ u, Within X 0 u ∧ Kind X (ε n) k 0 u (T n X)) :
    Tendsto (fun n => scale n * ∫⁻ X, lineErr (half f) (T n X) univ ∂lineSample (half f) n) atTop
      (𝓝 (ENNReal.ofReal (tautG * ∫ x in Ioi 0, rough (half f) x))) := by
  rcases (h.nonneg 0 le_rfl).eq_or_lt with h0 | h0
  · rw [← half_rough_line h0.symm]
    exact line_limit (half_line h h0.symm) (hp.line h) hε
      (hT.mono fun n h => ⟨h.1, h.2.mono fun X ⟨u, h1⟩ => ⟨0, u, h1⟩⟩)
  · exact tendsto_of_bounds (half_bounds h h0 hp hε hT)

end OracleCount.StringLine
