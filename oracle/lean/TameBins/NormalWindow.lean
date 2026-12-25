module

public import TameBins.NormalUnit
public import TameBins.NormalZoom
public import TameBins.NormalPieces
import CountClt.PeakClass
import CountClt.PiecesCutter
import CountClt.PiecesNormal
import CountClt.LimitClt
import CountClt.LimitNear
import Mathlib.Tactic

/-!
# The normal limit in one window, for every density

`exists_model`: a window [u,w) of f in the units of the window is the part [0,1/2) of a density g on
[0,1] with three smooth pieces. The other two pieces are linear, and they give g the mass one.
`window_normal` takes `unit_limit` for g back to f: there is one number v > 0 with `WindowNormal v`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Normal
open OracleCount OracleCount.CLT OracleCount.AlmostSure

/-! ### The density on the unit interval -/

/-- The numbers for the two linear pieces: the first from A to B on a length θ, the second from B to
B' on the rest of a half. -/
theorem exists_numbers {A m : ℝ} (hA : 0 < A) (hm : 0 < m) : ∃ θ B B' : ℝ, 0 < θ ∧ θ < 1/2 ∧
    0 < B ∧ B < A ∧ B < B' ∧ θ*(A+B)/2 + (1/2-θ)*(B+B')/2 = m := by
  set θ := min (1/4) (m/(4*A)) with hθ
  set B := min (A/2) (m/4) with hB
  have h0 : 0 < θ := by positivity
  have h1 : θ ≤ 1/4 := min_le_left _ _
  have h2 : θ*(4*A) ≤ m := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h3 : 0 < B := by positivity
  have h4 : B ≤ A/2 := min_le_left _ _
  have h5 : B ≤ m/4 := min_le_right _ _
  have h6 : 0 < 1/2 - θ := by linarith
  refine ⟨θ, B, (m - θ*(A+B)/2)*2/(1/2-θ) - B, h0, by linarith, h3, by linarith, ?_, ?_⟩
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ h6]
    have h7 : θ*B ≤ θ*A := by gcongr; linarith
    nlinarith
  · rw [add_sub_cancel, mul_div_cancel₀ _ h6.ne']; ring

/-- A linear function. -/
def lin (A c d y : ℝ) : ℝ := A + c*(y-d)

theorem lin_smooth (A c d : ℝ) : ContDiff ℝ 1 (lin A c d) := by unfold lin; fun_prop

theorem lin_deriv (A c d y : ℝ) : deriv (lin A c d) y = c := by
  have : HasDerivAt (lin A c d) (c*1) y :=
    (((hasDerivAt_id y).sub_const d).const_mul c).const_add A
  rw [this.deriv, mul_one]

theorem lin_int (A c d e : ℝ) : ∫ y in d..e, lin A c d y = A*(e-d) + c*(e-d)^2/2 := by
  have h (y : ℝ) (_ : y ∈ uIcc d e) :
      HasDerivAt (fun y => A*(y-d) + c*(y-d)^2/2) (lin A c d y) y := by
    have h1 := (hasDerivAt_id y).sub_const d
    refine ((h1.const_mul A).add (((h1.pow 2).const_mul c).div_const 2)).congr_deriv ?_
    simp only [lin, id]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((lin_smooth A c d).continuous.intervalIntegrable _ _)]
  ring

/-- **A density with a given first half.** -/
theorem exists_model {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hp : ∀ y ∈ Icc (0:ℝ) (1/2), 0 < F y ∧ deriv F y ≠ 0)
    (hm : ∫ y in (0:ℝ)..1/2, F y < 1) :
    ∃ g, Continuous g ∧ PieceSmooth g ∧ ∀ y ∈ Icc (0:ℝ) (1/2), g y = F y := by
  obtain ⟨θ, B, B', h0, h1, hB, hBA, hBB, hs⟩ :=
    exists_numbers (hp (1/2) ⟨by norm_num, le_rfl⟩).1 (sub_pos.mpr hm)
  set A := F (1/2)
  have hθ : 0 < 1/2 - θ := by linarith
  let l₁ := lin A ((B-A)/θ) (1/2)
  let l₂ := lin B ((B'-B)/(1/2-θ)) (1/2+θ)
  have e1 : l₁ (1/2) = A := by simp [l₁, lin]
  have e2 : l₁ (1/2+θ) = B := by simp only [l₁, lin]; field_simp; ring
  have e3 : l₂ (1/2+θ) = B := by simp [l₂, lin]
  let g₂ (y : ℝ) : ℝ := if y ≤ 1/2+θ then l₁ y else l₂ y
  let g (y : ℝ) : ℝ := if y ≤ 1/2 then F y else g₂ y
  have c1 : Continuous l₁ := (lin_smooth _ _ _).continuous
  have c2 : Continuous l₂ := (lin_smooth _ _ _).continuous
  have hg₂ : Continuous g₂ := by
    refine c1.if_le c2 continuous_id continuous_const fun y hy => ?_
    rw [show y = 1/2+θ from hy, e2, e3]
  have hg : Continuous g := by
    refine hF.continuous.if_le hg₂ continuous_id continuous_const fun y hy => ?_
    rw [show y = 1/2 from hy]
    simp only [g₂]
    rw [ite_eq_left (by linarith), e1]
  have g1 (y : ℝ) (hy : y ∈ Icc (0:ℝ) (1/2)) : g y = F y := ite_eq_left hy.2
  have g2 (y : ℝ) (hy : y ∈ Icc (1/2:ℝ) (1/2+θ)) : g y = l₁ y := by
    rcases hy.1.eq_or_lt with h | h
    · rw [← h, g1 _ ⟨by norm_num, le_rfl⟩, e1]
    · simp only [g, g₂]
      rw [ite_eq_right h.not_ge, ite_eq_left hy.2]
  have g3 (y : ℝ) (hy : y ∈ Icc (1/2+θ) 1) : g y = l₂ y := by
    rcases hy.1.eq_or_lt with h | h
    · rw [← h, g2 _ ⟨by linarith, le_rfl⟩, e2, e3]
    · simp only [g, g₂]
      rw [ite_eq_right (by linarith : ¬y ≤ 1/2), ite_eq_right h.not_ge]
  have hI (a b : ℝ) := hg.intervalIntegrable (μ := volume) a b
  have s1 : (B-A)/θ < 0 := div_neg_of_neg_of_pos (by linarith) h0
  have s2 : 0 < (B'-B)/(1/2-θ) := div_pos (by linarith) hθ
  refine ⟨g, hg, ⟨fun y hy => ?_, ?_, 3, fun i => if i = 0 then 0 else if i = 1 then 1/2 else
    if i = 2 then 1/2+θ else 1, by simp, by simp, ?_, ?_⟩, g1⟩
  · rcases le_total y (1/2) with h | h
    · rw [g1 y ⟨hy.1, h⟩]; exact (hp y ⟨hy.1, h⟩).1
    · rcases le_total y (1/2+θ) with h' | h'
      · rw [g2 y ⟨h, h'⟩]
        have k1 : (B-A)/θ*θ = B-A := div_mul_cancel₀ _ h0.ne'
        have k2 := mul_le_mul_of_nonpos_left (by linarith : y-1/2 ≤ θ) s1.le
        simp only [l₁, lin]; linarith
      · rw [g3 y ⟨h', hy.2⟩]
        have := mul_nonneg s2.le (sub_nonneg.mpr h')
        simp only [l₂, lin]; linarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (1/2)) (hI (1/2) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hI (1/2) (1/2+θ)) (hI (1/2+θ) 1)]
    have i1 : ∫ y in (0:ℝ)..1/2, g y = ∫ y in (0:ℝ)..1/2, F y :=
      intervalIntegral.integral_congr fun y hy => g1 y (by rwa [uIcc_of_le (by norm_num)] at hy)
    have i2 : ∫ y in (1/2:ℝ)..1/2+θ, g y = ∫ y in (1/2:ℝ)..1/2+θ, l₁ y :=
      intervalIntegral.integral_congr fun y hy => g2 y (by rwa [uIcc_of_le (by linarith)] at hy)
    have i3 : ∫ y in (1/2+θ)..1, g y = ∫ y in (1/2+θ)..1, l₂ y :=
      intervalIntegral.integral_congr fun y hy => g3 y (by rwa [uIcc_of_le (by linarith)] at hy)
    rw [i1, i2, i3, lin_int, lin_int]
    have j1 : A*(1/2+θ-1/2) + (B-A)/θ*(1/2+θ-1/2)^2/2 = θ*(A+B)/2 := by field_simp; ring
    have j2 : B*(1-(1/2+θ)) + (B'-B)/(1/2-θ)*(1-(1/2+θ))^2/2 = (1/2-θ)*(B+B')/2 := by
      rw [show 1-(1/2+θ) = 1/2-θ by ring]; field_simp; ring
    rw [j1, j2]; linarith
  · refine monotone_nat_of_le_succ fun i => ?_
    rcases i with _ | _ | _ | i
    · norm_num
    · norm_num; linarith
    · norm_num; linarith
    · simp
  · intro i hi
    interval_cases i
    · exact ⟨F, hF, fun y hy => ⟨g1 y (by simpa using hy), (hp y (by simpa using hy)).2⟩⟩
    · exact ⟨l₁, lin_smooth _ _ _, fun y hy => ⟨g2 y (by simpa using hy), by
        rw [lin_deriv]; exact s1.ne⟩⟩
    · exact ⟨l₂, lin_smooth _ _ _, fun y hy => ⟨g3 y (by simpa using hy), by
        rw [lin_deriv]; exact s2.ne'⟩⟩

/-! ### The window in the unit interval -/

variable {f : ℝ → ℝ} {u w : ℝ}

theorem law_mass (hf : Density f) {a b : ℝ} (hab : a ≤ b) :
    (law f).real (Ico a b) = ∫ x in a..b, f x := by
  rw [measureReal_def, law, withDensity_apply _ measurableSet_Ico,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
      (ae_of_all _ fun x => hf.nonneg x), ENNReal.toReal_ofReal
      (integral_nonneg fun x => hf.nonneg x), intervalIntegral.integral_of_le hab,
    integral_Ico_eq_integral_Ioc]

/-- The window has less than the full probability. -/
theorem mass_lt (hf : Density f) (h : IsWindow f u w) : ∫ x in u..w, f x < 1 := by
  obtain ⟨ρ, hρ, h1, h2, h3⟩ := h.sub
  have hI (a b : ℝ) : IntervalIntegrable f volume a b := hf.integrable.intervalIntegrable
  have k1 : 0 < ∫ x in w..w+ρ/2, f x := intervalIntegral.intervalIntegral_pos_of_pos_on (hI _ _)
    (fun x hx => (h3 x ⟨by linarith [hx.1, h.lt], by linarith [hx.2]⟩).1) (by linarith)
  have k2 := hf.mass_le_one (a := u) (b := w+ρ/2) (by linarith [h.lt])
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI u w) (hI w _)] at k2
  linarith

/-- **The window of f is the first half of a density on [0,1]** with smooth pieces. -/
theorem exists_unit (hf : Density f) (h : IsWindow f u w) : ∃ (g : ℝ → ℝ) (t s : ℝ),
    Continuous g ∧ PieceSmooth g ∧ t + s*u = 0 ∧ t + s*w = 1/2 ∧ Scaled f g t s u w ∧
      Moved (law f) (densLaw g) t s u w := by
  obtain ⟨ρ, hρ, h1, h2, h3⟩ := h.sub
  have hℓ : 0 < w - u := sub_pos.mpr h.lt
  set ℓ := w - u
  -- the density in the window, in units of the window
  let φ (z : ℝ) : ℝ := 2*ℓ*f (u + ℓ*z)
  let φ' (z : ℝ) : ℝ := 2*ℓ*(deriv f (u + ℓ*z)*ℓ)
  have hO : IsOpen (Ioo (u-ρ) (w+ρ)) := isOpen_Ioo
  have hz (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : u + ℓ*z ∈ Icc u w := by
    have a1 := mul_nonneg hℓ.le hz.1
    have a2 := mul_le_mul_of_nonneg_left hz.2 hℓ.le
    exact ⟨by linarith, by simp only [ℓ] at a2 ⊢; linarith⟩
  have hd (z : ℝ) (hz' : z ∈ Icc (0:ℝ) 1) : HasDerivAt φ (φ' z) z := by
    have a1 : HasDerivAt f (deriv f (u+ℓ*z)) (u+ℓ*z) := ((h2.differentiableOn (by norm_num)
      _ (h1 (hz z hz'))).differentiableAt (hO.mem_nhds (h1 (hz z hz')))).hasDerivAt
    have a2 : HasDerivAt (fun z => u + ℓ*z) ℓ z := by
      simpa using ((hasDerivAt_id z).const_mul ℓ).const_add u
    exact (a1.comp z a2).const_mul (2*ℓ)
  have hc : ContinuousOn φ' (Icc 0 1) := by
    have a1 : ContinuousOn (deriv f) (Ioo (u-ρ) (w+ρ)) :=
      h2.continuousOn_deriv_of_isOpen hO (by norm_num)
    exact ((a1.comp (by fun_prop : Continuous fun z : ℝ => u + ℓ*z).continuousOn
      fun z hz' => h1 (hz z hz')).mul continuousOn_const).const_mul _
  obtain ⟨F, hF, hFe⟩ := exists_contDiff (fun z hz' => (hd z hz').hasDerivWithinAt) hc
  let G (y : ℝ) : ℝ := F (2*y)
  have hG : ContDiff ℝ 1 G := hF.comp (by fun_prop)
  have h2y (y : ℝ) (hy : y ∈ Icc (0:ℝ) (1/2)) : 2*y ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hGe (y : ℝ) (hy : y ∈ Icc (0:ℝ) (1/2)) : G y = 2*ℓ*f (u + 2*ℓ*y) := by
    simp only [G]
    rw [← (hFe _ (h2y y hy)).1]
    simp only [φ]; congr 2; ring
  have hint : ∫ y in (0:ℝ)..1/2, G y = ∫ x in u..w, f x := by
    have a1 : ∫ y in (0:ℝ)..1/2, G y = ∫ y in (0:ℝ)..1/2, 2*ℓ*f (u + 2*ℓ*y) :=
      intervalIntegral.integral_congr fun y hy => hGe y (by rwa [uIcc_of_le (by norm_num)] at hy)
    rw [a1, intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_add_mul]
    congr 1
    · ring
    · simp only [ℓ]; ring
  obtain ⟨g, hgc, hgp, hge⟩ := exists_model hG (fun y hy => by
    refine ⟨?_, ?_⟩
    · rw [hGe y hy]
      have := (h3 _ (h1 (hz _ (h2y y hy)))).1
      rw [show u + ℓ*(2*y) = u + 2*ℓ*y by ring] at this
      positivity
    · have a1 : HasDerivAt G (deriv F (2*y)*2) y := by
        have a2 : HasDerivAt (fun y : ℝ => 2*y) 2 y := by
          simpa using (hasDerivAt_id y).const_mul (2:ℝ)
        exact ((hF.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp y a2
      rw [a1.deriv, (hFe _ (h2y y hy)).2]
      have := (h3 _ (h1 (hz _ (h2y y hy)))).2
      simp only [φ']
      exact mul_ne_zero (mul_ne_zero (by positivity) (mul_ne_zero this hℓ.ne')) two_ne_zero)
    (by rw [hint]; exact mass_lt hf h)
  set s := 1/(2*ℓ) with hs
  have hs0 : 0 < s := by positivity
  have t0 : -(s*u) + s*u = 0 := by ring
  have t1 : -(s*u) + s*w = 1/2 := by
    rw [show -(s*u) + s*w = s*ℓ by simp only [ℓ]; ring, hs]; field_simp
  have hzo (x : ℝ) (hx : x ∈ Icc u w) : -(s*u) + s*x ∈ Icc (0:ℝ) (1/2) := by
    rw [← t0, ← t1]; exact ⟨by gcongr; exact hx.1, by gcongr; exact hx.2⟩
  have hsc : ∀ x ∈ Icc u w, f x = s*g (-(s*u) + s*x) := fun x hx => by
    rw [hge _ (hzo x hx), hGe _ (hzo x hx), ← mul_assoc,
      show s*(2*ℓ) = 1 by rw [hs]; field_simp, one_mul]
    congr 1; rw [hs]; field_simp; ring
  have hg1 := hgp.kinked.h1
  have := hg1.prob
  have := hf.prob
  refine ⟨g, -(s*u), s, hgc, hgp, t0, t1, ⟨hs0, hsc⟩, hs0, ?_⟩
  -- the laws in the window
  have hmz : Measurable fun x : ℝ => -(s*u) + s*x := by fun_prop
  have := Measure.isFiniteMeasure_map (law f) (fun x : ℝ => -(s*u) + s*x)
  refine Measure.ext_of_Ico _ _ fun a b _ => ?_
  rw [Measure.restrict_apply measurableSet_Ico, Measure.restrict_apply measurableSet_Ico,
    Ico_inter_Ico, Measure.map_apply hmz measurableSet_Ico]
  set a' := a ⊔ (-(s*u)+s*u) with ha'
  set b' := b ⊓ (-(s*u)+s*w) with hb'
  rcases le_or_gt b' a' with h4 | h4
  · simp [Ico_eq_empty_of_le h4]
  let c := (a' + s*u)/s
  let d := (b' + s*u)/s
  have ec : -(s*u) + s*c = a' := by simp only [c]; field_simp; ring
  have ed : -(s*u) + s*d = b' := by simp only [d]; field_simp; ring
  have hcd : c < d := by simp only [c, d]; gcongr
  have hc0 : u ≤ c := by
    have : -(s*u)+s*u ≤ a' := le_max_right _ _
    rw [← ec] at this
    exact le_of_mul_le_mul_left (by linarith) hs0
  have hd0 : d ≤ w := by
    have : b' ≤ -(s*u)+s*w := min_le_right _ _
    rw [← ed] at this
    exact le_of_mul_le_mul_left (by linarith) hs0
  have hpre : (fun x => -(s*u) + s*x) ⁻¹' Ico a' b' = Ico c d := by
    have := zoom_Ico hs0 (-(s*u)) c d
    rwa [ec, ed] at this
  rw [hpre, ← measureReal_eq_measureReal_iff, law_mass hf hcd.le, densLaw_mass hg1
    (by rw [← t0]; exact le_max_right _ _) h4.le
    ((min_le_right _ _).trans (by rw [t1]; norm_num)), ← ec, ← ed]
  have k1 : ∫ x in c..d, f x = ∫ x in c..d, s*g (-(s*u) + s*x) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hcd.le] at hx
      exact hsc x ⟨hc0.trans hx.1, hx.2.trans hd0⟩
  rw [k1, intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_add_mul]

/-- **The normal limit in one window.** There is one number v > 0 for all densities, all windows and
both counts. -/
theorem window_normal : ∃ v : ℝ≥0, 0 < v ∧ WindowNormal v := by
  obtain ⟨V, hV⟩ := exists_windowLimit window_near
  obtain ⟨σ, hσ, hrate⟩ := exists_rate hV
  refine ⟨⟨σ^2, sq_nonneg σ⟩, by change 0 < σ^2; positivity, fun f hf u w h win hw => ?_⟩
  obtain ⟨g, t₀, s, hgc, hgp, e0, e1, hsc, hmv⟩ := exists_unit hf h
  have hk := hgp.kinked
  have hr := hk.regular hgc
  have := hr.h1.prob
  have := hf.prob
  obtain ⟨L1, L2⟩ := unit_limit hr (hk.hasCutter hgc) hw (hgp.long_close hV hrate hw hgc)
    (b := 1/2) ⟨by norm_num, by norm_num⟩
  have hq : ∫ x in (0:ℝ)..1/2, g x = (law f).real (Ico u w) := by
    rw [hmv.mass, e0, e1, densLaw_mass hr.h1 le_rfl (by norm_num) (by norm_num)]
  rw [hq] at L1 L2
  have hwin (n : ℕ) (X : Fin n → ℝ) :
      win f n u w (draw n X) = win g n 0 (1/2) (zoom t₀ s (draw n X)) := by
    rw [hsc.win hw h.lt, e0, e1]; rfl
  have hT (n : ℕ) (hn : 0 < n) :
      Measurable[countField (Ico (t₀+s*u) (t₀+s*w))] (win g n 0 (1/2)) := by
    rw [e0, e1]; exact hw.measurable hgc hn (by norm_num)
  have hTm (n : ℕ) (hn : 0 < n) : Measurable (win g n 0 (1/2)) :=
    (hT n hn).mono (countField_le _) le_rfl
  have hlaw (n : ℕ) (hn : 0 < n) : (samples f n).map (fun X => win f n u w (draw n X)) =
      (iidLaw (densLaw g) n).map fun X => win g n 0 (1/2) (draw n X) := by
    simp only [hwin]; exact hmv.iid (hT n hn) n
  have m1 (n : ℕ) (hn : 0 < n) : Measurable fun X : Fin n → ℝ => win f n u w (draw n X) := by
    simp only [hwin]; exact (hTm n hn).comp ((zoom_meas t₀ s).comp (measurable_draw n))
  have m2 (n : ℕ) (hn : 0 < n) : Measurable fun X : Fin n → ℝ => win g n 0 (1/2) (draw n X) :=
    (hTm n hn).comp (measurable_draw n)
  constructor
  · intro t Φ hΦ hΦ1
    rw [Metric.tendsto_nhds]
    intro e he
    filter_upwards [L1 t (e/2) (half_pos he), eventually_gt_atTop 0] with n h1 hn
    obtain ⟨A, hA, hA2⟩ := hmv.exists_outside (hΦ n hn) (hΦ1 n) n
    have hmean : ∫ Y, win f n u w (draw n Y) ∂samples f n =
        ∫ Z, win g n 0 (1/2) (draw n Z) ∂iidLaw (densLaw g) n := by
      have := congrArg (fun μ : Measure ℝ => ∫ x, x ∂μ) (hlaw n hn)
      rwa [integral_map (m1 n hn).aemeasurable (by fun_prop),
        integral_map (m2 n hn).aemeasurable (by fun_prop)] at this
    set m := ∫ Z, win g n 0 (1/2) (draw n Z) ∂iidLaw (densLaw g) n
    let a : ℂ := Complex.exp (-(σ^2*(law f).real (Ico u w)*t^2/2) : ℝ)
    let E (b' : Batch) : ℂ := Complex.exp (Complex.I * (t*((win g n 0 (1/2) b' - m)/√n) : ℝ)) - a
    have hE : Measurable[countField (Ico (t₀+s*u) (t₀+s*w))] E := by
      have k1 : Measurable fun x : ℝ =>
          Complex.exp (Complex.I * (t*((x - m)/√n) : ℝ)) - a := by fun_prop
      exact k1.comp (hT n hn)
    have hE1 (b' : Batch) : ‖E b'‖ ≤ 1 + ‖a‖ := by
      refine (norm_sub_le _ _).trans (add_le_add_left (le_of_eq ?_) _)
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have h2 := hA2 E _ hE hE1
    rw [e0, e1] at h2
    have hΦm : Measurable fun X : Fin n → ℝ => Φ n (draw n X) :=
      ((hΦ n hn).mono (countField_le _) le_rfl).comp (measurable_draw n)
    have i1 : Integrable (fun X => Φ n (draw n X)) (iidLaw (law f) n) :=
      Integrable.of_bound hΦm.aestronglyMeasurable 1 (ae_of_all _ fun X => hΦ1 n _)
    have i2 : Integrable (fun X => Complex.exp (Complex.I * (t * cen f (fun n => win f n u w) n X
        : ℝ)) * Φ n (draw n X)) (iidLaw (law f) n) := by
      refine i1.bdd_mul (c := 1) (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun X => ?_)
      · have k1 : Measurable fun x : ℝ => Complex.exp (Complex.I * (t*((x - m)/√n) : ℝ)) := by
          fun_prop
        have k2 := k1.comp (m1 n hn)
        simp only [cen, hmean]; exact k2
      · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have h3 : (∫ X, Complex.exp (Complex.I * (t * cen f (fun n => win f n u w) n X : ℝ)) *
          Φ n (draw n X) ∂samples f n) - a * ∫ X, Φ n (draw n X) ∂samples f n =
        ∫ X, E (zoom t₀ s (draw n X)) * Φ n (draw n X) ∂iidLaw (law f) n := by
      rw [← integral_const_mul]
      refine (integral_sub i2 (i1.const_mul a)).symm.trans (integral_congr_ae
        (ae_of_all _ fun X => ?_))
      simp only [E, cen, hmean, sub_mul]
      rw [hwin]
    rw [dist_zero_right]
    refine lt_of_le_of_lt ?_ (half_lt_self he)
    refine le_trans (le_of_eq (congrArg norm h3)) ?_
    rw [h2]
    exact h1 A hA
  · refine L2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have k1 := variance_map (X := fun x : ℝ => x) (μ := samples f n) (by fun_prop)
      (m1 n hn).aemeasurable
    have k2 := variance_map (X := fun x : ℝ => x) (μ := iidLaw (densLaw g) n) (by fun_prop)
      (m2 n hn).aemeasurable
    rw [hlaw n hn] at k1
    exact congrArg (· / (n:ℝ)) (k2.symm.trans k1)

end TameBins.Normal
