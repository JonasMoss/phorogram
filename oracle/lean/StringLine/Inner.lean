module

public import StringLine.Couple
public import StringLine.CrudeMean
public import StringLine.UnitInner

/-! # The loss on a compact part of the line

`inner_limit`: let K = [e₂,g₀], with intervals next to K on which the distribution function is convex
at the left and concave at the right. Then n^{2/3} E ∫_K (T-f)² tends to G ∫_K (f|f'|)^{2/3}, for the
slope and the histogram T of a string on any interval that contains the sample. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts GeneralPilot SharpRisk

variable {f γ g : ℝ → ℝ} {p q x B : ℝ} {n : ℕ} {ε : ℕ → ℝ}

/-! ### A density on [0,1] as a density on the line -/

/-- The density g on (0,1], zero outside. -/
def cut (g : ℝ → ℝ) : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (ext g)

theorem cut_eq (hx : x ∈ Ioc (0:ℝ) 1) : cut g x = ext g x := indicator_of_mem hx _

theorem cut_dens (hg : H1Density g) : SquareDensity (cut g) := by
  have hc := hg.dens.cont
  refine ⟨fun x => indicator_nonneg (fun x _ => hg.dens.nonneg x) x, ?_, ?_, ?_⟩
  · exact (hc.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  · have h1 : ∫ x in (0:ℝ)..1, ext g x = ∫ x in (0:ℝ)..1, g x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      exact ext_eq hx
    rw [cut, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      h1, hg.mass]
  · have e : (fun x => cut g x^2) = (Ioc (0:ℝ) 1).indicator fun x => ext g x^2 := by
      funext x
      by_cases h : x ∈ Ioc (0:ℝ) 1
      · simp only [cut, indicator_of_mem h]
      · simp only [cut, indicator_of_notMem h]; norm_num
    rw [e]
    exact ((hc.pow 2).integrableOn_Ioc).integrable_indicator measurableSet_Ioc

theorem cut_law (hg : H1Density g) : tailLaw (cut g) = densLaw g := by
  rw [← hg.law_ext, tailLaw, densLaw, ← withDensity_indicator measurableSet_Ioc]
  congr 1; funext x
  by_cases h : x ∈ Ioc (0:ℝ) 1
  · simp only [cut, indicator_of_mem h]
  · simp only [cut, indicator_of_notMem h, ENNReal.ofReal_zero]

theorem cut_bdd (hg : H1Density g) : ∃ B : ℝ, 0 < B ∧ ∀ x, cut g x ≤ B := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1)
    hg.dens.cont.continuousOn
  refine ⟨|M|+1, by positivity, fun x => ?_⟩
  by_cases h : x ∈ Ioc (0:ℝ) 1
  · rw [cut_eq h]
    have := hM x (Ioc_subset_Icc_self h)
    linarith [le_abs_self M, (abs_le.mp this).2]
  · rw [cut, indicator_of_notMem h]; positivity

/-! ### The scale -/

section scale
variable (h : Core f γ p q)
include h

theorem Core.unitDens_eq (hx : x ∈ Icc p q) :
    unitDens f p q ((x-lowEnd f p)/span f p q) = span f p q * f x := by
  rw [unitDens, mul_div_cancel₀ _ h.span_pos.ne', add_sub_cancel, flat, clamp_eq hx]

theorem Core.unit_pos (hx : x ∈ Ioo p q) : (x-lowEnd f p)/span f p q ∈ Ioc (0:ℝ) 1 := by
  have hW := h.span_pos
  have h1 := h.ends
  refine ⟨div_pos (by linarith [hx.1]) hW, (div_le_one hW).mpr ?_⟩
  unfold span; linarith [hx.2]

theorem Core.unit_deriv (hx : x ∈ Ioo p q) :
    deriv (unitDens f p q) ((x-lowEnd f p)/span f p q) = span f p q ^ 2 * deriv f x := by
  have hW := h.span_pos
  have e : unitDens f p q =ᶠ[𝓝 ((x-lowEnd f p)/span f p q)]
      fun u => span f p q * f (lowEnd f p + span f p q * u) := by
    have h1 : ContinuousAt (fun u => lowEnd f p + span f p q * u) ((x-lowEnd f p)/span f p q) := by
      fun_prop
    have h2 : lowEnd f p + span f p q * ((x-lowEnd f p)/span f p q) = x := by
      rw [mul_div_cancel₀ _ hW.ne']; ring
    filter_upwards [h1.preimage_mem_nhds (Ioo_mem_nhds (h2 ▸ hx.1) (h2 ▸ hx.2))] with u hu
    rw [unitDens, flat, clamp_eq (Ioo_subset_Icc_self hu)]
  rw [e.deriv_eq, deriv_const_mul_field]
  have h3 := deriv_comp_mul_left (span f p q) (fun y => f (lowEnd f p + y)) ((x-lowEnd f p)/span f p q)
  rw [h3, smul_eq_mul, mul_div_cancel₀ _ hW.ne', deriv_comp_const_add, add_sub_cancel]
  ring

/-- The part of [0,1] that corresponds to K. -/
def unitPart (f : ℝ → ℝ) (p q : ℝ) (K : Set ℝ) : Set ℝ := (fun x => (x-lowEnd f p)/span f p q) '' K

theorem Core.part_sub {K : Set ℝ} (hK : K ⊆ Ioo p q) : unitPart f p q K ⊆ Ioc 0 1 := by
  rintro _ ⟨x, hx, rfl⟩
  exact h.unit_pos (hK hx)

theorem Core.part_inj : Function.Injective fun x => (x-lowEnd f p)/span f p q := fun a b hab => by
  have := (div_left_inj₀ h.span_pos.ne').mp hab
  linarith

theorem Core.part_meas {K : Set ℝ} (hK : MeasurableSet K) : MeasurableSet (unitPart f p q K) :=
  hK.image_of_measurable_injOn (by fun_prop) h.part_inj.injOn

omit h in
theorem part_deriv (K : Set ℝ) (x : ℝ) :
    HasDerivWithinAt (fun x => (x-lowEnd f p)/span f p q) (1/span f p q) K x :=
  (((hasDerivAt_id x).sub_const _).div_const _).hasDerivWithinAt

/-- The loss after the change of scale. -/
theorem Core.loss_scale {K : Set ℝ} (hK : MeasurableSet K) (hKp : K ⊆ Ioo p q) {T T' : ℝ → ℝ}
    (hT : ∀ x ∈ K, T x = T' ((x-lowEnd f p)/span f p q)/span f p q) :
    lineErr f T K = ENNReal.ofReal (1/span f p q) *
      lineErr (cut (unitDens f p q)) T' (unitPart f p q K) := by
  have hW := h.span_pos
  rw [lineErr, lineErr, unitPart, lintegral_image_eq_lintegral_abs_deriv_mul hK
    (fun x _ => part_deriv K x) h.part_inj.injOn, abs_of_pos (by positivity),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hK fun x hx => ?_
  have h1 := h.unit_pos (hKp hx)
  rw [← ENNReal.ofReal_mul (by positivity), cut_eq h1, ext_eq (Ioc_subset_Icc_self h1),
    h.unitDens_eq (Ioo_subset_Icc_self (hKp hx)), hT x hx]
  congr 1; field_simp

/-- The limit after the change of scale. -/
theorem Core.limit_scale {K : Set ℝ} (hK : MeasurableSet K) (hKp : K ⊆ Ioo p q) :
    ∫ x in unitPart f p q K, (unitDens f p q x * |deriv (unitDens f p q) x|)^(2/3:ℝ) =
      span f p q * ∫ x in K, (f x * |deriv f x|)^(2/3:ℝ) := by
  have hW := h.span_pos
  rw [unitPart, integral_image_eq_integral_abs_deriv_smul hK (fun x _ => part_deriv K x)
    h.part_inj.injOn, ← integral_const_mul]
  refine setIntegral_congr_fun hK fun x hx => ?_
  rw [h.unitDens_eq (Ioo_subset_Icc_self (hKp hx)), h.unit_deriv (hKp hx), abs_mul,
    abs_of_pos (by positivity : 0 < span f p q^2), abs_of_pos (by positivity : 0 < 1/span f p q),
    smul_eq_mul, show span f p q * f x * (span f p q^2 * |deriv f x|) =
      span f p q^3 * (f x * |deriv f x|) by ring,
    Real.mul_rpow (by positivity) (mul_nonneg (h.dens.nonneg x) (abs_nonneg _)),
    ← Real.rpow_natCast, ← Real.rpow_mul hW.le, show ((3:ℕ):ℝ)*(2/3) = (2:ℕ) by norm_num,
    Real.rpow_natCast]
  field_simp

end scale

/-! ### The limit -/

/-- Next to K = [e₂,g₀] there are two intervals at each side with the shape that is needed. -/
structure Frame (F : ℝ → ℝ) (p q θ e₂ g₀ : ℝ) (e₀ r₁ e₁ r₂ r₃ g₁ r₄ g₂ : ℝ) : Prop where
  pos : 0 < θ
  left : p < e₀
  right : g₂ < q
  le : e₂ ≤ g₀
  a1 : Bent (fun x => -F x) θ e₀ r₁ e₁
  a2 : Bent (fun x => -F x) θ e₁ r₂ e₂
  a3 : Bent F θ g₀ r₃ g₁
  a4 : Bent F θ g₁ r₄ g₂
  low : θ < F e₀
  high : θ < 1 - F g₂

/-- A squeeze for two sequences that differ only by terms that tend to 0. -/
theorem squeeze_two {a b u v : ℕ → ℝ≥0∞} {l : ℝ≥0∞} (hl : l ≠ ⊤) (ha : Tendsto a atTop (𝓝 l))
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) (h1 : ∀ᶠ n in atTop, b n ≤ a n + u n)
    (h2 : ∀ᶠ n in atTop, a n ≤ b n + v n) : Tendsto b atTop (𝓝 l) := by
  have g1 : Tendsto (fun n => a n + u n) atTop (𝓝 l) := by simpa using ha.add hu
  have g2 : Tendsto (fun n => a n - v n) atTop (𝓝 l) := by
    simpa using ENNReal.Tendsto.sub ha hv (.inl hl)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' g2 g1 (h2.mono fun n h => tsub_le_iff_right.mpr h) h1

/-- P(sup |F_n - F| ≥ θ) is o(n^{-2/3}). -/
theorem rare_sup (hf : SquareDensity f) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n => scale n * lineSample f n {X | θ ≤ supErr f X}) atTop (𝓝 0) := by
  obtain ⟨C, hC, h1⟩ := sup_rare hf
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (C/θ^4*(1/n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C/θ^4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (.of_forall fun _ => zero_le)
    ?_
  filter_upwards [eventually_ge_atTop 2, cube_top.eventually_ge_atTop 1] with n hn hc
  refine (mul_le_mul_right (h1 n hn θ hθ) _).trans ?_
  rw [scale, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h3 : cube n^2 ≤ n := by
    rw [← cube_pow n]; exact pow_le_pow_right₀ hc (by norm_num)
  calc cube n^2*(C/θ^4*(1/n)^2) ≤ n*(C/θ^4*(1/n)^2) := by gcongr
    _ = _ := by field_simp

/-- **The limit on a part K**, if outside a rare event the string and the string of the moved sample
agree on K. The condition P restricts the left end of the string. -/
theorem inner_limit_of (h : Core f γ p q) (hB0 : 0 < B) (hB : ∀ x, f x ≤ B)
    (hp : PiecewiseMonotone (unitDens f p q)) {θ : ℝ} (hθ : 0 < θ) {K : Set ℝ} (hK : MeasurableSet K)
    (hKp : K ⊆ Ioo p q) (hε : Radius ε) {k : Bool} {P : ℝ → Prop}
    (hag : ∀ n : ℕ, 0 < n → ∀ e : ℝ, 1/n ≤ e → e ≤ θ/2 → ∀ (X : Fin n → ℝ) (l u : ℝ) (T : ℝ → ℝ),
      Within X l u → P l → Kind X e k l u T → supErr f X < θ/2 → Good (fun i => unitMap f p q (X i)) →
      ∀ B v, IsString (fun i => unitMap f p q (X i)) e B v → ∀ x ∈ K,
        T x = (cond k (tautHist (fun i => unitMap f p q (X i)) B v) (stepFn B v))
          ((x-lowEnd f p)/span f p q)/span f p q)
    {T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hT : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n,
      ∃ l u, Within X l u ∧ P l ∧ Kind X (ε n) k l u (T n X)) :
    Tendsto (fun n => scale n * ∫⁻ X, lineErr f (T n X) K ∂lineSample f n) atTop
      (𝓝 (ENNReal.ofReal (tautG * ∫ x in K, (f x * |deriv f x|)^(2/3:ℝ)))) := by
  have hf := h.dens
  have hg := h.unitDens_h1
  have hW := h.span_pos
  have hr := hε.rates
  set K' := unitPart f p q K
  have hK' := h.part_sub hKp
  have hKm' := h.part_meas hK
  -- the rule on [0,1]
  obtain ⟨S₁, H₁, m1, m2, hrule⟩ := TautString.exists_rule hε
  let T' : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ := fun n => cond k (H₁ n) (S₁ n)
  let Φ : (n : ℕ) → (Fin n → ℝ) → Fin n → ℝ := fun n X i => unitMap f p q (X i)
  have hΦ (n : ℕ) : Measurable (Φ n) :=
    Measurable.of_eval fun i => h.unitMap_measurable.comp (measurable_pi_apply i)
  have hμ (n : ℕ) : (lineSample f n).map (Φ n) = GeneralPilot.sampleLaw (unitDens f p q) n := by
    have e := transport_sample hf h.unitMap_measurable (φ := ext (unitDens f p q))
      (h.unitMap_law.trans hg.law_ext.symm) hg.dens n
    rw [hg.law_ext] at e
    exact e
  have hcut (n : ℕ) : lineSample (cut (unitDens f p q)) n = GeneralPilot.sampleLaw (unitDens f p q) n := by
    rw [lineSample, cut_law hg]; rfl
  have hhist : HistOf (unitDens f p q) ε ε S₁ H₁ := by
    filter_upwards [hrule] with n hn
    refine ⟨m1 n, m2 n, ?_⟩
    filter_upwards [good_ae hg n] with X hX
    obtain ⟨⟨B', v, h1⟩, h2⟩ := hn X hX
    obtain ⟨h3, h4⟩ := h2 B' v h1
    exact ⟨ε n, ⟨le_rfl, le_rfl⟩, B', v, h1, fun x => by rw [h3], fun x => by rw [h4]⟩
  have hTk : T' = S₁ ∨ T' = H₁ := by
    cases k
    · exact .inl rfl
    · exact .inr rfl
  -- the limit on [0,1]
  have L1 := part_lintegral hg hp hε hε hhist T' hTk hKm'
  rw [inter_eq_left.mpr hK', h.limit_scale hK hKp] at L1
  have L2 : Tendsto (fun n => scale n * ∫⁻ X, ENNReal.ofReal (1/span f p q) *
      lineErr (cut (unitDens f p q)) (T' n (Φ n X)) K' ∂lineSample f n) atTop
      (𝓝 (ENNReal.ofReal (tautG * ∫ x in K, (f x * |deriv f x|)^(2/3:ℝ)))) := by
    have e : ENNReal.ofReal (tautG * ∫ x in K, (f x * |deriv f x|)^(2/3:ℝ)) = ENNReal.ofReal (1/span f p q) *
        ENNReal.ofReal (tautG * (span f p q * ∫ x in K, (f x * |deriv f x|)^(2/3:ℝ))) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
    rw [e]
    refine (ENNReal.Tendsto.const_mul L1 (.inr ENNReal.ofReal_ne_top)).congr fun n => ?_
    have hm : Measurable fun V : Fin n → ℝ => ∫⁻ x in K',
        ENNReal.ofReal ((T' n V x - ext (unitDens f p q) x)^2) := by
      have : Measurable fun P : (Fin n → ℝ) × ℝ => T' n P.1 P.2 := by
        cases k
        · exact m1 n
        · exact m2 n
      have hc := hg.dens.cont.measurable
      exact Measurable.lintegral_prod_right' (f := fun P : (Fin n → ℝ) × ℝ =>
        ENNReal.ofReal ((T' n P.1 P.2 - ext (unitDens f p q) P.2)^2)) (by fun_prop)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hμ n, lintegral_map hm (hΦ n), scale]
    rw [mul_left_comm]
    congr 3; funext X
    exact setLIntegral_congr_fun hKm' fun x hx => by rw [cut_eq (hK' hx)]
  -- the rare event
  let W : (n : ℕ) → Set (Fin n → ℝ) := fun n => {X | θ/2 ≤ supErr f X}
  have hWm (n : ℕ) : MeasurableSet (W n) := measurableSet_le measurable_const (supErr_measurable hf n)
  have hWr := rare_sup hf (half_pos hθ)
  have hT' : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n, ∃ l u, Within X l u ∧ Kind X (ε n) k l u (T n X) :=
    hT.mono fun n h => h.mono fun X ⟨l, u, h1, _, h2⟩ => ⟨l, u, h1, h2⟩
  have L3 := crude_rare hf hB0 hB hr hT' (μ := fun n => lineSample f n) (Φ := fun n X => X)
    (fun n => measurable_id) (fun n => Measure.map_id) hWr
  obtain ⟨B₁, hB₁, hB₁'⟩ := cut_bdd hg
  have hbig := hr.big 1
  have hunit : ∀ᶠ n in atTop, ∀ᵐ V ∂lineSample (cut (unitDens f p q)) n,
      ∃ l u, Within V l u ∧ Kind V (ε n) k l u (T' n V) := by
    filter_upwards [hrule, hbig, eventually_gt_atTop 0] with n hn hn1 hn0
    have hn0' : (0:ℝ) < n := by exact_mod_cast hn0
    rw [hcut]
    filter_upwards [good_ae hg n] with V hV
    obtain ⟨⟨B', v, h1⟩, h2⟩ := hn V hV
    obtain ⟨h3, h4⟩ := h2 B' v h1
    obtain ⟨m, t, w, hD⟩ := (isStringOn_unit h1).drawn one_pos (fun i => Ioo_subset_Icc_self (hV.2 i))
      hV.1 hn0 (by rw [div_le_iff₀ hn0']; linarith)
    refine ⟨0, 1, fun i => Ioo_subset_Icc_self (hV.2 i), _, _, _, m, t, w, hD, ?_⟩
    cases k
    · exact h3.symm
    · exact h4.symm
  have L4 := crude_rare (cut_dens hg) hB₁ hB₁' hr hunit (μ := fun n => lineSample f n) (Φ := Φ) hΦ
    (fun n => (hμ n).trans (hcut n).symm) hWr
  have L5 : Tendsto (fun n => scale n * ∫⁻ X in W n, ENNReal.ofReal (1/span f p q) *
      lineErr (cut (unitDens f p q)) (T' n (Φ n X)) univ ∂lineSample f n) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1/span f p q)) L4
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
  -- outside the rare event the losses agree
  have agree : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n, X ∉ W n → lineErr f (T n X) K =
      ENNReal.ofReal (1/span f p q) * lineErr (cut (unitDens f p q)) (T' n (Φ n X)) K' := by
    filter_upwards [hT, hrule, hbig, eventually_gt_atTop 0, hr.pos,
      hr.zero.eventually_le_const (half_pos hθ)] with n k1 k2 k3 hn0 k4 k5
    have hn0' : (0:ℝ) < n := by exact_mod_cast hn0
    have hgood : ∀ᵐ X ∂lineSample f n, Good (Φ n X) := by
      have := good_ae hg n
      rw [← hμ n] at this
      exact ae_of_ae_map (hΦ n).aemeasurable this
    filter_upwards [k1, hgood] with X ⟨l, u, hw, hP, hKi⟩ hX hXW
    obtain ⟨⟨B', v, h1⟩, h2⟩ := k2 _ hX
    obtain ⟨h3, h4⟩ := h2 B' v h1
    refine h.loss_scale hK hKp fun x hx => ?_
    rw [hag n hn0 (ε n) (by rw [div_le_iff₀ hn0']; linarith) k5 X l u _ hw hP hKi (not_le.mp hXW) hX B' v
      h1 x hx]
    cases k
    · exact congrArg (fun φ : ℝ → ℝ => φ ((x-lowEnd f p)/span f p q)/span f p q) h3
    · exact congrArg (fun φ : ℝ → ℝ => φ ((x-lowEnd f p)/span f p q)/span f p q) h4
  have split {n : ℕ} {a b : (Fin n → ℝ) → ℝ≥0∞} (hab : ∀ᵐ X ∂lineSample f n, X ∉ W n → a X ≤ b X) :
      ∫⁻ X, a X ∂lineSample f n ≤ ∫⁻ X, b X ∂lineSample f n + ∫⁻ X in W n, a X ∂lineSample f n := by
    rw [← lintegral_add_compl a (hWm n), add_comm]
    refine add_le_add (le_trans ?_ (setLIntegral_le_lintegral (W n)ᶜ b)) le_rfl
    refine lintegral_mono_ae ((ae_restrict_iff' (hWm n).compl).mpr (hab.mono fun X h hX => h hX))
  refine squeeze_two ENNReal.ofReal_ne_top L2 L3 L5 (agree.mono fun n hn => ?_)
    (agree.mono fun n hn => ?_)
  · rw [← mul_add]
    refine mul_le_mul_right ((split (hn.mono fun X h hX => (h hX).le)).trans ?_) _
    exact add_le_add le_rfl (lintegral_mono fun X => lintegral_mono_set (subset_univ _))
  · rw [← mul_add]
    refine mul_le_mul_right ((split (hn.mono fun X h hX => (h hX).ge)).trans ?_) _
    exact add_le_add le_rfl (lintegral_mono fun X => mul_le_mul_right
      (lintegral_mono_set (subset_univ _)) _)

/-- **The limit on a compact part of the line.** -/
theorem inner_limit (h : Core f γ p q) (hB0 : 0 < B) (hB : ∀ x, f x ≤ B)
    (hp : PiecewiseMonotone (unitDens f p q)) {θ e₂ g₀ e₀ r₁ e₁ r₂ r₃ g₁ r₄ g₂ : ℝ}
    (hF : Frame (lineCDF f) p q θ e₂ g₀ e₀ r₁ e₁ r₂ r₃ g₁ r₄ g₂) (hε : Radius ε) {k : Bool}
    {T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hT : ∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n,
      ∃ l u, Within X l u ∧ Kind X (ε n) k l u (T n X)) :
    Tendsto (fun n => scale n * ∫⁻ X, lineErr f (T n X) (Icc e₂ g₀) ∂lineSample f n) atTop
      (𝓝 (ENNReal.ofReal (tautG * ∫ x in Icc e₂ g₀, (f x * |deriv f x|)^(2/3:ℝ)))) := by
  have hf := h.dens
  have o1 := hF.a1.1.trans hF.a1.2.1
  have o2 := hF.a2.1.trans hF.a2.2.1
  have o3 := hF.a3.1.trans hF.a3.2.1
  have o4 := hF.a4.1.trans hF.a4.2.1
  refine inner_limit_of h hB0 hB hp hF.pos measurableSet_Icc
    (fun x hx => ⟨by linarith [hx.1, hF.left], by linarith [hx.2, hF.right]⟩) hε (P := fun _ => True)
    ?_ (hT.mono fun n h => h.mono fun X ⟨l, u, h1, h2⟩ => ⟨l, u, h1, trivial, h2⟩)
  intro n hn e he he' X l u T hw _ ⟨s, H, S, m, t, w, hD, hTX⟩ hsup hX B' v h1 x hx
  obtain ⟨L', U', S', m', t', w', hD', -, hLU⟩ := unit_drawn h h1 hX hn he
  obtain ⟨hl, hu⟩ := ends_near hf hw (p := e₀) (q := g₂) (by linarith [hF.low, hF.pos])
    (by linarith [hF.high, hF.pos])
  have hends := h.ends
  have key := couple (F := lineCDF f) (θ := θ) hD hD' (a := p) (a' := q)
    (fun x hx => (hLU x hx).1.symm) (fun x hx => (hLU x hx).2.symm) hF.left hF.right hF.le hl
    (by linarith [hF.left]) hu (by linarith [hF.right])
    (fun x hx => (path_near hf hD ⟨hl.trans hx.1, hx.2.trans hu⟩ rfl rfl).trans (by linarith))
    (fun x hx => (path_near hf hD' ⟨by linarith [hx.1, hF.left], by linarith [hx.2, hF.right]⟩
      (hLU x ⟨hF.left.trans_le hx.1, hx.2.trans_lt hF.right⟩).1
      (hLU x ⟨hF.left.trans_le hx.1, hx.2.trans_lt hF.right⟩).2).trans (by linarith))
    hF.a1 hF.a2 hF.a3 hF.a4 hx
  rw [hTX]
  cases k
  · exact key.1
  · exact key.2

end OracleCount.StringLine
