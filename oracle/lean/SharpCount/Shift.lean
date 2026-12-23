module

public import SharpCount.Osc

/-! # Shifts of finitely many increments

`shift θ e g` adds θ to the increments with index in the finite set e. `shift_integral`: the law of
the shifted increments has density `dens θ e` with respect to `gaussLaw`. `dens_second` bounds the
second moment of the density minus one. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

/-- Add θ to the increments in e. -/
def shift (θ : ℝ) (e : Finset ℕ) (g : ℕ → ℝ) (l : ℕ) : ℝ := g l + if l ∈ e then θ else 0

/-- Density of the shifted law. -/
def dens (θ : ℝ) (e : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  Real.exp (θ * ∑ l ∈ e, g l - e.card * θ^2/2)

theorem shift_measurable (θ : ℝ) (e : Finset ℕ) : Measurable (shift θ e) := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold shift; fun_prop

theorem dens_measurable (θ : ℝ) (e : Finset ℕ) : Measurable (dens θ e) := by
  unfold dens; fun_prop

theorem dens_pos (θ : ℝ) (e : Finset ℕ) (g : ℕ → ℝ) : 0 < dens θ e g := Real.exp_pos _

/-- One normal variable. -/
theorem gauss_shift_one (θ : ℝ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ (x+θ) ∂gaussianReal 0 1 =
      ∫⁻ x, φ x * ENNReal.ofReal (Real.exp (θ*x - θ^2/2)) ∂gaussianReal 0 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop),
    ← lintegral_sub_right_eq_self _ θ]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, sub_add_cancel]
  rw [mul_comm (φ x), ← mul_assoc]
  congr 1
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, mul_assoc _ (Real.exp _), ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one]
  ring

theorem update_measurable (l : ℕ) :
    Measurable fun p : ℝ × (ℕ → ℝ) => Function.update p.2 l p.1 := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i = l
  · subst h; simpa using measurable_fst
  · simp only [Function.update_of_ne h]; fun_prop

/-- Resampling one coordinate does not change the law. -/
theorem gauss_update (l : ℕ) : ((gaussianReal 0 1).prod gaussLaw).map
    (fun p : ℝ × (ℕ → ℝ) => Function.update p.2 l p.1) = gaussLaw := by
  classical
  have hm := update_measurable l
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hms : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i hi => ht i hi
  rw [Measure.map_apply hm hms]
  by_cases hl : l ∈ s
  · have e : (fun p : ℝ × (ℕ → ℝ) => Function.update p.2 l p.1) ⁻¹' Set.pi (s : Set ℕ) t =
        t l ×ˢ Set.pi ((s.erase l : Finset ℕ) : Set ℕ) t := by
      ext ⟨x, g⟩
      simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨by simpa using h l hl, fun i hi => ?_⟩
        simpa [Function.update_of_ne hi.1] using h i hi.2
      · rintro ⟨h1, h2⟩ i hi
        by_cases h : i = l
        · subst h; simpa using h1
        · simpa [Function.update_of_ne h] using h2 i ⟨h, hi⟩
    rw [e, Measure.prod_prod, gaussLaw, Measure.infinitePi_pi _ fun i hi =>
      ht i (Finset.mem_of_mem_erase hi), Finset.mul_prod_erase s (fun i => gaussianReal 0 1 (t i))
        hl]
  · have e : (fun p : ℝ × (ℕ → ℝ) => Function.update p.2 l p.1) ⁻¹' Set.pi (s : Set ℕ) t =
        univ ×ˢ Set.pi (s : Set ℕ) t := by
      ext ⟨x, g⟩
      simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, mem_univ, true_and]
      refine forall₂_congr fun i hi => ?_
      have : i ≠ l := fun h => hl (h ▸ Finset.mem_coe.1 hi)
      rw [Function.update_of_ne this]
    rw [e, Measure.prod_prod, measure_univ, one_mul, gaussLaw, Measure.infinitePi_pi _ ht]

theorem lintegral_update (l : ℕ) {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F g ∂gaussLaw =
      ∫⁻ g, ∫⁻ x, F (Function.update g l x) ∂gaussianReal 0 1 ∂gaussLaw := by
  classical
  have hm := update_measurable l
  conv_lhs => rw [← gauss_update l]
  rw [lintegral_map hF hm]
  exact lintegral_prod_symm' (fun p => F (Function.update p.2 l p.1)) (hF.comp hm)

theorem lintegral_shift (θ : ℝ) (e : Finset ℕ) {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F (shift θ e g) ∂gaussLaw = ∫⁻ g, F g * ENNReal.ofReal (dens θ e g) ∂gaussLaw := by
  classical
  induction e using Finset.induction_on generalizing F with
  | empty =>
    have (g : ℕ → ℝ) : shift θ ∅ g = g := by ext; simp [shift]
    simp [this, dens]
  | insert l e hl ih =>
    have h1 (g : ℕ → ℝ) : shift θ (insert l e) g = shift θ {l} (shift θ e g) := by
      ext i
      unfold shift
      by_cases h : i = l
      · subst h; simp [hl]
      · simp [h]
    have h2 (g : ℕ → ℝ) (x : ℝ) : shift θ {l} (Function.update g l x) =
        Function.update g l (x+θ) := by
      ext i
      unfold shift
      by_cases h : i = l
      · subst h; simp
      · simp [h]
    -- shift one coordinate
    have h3 {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) : ∫⁻ g, F (shift θ {l} g) ∂gaussLaw =
        ∫⁻ g, F g * ENNReal.ofReal (Real.exp (θ*g l - θ^2/2)) ∂gaussLaw := by
      rw [lintegral_update l (F := fun g => F (shift θ {l} g)) (hF.comp (shift_measurable θ {l})),
        lintegral_update l (F := fun g => F g * ENNReal.ofReal (Real.exp (θ*g l - θ^2/2)))
          (hF.mul (by fun_prop))]
      refine lintegral_congr fun g => ?_
      simp only [h2, Function.update_self]
      exact gauss_shift_one θ (φ := fun x => F (Function.update g l x))
        (hF.comp (measurable_update g))
    simp only [h1]
    rw [ih (F := fun g => F (shift θ {l} g)) (hF.comp (shift_measurable θ _))]
    have h4 (g : ℕ → ℝ) : dens θ e (shift θ {l} g) = dens θ e g := by
      unfold dens
      rw [Finset.sum_congr rfl fun i hi => ?_]
      have : i ≠ l := fun h => hl (h ▸ hi)
      simp [shift, this]
    have h5 := h3 (F := fun g => F g * ENNReal.ofReal (dens θ e g))
      (hF.mul (dens_measurable θ e).ennreal_ofReal)
    simp only [h4] at h5
    rw [h5]
    refine lintegral_congr fun g => ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (dens_pos _ _ _).le]
    congr 2
    unfold dens
    rw [← Real.exp_add, Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
    congr 1; push_cast; ring

/-! ### Moments of the density -/

theorem lintegral_dens (θ : ℝ) (e : Finset ℕ) :
    ∫⁻ g, ENNReal.ofReal (dens θ e g) ∂gaussLaw = 1 := by
  have h := lintegral_shift θ e (F := fun _ => 1) measurable_const
  simpa using h.symm

theorem dens_integrable (θ : ℝ) (e : Finset ℕ) : Integrable (dens θ e) gaussLaw := by
  refine ⟨(dens_measurable θ e).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => (dens_pos θ e g).le), lintegral_dens]
  exact ENNReal.one_lt_top

theorem dens_mean (θ : ℝ) (e : Finset ℕ) : ∫ g, dens θ e g ∂gaussLaw = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun g => (dens_pos θ e g).le)
    (dens_measurable θ e).aestronglyMeasurable, lintegral_dens, ENNReal.toReal_one]

theorem dens_sq (θ : ℝ) (e : Finset ℕ) (g : ℕ → ℝ) :
    dens θ e g ^ 2 = Real.exp (e.card*θ^2) * dens (2*θ) e g := by
  unfold dens
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1; push_cast; ring

theorem dens_second (θ : ℝ) (e : Finset ℕ) (h : e.card*θ^2 ≤ 1) :
    Integrable (fun g => (1 - dens θ e g)^2) gaussLaw ∧
      ∫ g, (1 - dens θ e g)^2 ∂gaussLaw ≤ 2*(e.card*θ^2) := by
  have h1 := dens_integrable θ e
  have h2 := (dens_integrable (2*θ) e).const_mul (Real.exp (e.card*θ^2))
  have h3 : (fun g => (1 - dens θ e g)^2) = fun g =>
      (1 - 2*dens θ e g) + Real.exp (e.card*θ^2) * dens (2*θ) e g := by
    ext g; rw [← dens_sq]; ring
  have h4 : Integrable (fun g => 1 - 2*dens θ e g) gaussLaw :=
    (integrable_const 1).sub (h1.const_mul 2)
  rw [h3]
  refine ⟨h4.add h2, ?_⟩
  rw [integral_add h4 h2, integral_sub (integrable_const 1) (h1.const_mul 2), integral_const_mul,
    integral_const_mul, dens_mean, dens_mean]
  have h5 : 0 ≤ e.card*θ^2 := by positivity
  have h6 := Real.abs_exp_sub_one_le (x := e.card*θ^2) (by rwa [abs_of_nonneg h5])
  rw [abs_of_nonneg h5] at h6
  simp only [integral_const, probReal_univ, smul_eq_mul]
  linarith [(abs_le.1 h6).2]

/-! ### Integrals -/

/-- **The shift formula.** -/
theorem shift_integral (θ : ℝ) (e : Finset ℕ) {F : (ℕ → ℝ) → ℝ} (hF : Measurable F) :
    ∫ g, F (shift θ e g) ∂gaussLaw = ∫ g, F g * dens θ e g ∂gaussLaw ∧
      (Integrable (fun g => F g * dens θ e g) gaussLaw →
        Integrable (fun g => F (shift θ e g)) gaussLaw) := by
  have hm := shift_measurable θ e
  have hl : gaussLaw.map (shift θ e) = gaussLaw.withDensity fun g =>
      ENNReal.ofReal (dens θ e g) := by
    ext s hs
    rw [Measure.map_apply hm hs, withDensity_apply _ hs, ← lintegral_indicator_one (hm hs),
      ← lintegral_indicator hs]
    have h := lintegral_shift θ e (F := s.indicator 1) (measurable_one.indicator hs)
    refine Eq.trans (lintegral_congr fun g => rfl) (h.trans (lintegral_congr fun g => ?_))
    by_cases hg : g ∈ s <;> simp [hg]
  have hd := (dens_measurable θ e).ennreal_ofReal
  have hf : ∀ᵐ g ∂gaussLaw, ENNReal.ofReal (dens θ e g) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he (g : ℕ → ℝ) : (ENNReal.ofReal (dens θ e g)).toReal • F g = F g * dens θ e g := by
    rw [ENNReal.toReal_ofReal (dens_pos θ e g).le, smul_eq_mul, mul_comm]
  constructor
  · rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable, hl,
      integral_withDensity_eq_integral_toReal_smul hd hf]
    simp only [he]
  · intro hi
    have h1 : Integrable F (gaussLaw.map (shift θ e)) := by
      rw [hl, integrable_withDensity_iff_integrable_smul' hd hf]
      simpa only [he] using hi
    exact h1.comp_measurable hm

/-- A square integrable functional changes little in the mean under a small shift. -/
theorem shift_diff (θ : ℝ) (e : Finset ℕ) (h : e.card*θ^2 ≤ 1) {F : (ℕ → ℝ) → ℝ}
    (hF : Measurable F) (h2 : Integrable (fun g => F g ^ 2) gaussLaw) :
    Integrable (fun g => F g - F (shift θ e g)) gaussLaw ∧
      ∫ g, (F g - F (shift θ e g)) ∂gaussLaw ≤
        (∫ g, F g ^ 2 ∂gaussLaw)/2 + e.card*θ^2 := by
  obtain ⟨h3, h4⟩ := dens_second θ e h
  have hd := dens_measurable θ e
  have h5 : Integrable (fun g => F g * (1 - dens θ e g)) gaussLaw := by
    refine (h2.add h3).mono' (by fun_prop) (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, abs_mul]
    nlinarith [sq_abs (F g), sq_abs (1 - dens θ e g), sq_nonneg (|F g| - |1 - dens θ e g|)]
  have h6 : Integrable F gaussLaw := by
    refine (h2.add (integrable_const 1)).mono' hF.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_abs (F g), sq_nonneg (|F g| - 1)]
  have h7 : Integrable (fun g => F g * dens θ e g) gaussLaw := by
    refine (h6.sub h5).congr (ae_of_all _ fun g => ?_)
    simp only [Pi.sub_apply]; ring
  obtain ⟨h8, h9⟩ := shift_integral θ e hF
  refine ⟨h6.sub (h9 h7), ?_⟩
  rw [integral_sub h6 (h9 h7), h8, ← integral_sub h6 h7]
  calc _ ≤ ∫ g, (F g ^ 2/2 + (1 - dens θ e g)^2/2) ∂gaussLaw := by
        refine integral_mono (h6.sub h7) ((h2.div_const 2).add (h3.div_const 2)) fun g => ?_
        change F g - F g * dens θ e g ≤ F g ^ 2/2 + (1 - dens θ e g)^2/2
        nlinarith [sq_nonneg (F g - (1 - dens θ e g))]
    _ ≤ _ := by
        rw [integral_add (h2.div_const 2) (h3.div_const 2), integral_div, integral_div]
        linarith

end OracleCount.SharpCount.Mesh
