module

public import KernelCv.Bias
public import KernelCv.Rate
public import LineRisk.Embed

/-! # The cross-validated pilot on the line

`line_cv_pilot`: for every density in H¹(ℝ) the kernel estimate with cross-validated width has risk
o(n^{-2/3}). No moment and no smoothness beyond H¹. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelCv
open GeneralPilot LineRisk

variable {k f : ℝ → ℝ} {b : ℝ}

/-! ### The kernels -/

theorem scaled_joint (hk : SymKernel k) (b : ℝ) : Measurable (Function.uncurry (scaled k b)) :=
  (hk.meas.comp ((measurable_fst.sub measurable_snd).div_const b)).div_const b

theorem scaled_nonneg (hk : SymKernel k) (hb : 0 < b) (x t : ℝ) : 0 ≤ scaled k b x t :=
  div_nonneg (hk.nonneg _) hb.le

theorem scaled_symm (hk : SymKernel k) (b x t : ℝ) : scaled k b x t = scaled k b t x := by
  rw [scaled, ← hk.even, scaled]
  congr 2; ring

/-- Integrals of functions of (x-t)/b. -/
theorem integral_scaled (g : ℝ → ℝ) (hb : 0 < b) (t : ℝ) :
    ∫ x, g ((x - t) / b) = b * ∫ u, g u := by
  rw [integral_sub_right_eq_self (fun x => g (x / b)), Measure.integral_comp_div, abs_of_pos hb,
    smul_eq_mul]

theorem integrable_scaled {g : ℝ → ℝ} (hg : Integrable g) (hb : 0 < b) (t : ℝ) :
    Integrable fun x => g ((x - t) / b) :=
  (hg.comp_div hb.ne').comp_sub_right t

theorem scaled_integrable (hk : SymKernel k) (hb : 0 < b) (t : ℝ) :
    Integrable fun x => scaled k b x t := (integrable_scaled hk.integrable hb t).div_const b

theorem scaled_col (hk : SymKernel k) (hb : 0 < b) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (scaled k b x t) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (scaled_integrable hk hb t)
    (ae_of_all _ fun x => scaled_nonneg hk hb x t)]
  simp only [scaled]
  rw [integral_div, integral_scaled k hb, hk.mass, mul_one, div_self hb.ne', ENNReal.ofReal_one]

theorem scaled_row (hk : SymKernel k) (hb : 0 < b) (x : ℝ) :
    ∫⁻ t, ENNReal.ofReal (scaled k b x t) = 1 := by
  simp only [scaled_symm hk b x]
  exact scaled_col hk hb x

theorem scaled_sq_int (hk : SymKernel k) (hb : 0 < b) (t : ℝ) :
    Integrable fun x => scaled k b x t ^ 2 := by
  simp only [scaled, div_pow]
  exact (integrable_scaled hk.sq hb t).div_const _

theorem scaled_memLp (hk : SymKernel k) (hb : 0 < b) (t : ℝ) :
    MemLp (fun x => scaled k b x t) 2 volume :=
  (memLp_two_iff_integrable_sq ((scaled_joint hk b).comp
    measurable_prodMk_right).aestronglyMeasurable).mpr (scaled_sq_int hk hb t)

theorem scaled_sq (k : ℝ → ℝ) (hb : 0 < b) (t : ℝ) :
    ∫ x, scaled k b x t ^ 2 = (∫ u, k u ^ 2) / b := by
  simp only [scaled, div_pow]
  rw [integral_div, integral_scaled (fun u => k u ^ 2) hb]
  field_simp

/-! ### Densities on the line -/

theorem lineH1_pair (h : LineH1 f) : SlopePair f (deriv f) :=
  ⟨h.density.memLp, measurable_deriv f,
    (memLp_two_iff_integrable_sq (measurable_deriv f).aestronglyMeasurable).mpr h.deriv_sq,
    fun x y => lineH1_ftc h x y⟩

/-- The setting of the selection theorem on the line. -/
theorem line_setup (hk : SymKernel k) (h : LineH1 f) : ∃ F, ∀ b, 0 < b →
    KerSetup volume (tailLaw f) f F 1 ((∫ u, k u ^ 2) / b) (scaled k b) :=
  ⟨_, fun b hb => KerSetup.of_schur (lineH1_cont h).measurable h.density.nonneg
    (fun x => (le_abs_self _).trans ((lineH1_pair h).bound x)) h.density.memLp rfl
    (scaled_joint hk b) (scaled_nonneg hk hb) (fun x => (scaled_row hk hb x).le)
    (fun t => (scaled_col hk hb t).le) (scaled_memLp hk hb) fun t => (scaled_sq k hb t).le⟩

/-- An upper bound for the integral from one for the lower integral. -/
theorem integral_le_of_lintegral {μ : Measure ℝ} {g : ℝ → ℝ} {c : ℝ} (hg : AEStronglyMeasurable g μ)
    (h0 : ∀ x, 0 ≤ g x) (hc : 0 ≤ c) (h : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal c) :
    ∫ x, g x ∂μ ≤ c := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hg]
  exact ENNReal.toReal_le_of_le_ofReal hc h

theorem linPilot_memLp {μ : Measure ℝ} {K : ℝ → ℝ → ℝ} (h : ∀ t, MemLp (fun x => K x t) 2 μ)
    {n : ℕ} (X : Fin n → ℝ) : MemLp (linPilot K X) 2 μ := by
  have := (memLp_finsetSum Finset.univ fun i _ => h (X i)).mul_const (n:ℝ)⁻¹
  exact this

/-- **(A) The pilot on the line.** For every density in H¹(ℝ) the kernel estimate with a width
chosen by least-squares cross-validation on the same sample has risk o(n^{-2/3}). -/
theorem line_cv_pilot (hk : SymKernel k) (h : LineH1 f)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (levels n)} (hs : ∀ n, CvSelect volume (scaled k) n (s n)) :
    LinePilotRisk f fun n => cvPilot (scaled k) n (s n) := by
  have := h.density.prob
  obtain ⟨F, hF⟩ := line_setup hk h
  obtain ⟨ρ, h0, h1, h2⟩ := bias_small hk (lineH1_pair h)
  have hb (b : ℝ) (hb : 0 < b) :
      ∫ x, (cen (tailLaw f) (scaled k b) x - f x) ^ 2 ≤ b ^ 2 * ρ b := by
    refine integral_le_of_lintegral ((((hF b hb).cen_meas.sub
      (lineH1_cont h).measurable).pow_const 2).aestronglyMeasurable) (fun _ => sq_nonneg _)
      (mul_nonneg (sq_nonneg b) (h0 b)) ?_
    simp only [cen, (hF b hb).integral_law]
    exact h2 b hb
  obtain ⟨h3, h4⟩ := cv_rate (integral_nonneg fun _ => sq_nonneg _) hF h0 h1 hb hs
  exact ⟨fun n X => linPilot_memLp (scaled_memLp hk (width_pos _)) X,
    (eventually_ge_atTop 2).mono h3, h4⟩

end OracleCount.KernelCv
