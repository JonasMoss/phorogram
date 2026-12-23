module

public import KernelPilot.Rule
public import Mathlib.Analysis.Fourier.LpSpace

/-! # The Sobolev class H^{1+a}(ℝ) lies in the modulus class -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology FourierTransform SchwartzMap
noncomputable section
@[expose] public section
namespace OracleCount

/-- Complex-valued square integrable functions on the line. -/
abbrev L2C : Type := Lp (α := ℝ) ℂ 2 volume

/-- The phase e^{2πi h ξ}. -/
def shiftPhase (h ξ : ℝ) : ℂ := (Real.fourierChar (h * ξ) : ℂ)

theorem phase_norm (h ξ : ℝ) : ‖shiftPhase h ξ‖ = 1 := Circle.norm_coe _

theorem phase_continuous (h : ℝ) : Continuous (shiftPhase h) := by
  unfold shiftPhase
  exact continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (continuous_const.mul continuous_id))

theorem phase_memLp (h : ℝ) (v : L2C) : MemLp (fun ξ => shiftPhase h ξ * v ξ) 2 volume := by
  refine (Lp.memLp v).of_le ((phase_continuous h).aestronglyMeasurable.mul
    (Lp.memLp v).aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, phase_norm, one_mul]

/-- Multiplication by the phase on L². -/
def phaseMul (h : ℝ) (v : L2C) : L2C := (phase_memLp h v).toLp _

theorem phaseMul_isometry (h : ℝ) : Isometry (phaseMul h) := by
  refine Isometry.of_dist_eq fun v w => ?_
  rw [Lp.dist_def, Lp.dist_def]
  congr 1
  refine eLpNorm_congr_norm_ae ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
    ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [(phase_memLp h v).coeFn_toLp, (phase_memLp h w).coeFn_toLp] with ξ h1 h2
  change ‖(phase_memLp h v).toLp _ ξ - (phase_memLp h w).toLp _ ξ‖ = ‖v ξ - w ξ‖
  rw [h1, h2, ← mul_sub, norm_mul, phase_norm, one_mul]

/-- Translation x ↦ x + h on L². -/
def shift (h : ℝ) (v : L2C) : L2C :=
  Lp.compMeasurePreserving (fun x => x + h) (measurePreserving_add_right volume h) v

/-- **Translation becomes a phase**, 𝓕(u(·+h))(ξ) = e^{2πihξ} 𝓕u(ξ) for u in L². -/
theorem fourier_shift (h : ℝ) (u : L2C) : 𝓕 (shift h u) = phaseMul h (𝓕 u) := by
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top
  refine DenseRange.induction_on (p := fun u : L2C => 𝓕 (shift h u) = phaseMul h (𝓕 u)) hdense u
    ?_ fun φ => ?_
  · have h1 : Continuous fun u : L2C => (𝓕 u : L2C) :=
      (Lp.fourierTransformₗᵢ ℝ ℂ).continuous
    have h2 : Continuous (shift h) :=
      (Lp.isometry_compMeasurePreserving (measurePreserving_add_right volume h)).continuous
    exact isClosed_eq (h1.comp h2) ((phaseMul_isometry h).continuous.comp h1)
  · change 𝓕 (shift h (φ.toLp 2)) = phaseMul h (𝓕 (φ.toLp 2))
    let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ (-h) φ
    have h1 : shift h (φ.toLp 2) = ψ.toLp 2 := by
      refine Lp.ext ?_
      have e1 := Lp.coeFn_compMeasurePreserving (φ.toLp 2 : L2C) (measurePreserving_add_right volume h)
      have e2 := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp two_ne_zero volume)
      filter_upwards [e1, e2, ψ.coeFn_toLp two_ne_zero volume] with x h1 h2 h3
      refine (h1.trans h2).trans (Eq.trans ?_ h3.symm)
      change φ (x + h) = φ (x - -h)
      rw [sub_neg_eq_add]
    rw [h1, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    refine Lp.ext ?_
    filter_upwards [(𝓕 ψ).coeFn_toLp two_ne_zero volume, (𝓕 φ).coeFn_toLp two_ne_zero volume,
      (phase_memLp h ((𝓕 φ).toLp 2)).coeFn_toLp] with ξ h1 h2 h3
    refine h1.trans (Eq.trans ?_ h3.symm)
    rw [h2, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    have h4 := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume (φ : ℝ → ℂ) h) ξ
    have h5 : (ψ : ℝ → ℂ) = (φ : ℝ → ℂ) ∘ fun v => v + h := by
      funext x
      change φ (x - -h) = φ (x + h)
      rw [sub_neg_eq_add]
    rw [h5, Real.fourier_real_eq, Real.fourier_real_eq]
    exact h4

theorem L2C.norm_sq (v : L2C) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, L2.inner_def, ← integral_re (L2.integrable_inner v v)]
  exact integral_congr_ae (ae_of_all _ fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (v x))

/-- |e^{iθ} - 1| ≤ 2^{1-a} |θ|^a, by interpolation between the bounds 2 and |θ|. -/
theorem phase_sub_one {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (h ξ : ℝ) :
    ‖shiftPhase h ξ - 1‖ ^ 2 ≤ 4 ^ (1 - a) * (2 * Real.pi) ^ (2 * a) * |h| ^ (2 * a) * |ξ| ^ (2 * a) := by
  have e1 : ‖shiftPhase h ξ - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [phase_norm, norm_one]; norm_num)
  have e2 : ‖shiftPhase h ξ - 1‖ ≤ 2 * Real.pi * |h| * |ξ| := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (h * ξ))
    rw [shiftPhase, Real.fourierChar_apply, mul_comm _ Complex.I]
    refine this.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos, abs_mul]; ring
  have h0 := norm_nonneg (shiftPhase h ξ - 1)
  set m := ‖shiftPhase h ξ - 1‖
  have e3 : m ^ 2 = (m ^ 2) ^ (1 - a) * (m ^ 2) ^ a := by
    rw [← Real.rpow_add_of_nonneg (by positivity) (by linarith) ha, sub_add_cancel, Real.rpow_one]
  have e4 : (m ^ 2) ^ (1 - a) ≤ 4 ^ (1 - a) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
  have e5 : (m ^ 2) ^ a ≤ (2 * Real.pi) ^ (2 * a) * |h| ^ (2 * a) * |ξ| ^ (2 * a) := by
    have hpi := Real.two_pi_pos
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_mul (by positivity), Real.rpow_two]
    exact Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ h0 e2 2) ha
  rw [e3]
  calc _ ≤ 4 ^ (1 - a) * ((2 * Real.pi) ^ (2 * a) * |h| ^ (2 * a) * |ξ| ^ (2 * a)) := by gcongr
    _ = _ := by ring

/-- **The L² modulus through the Fourier transform.** -/
theorem shift_sub_sq {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (h : ℝ) (u : L2C)
    (hu : Integrable fun ξ => |ξ| ^ (2 * a) * ‖(𝓕 u : L2C) ξ‖ ^ 2) :
    ‖shift h u - u‖ ^ 2 ≤ 4 ^ (1 - a) * (2 * Real.pi) ^ (2 * a) * |h| ^ (2 * a) *
      ∫ ξ, |ξ| ^ (2 * a) * ‖(𝓕 u : L2C) ξ‖ ^ 2 := by
  have h1 : ‖shift h u - u‖ = ‖phaseMul h (𝓕 u) - 𝓕 u‖ := by
    rw [← fourier_shift, ← Lp.norm_fourier_eq (shift h u - u)]
    congr 1
    exact (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub _ _
  rw [h1, L2C.norm_sq, ← integral_const_mul]
  refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow two_ne_zero) (hu.const_mul _) ?_
  filter_upwards [Lp.coeFn_sub (phaseMul h (𝓕 u)) (𝓕 u), (phase_memLp h (𝓕 u)).coeFn_toLp] with ξ h2 h3
  rw [h2, Pi.sub_apply, phaseMul, h3, ← sub_one_mul, norm_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (phase_sub_one ha ha1 h ξ) (by positivity)

/-- A real square integrable function as an element of complex L². -/
def toL2C {g : ℝ → ℝ} (hg : MemLp g 2 volume) : L2C := hg.ofReal.toLp fun x => (g x : ℂ)

theorem shift_toL2C {g : ℝ → ℝ} (hg : MemLp g 2 volume) (h : ℝ) :
    ∫ x, (g (x + h) - g x) ^ 2 = ‖shift h (toL2C hg) - toL2C hg‖ ^ 2 := by
  rw [L2C.norm_sq]
  refine integral_congr_ae ?_
  have e0 : (toL2C hg : ℝ → ℂ) =ᵐ[volume] fun x => (g x : ℂ) := MemLp.coeFn_toLp _
  have e1 := Lp.coeFn_compMeasurePreserving (toL2C hg) (measurePreserving_add_right volume h)
  have e2 := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae_eq_comp e0
  filter_upwards [Lp.coeFn_sub (shift h (toL2C hg)) (toL2C hg), e0, e1, e2] with x h1 h2 h3 h4
  have h5 : shift h (toL2C hg) x = (g (x + h) : ℂ) := h3.trans h4
  have h6 : toL2C hg x = (g x : ℂ) := h2
  rw [h1, Pi.sub_apply, h5, h6, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The Sobolev class of order 1 + a.** f is the integral of a square integrable function f', which
is then its weak derivative, and ∫ |ξ|^{2a} |𝓕f'(ξ)|² dξ is finite. Here 𝓕 is the Fourier transform on
L²(ℝ) of mathlib, the extension of 𝓕u(ξ) = ∫ e^{-2πixξ} u(x) dx by Plancherel.

This is the usual H^{1+a}(ℝ) for square integrable f. Such an f has a weak derivative in L² exactly if
it agrees almost everywhere with an integral of an L² function, and then 𝓕f'(ξ) = 2πiξ 𝓕f(ξ). So the
last condition says ∫ |ξ|^{2+2a} |𝓕f|² < ∞, and with f in L² this is ∫ (1+|ξ|²)^{1+a} |𝓕f|² < ∞. The
condition is stated for f' since only f' enters the proof. These remarks are not formalized. -/
structure SobolevClass (f f' : ℝ → ℝ) (a : ℝ) : Prop where
  sq : MemLp f' 2 volume
  ftc : ∀ x y, f y - f x = ∫ t in x..y, f' t
  finite : Integrable fun ξ => |ξ| ^ (2 * a) * ‖(𝓕 (toL2C sq) : L2C) ξ‖ ^ 2

/-- The explicit constant A = (4^{1-a} (2π)^{2a} ∫ |ξ|^{2a} |𝓕g|²)^{1/2}. -/
def sobolevConst {g : ℝ → ℝ} (hg : MemLp g 2 volume) (a : ℝ) : ℝ :=
  √(4 ^ (1 - a) * (2 * Real.pi) ^ (2 * a) * ∫ ξ, |ξ| ^ (2 * a) * ‖(𝓕 (toL2C hg) : L2C) ξ‖ ^ 2)

/-- ‖f'(·+h) - f'‖₂ ≤ A |h|^a. -/
theorem SobolevClass.modulus {f f' : ℝ → ℝ} {a : ℝ} (hs : SobolevClass f f' a) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (h : ℝ) :
    ∫ x, (f' (x + h) - f' x) ^ 2 ≤ (sobolevConst hs.sq a * |h| ^ a) ^ 2 := by
  have h0 : 0 ≤ ∫ ξ, |ξ| ^ (2 * a) * ‖(𝓕 (toL2C hs.sq) : L2C) ξ‖ ^ 2 :=
    integral_nonneg fun ξ => by positivity
  have hpi := Real.two_pi_pos
  rw [shift_toL2C hs.sq, mul_pow, sobolevConst, Real.sq_sqrt (by positivity)]
  refine (shift_sub_sq ha ha1 h _ hs.finite).trans_eq ?_
  rw [← Real.rpow_two (|h| ^ a), ← Real.rpow_mul (abs_nonneg h), mul_comm a 2]
  ring

/-- **H^{1+a} lies in the modulus class**, after replacing f' by a measurable version of itself. -/
theorem SobolevClass.modulusClass {f f' : ℝ → ℝ} {a : ℝ} (hs : SobolevClass f f' a) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) :
    ModulusClass f (hs.sq.aestronglyMeasurable.mk f') (sobolevConst hs.sq a) a := by
  have he := hs.sq.aestronglyMeasurable.ae_eq_mk
  refine ⟨hs.sq.aestronglyMeasurable.stronglyMeasurable_mk.measurable, hs.sq.ae_eq he,
    fun x y => ?_, fun h => ?_⟩
  · rw [hs.ftc]
    exact intervalIntegral.integral_congr_ae (he.mono fun t ht _ => ht)
  · refine (integral_congr_ae ?_).trans_le (hs.modulus ha ha1 h)
    have h2 := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae_eq_comp he
    filter_upwards [he, h2] with x h3 h4
    have h4 : f' (x + h) = hs.sq.aestronglyMeasurable.mk f' (x + h) := h4
    rw [← h3, ← h4]

/-- **Risk of the Gaussian kernel estimate for densities in H^{1+a}.** -/
theorem SobolevClass.gauss_risk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : SquareDensity f) (hs : SobolevClass f f' a) (ha : 0 < a) (ha1 : a ≤ 1) (hn : 0 < n)
    (hb : 0 < b) (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (hlaw : ∀ k, P.map (X k) = tailLaw f) :
    ∫ w, (∫ x, (gaussPilot b (fun k => X k w) x - f x) ^ 2) ∂P ≤
      (2 * Real.pi) ^ (2 * a) * (∫ ξ, |ξ| ^ (2 * a) * ‖(𝓕 (toL2C hs.sq) : L2C) ξ‖ ^ 2) *
        b ^ (2 + 2 * a) + 1 / (2 * √Real.pi * n * b) := by
  refine (OracleCount.gauss_risk hf (hs.modulusClass ha.le ha1) ha ha1 hn hb hX hind hlaw).2.trans_eq ?_
  have h0 : 0 ≤ ∫ ξ, |ξ| ^ (2 * a) * ‖(𝓕 (toL2C hs.sq) : L2C) ξ‖ ^ 2 :=
    integral_nonneg fun ξ => by positivity
  have hpi := Real.two_pi_pos
  have h4 : (4 : ℝ) ^ a * 4 ^ (1 - a) = 4 := by
    rw [← Real.rpow_add (by norm_num), add_sub_cancel, Real.rpow_one]
  rw [sobolevConst, Real.sq_sqrt (by positivity)]
  congr 2
  linear_combination ((2 * Real.pi) ^ (2 * a) *
    (∫ ξ, |ξ| ^ (2 * a) * ‖(𝓕 (toL2C hs.sq) : L2C) ξ‖ ^ 2) / 4) * h4

/-- **A data-only rule that attains the oracle limit on every Sobolev class above order one.** The rule
B n is a function of the n observations only and is within τ n of the best fit to the Gaussian kernel
estimate with bandwidth n^{-1/3} log(e n). For every density f in H^{1+a}(ℝ), 0 < a ≤ 1: if n^{2/3}
times the expected oracle loss tends to ℓ, then so does n^{2/3} times the expected loss of B n. -/
theorem gauss_pilot_rule_sobolev {τ : ℕ → ℝ} (hτ : ∀ n, 0 < τ n)
    (htol : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) * τ n) atTop (𝓝 0)) :
    ∃ B : ∀ n, (Fin n → ℝ) → Bins,
      (∀ n X, LineNear (gaussPilot (pilotWidth n) X) X (τ n) (B n X)) ∧
      ∀ {f f' : ℝ → ℝ} {a ℓ : ℝ}, SquareDensity f → SobolevClass f f' a → 0 < a → a ≤ 1 →
        ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
          [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Fin n → Ω n → ℝ},
        (∀ n k, Measurable (X n k)) → (∀ n, iIndepFun (X n) (P n)) →
        (∀ n k, (P n).map (X n k) = tailLaw f) →
        Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) *
          ∫ w, lineOracle f (fun k => X n k w) ∂P n) atTop (𝓝 ℓ) →
        Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) *
          ∫ w, lineLoss f (fun k => X n k w) (B n (fun k => X n k w)) ∂P n) atTop (𝓝 ℓ) := by
  obtain ⟨B, hB, h⟩ := gauss_pilot_rule hτ htol
  exact ⟨B, hB, fun hf hs ha ha1 _ _ _ _ _ hX hind hlaw horacle =>
    h hf (hs.modulusClass ha.le ha1) ha ha1 hX hind hlaw horacle⟩

end OracleCount
