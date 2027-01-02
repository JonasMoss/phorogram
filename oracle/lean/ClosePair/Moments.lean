import FactorFour.Example
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Tactic

/-! Expectations of sums over pairs and triples of observations. One observation is integrated
out at a time. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OracleCount.ClosePair
open GeneralPilot FactorFour
variable {n : ℕ} {f : ℝ → ℝ}

/-- Integrate observation m out: if the other observations are fixed, the mean of K is at most c. -/
theorem peel (Q : Measure ℝ) [IsProbabilityMeasure Q] (m : Fin n) {G K : (Fin n → ℝ) → ℝ≥0∞}
    (hG : Measurable G) (hK : Measurable K) {c : ℝ≥0∞}
    (h0 : ∀ X y, G (Function.update X m y) = G X)
    (h1 : ∀ X, ∫⁻ y, K (Function.update X m y) ∂Q ≤ c) :
    ∫⁻ X, G X * K X ∂iidLaw Q n ≤ c * ∫⁻ X, G X ∂iidLaw Q n := by
  rw [← lintegral_const_mul c hG]
  refine lintegral_le_of_lmarginal_le {m} (hG.mul hK) (hG.const_mul c) ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  intro X
  simp only [h0, lintegral_const, measure_univ, mul_one]
  have e : Measurable fun y => K (Function.update X m y) := hK.comp (measurable_update X)
  rw [lintegral_const_mul _ e, mul_comm]
  gcongr
  exact h1 X

theorem peel_eq (Q : Measure ℝ) [IsProbabilityMeasure Q] (m : Fin n) {G K : (Fin n → ℝ) → ℝ≥0∞}
    (hG : Measurable G) (hK : Measurable K)
    (h0 : ∀ X y, G (Function.update X m y) = G X)
    (h1 : ∀ X, ∫⁻ y, K (Function.update X m y) ∂Q = G X) :
    ∫⁻ X, K X ∂iidLaw Q n = ∫⁻ X, G X ∂iidLaw Q n := by
  refine lintegral_eq_of_lmarginal_eq {m} hK hG ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  funext X
  simp only [h0, lintegral_const, measure_univ, mul_one]
  exact h1 X

/-- A density bounded by M on [0,1]. -/
theorem law_le {M : ℝ} (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y, g y ∂densLaw f ≤ ENNReal.ofReal M * ∫⁻ y, g y := by
  have h : densLaw f ≤ ENNReal.ofReal M • volume := by
    unfold densLaw
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs, smul_apply, smul_eq_mul]
    calc _ ≤ ∫⁻ _ in s ∩ Ioc 0 1, ENNReal.ofReal M := by
          refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
          exact hM x (Ioc_subset_Icc_self hx.2)
      _ = ENNReal.ofReal M * volume (s ∩ Ioc 0 1) := by simp
      _ ≤ _ := by gcongr; exact inter_subset_left
  refine (lintegral_mono' h le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul]

/-- The kernel |d|^(-1/2) for distances of at most 1/n. -/
def h (n : ℕ) (d : ℝ) : ℝ := if |d| ≤ 1/n then |d|^(-(1/2):ℝ) else 0

theorem h_nonneg (d : ℝ) : 0 ≤ h n d := by unfold h; split_ifs <;> positivity
theorem h_meas : Measurable (h n) := by
  unfold h
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem h_int (hn : 0 < n) : ∫⁻ d, ENNReal.ofReal (h n d) ≤ ENNReal.ofReal (4/√n) := by
  have hr : (0:ℝ) < 1/n := by positivity
  have h1 : IntervalIntegrable (fun d : ℝ => d^(-(1/2):ℝ)) volume 0 (1/n) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : ∫ d in (0:ℝ)..1/n, d^(-(1/2):ℝ) = 2/√n := by
    rw [integral_rpow (Or.inl (by norm_num))]
    rw [show (-(1/2):ℝ)+1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, Real.zero_rpow (by norm_num),
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    ring
  have h3 : ∫⁻ d in Ioc (0:ℝ) (1/n), ENNReal.ofReal (d^(-(1/2):ℝ)) = ENNReal.ofReal (2/√n) := by
    rw [← h2, intervalIntegral.integral_of_le hr.le, ofReal_integral_eq_lintegral_ofReal h1.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Real.rpow_nonneg hx.1.le _
  have h4 : ∫⁻ d in Ioi (0:ℝ), ENNReal.ofReal (h n d) ≤ ENNReal.ofReal (2/√n) := by
    rw [← h3, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun d => ?_
    by_cases hd : 0 < d
    · rw [indicator_of_mem (mem_Ioi.mpr hd), h, abs_of_pos hd]
      split_ifs with hd'
      · rw [indicator_of_mem (show d ∈ Ioc 0 (1/(n:ℝ)) from ⟨hd, hd'⟩)]
      · simp
    · simp [indicator_of_notMem (show d ∉ Ioi (0:ℝ) from hd)]
  have h5 : ∫⁻ d in Iic (0:ℝ), ENNReal.ofReal (h n d) = ∫⁻ d in Ioi (0:ℝ), ENNReal.ofReal (h n d) := by
    have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (s := Ici 0) measurableSet_Ici (h_meas (n := n)).ennreal_ofReal
    have e2 : (Neg.neg ⁻¹' Ici (0:ℝ)) = Iic 0 := by ext; simp
    rw [e2] at e
    rw [setLIntegral_congr Ioi_ae_eq_Ici, ← e]
    refine lintegral_congr fun d => by simp [h]
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0:ℝ))), compl_Ioi, h5]
  refine (add_le_add h4 h4).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

theorem h_law (hn : 0 < n) {M : ℝ} (h0 : 0 ≤ M) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (h n (x-y)) ∂densLaw f ≤ ENNReal.ofReal (M*(4/√n)) := by
  refine (law_le hM _).trans ?_
  rw [ENNReal.ofReal_mul h0]
  gcongr
  rw [lintegral_sub_left_eq_self (fun d => ENNReal.ofReal (h n d)) x]
  exact h_int hn

/-- The indicator of a distance below r. -/
def near (r d : ℝ) : ℝ := if |d| < r then 1 else 0

theorem near_nonneg (r d : ℝ) : 0 ≤ near r d := by unfold near; split_ifs <;> simp
theorem near_meas (r : ℝ) : Measurable (near r) := by
  unfold near
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem near_law {M r : ℝ} (h0 : 0 ≤ M) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (near r (x-y)) ∂densLaw f ≤ ENNReal.ofReal (M*(2*r)) := by
  refine (law_le hM _).trans ?_
  rw [ENNReal.ofReal_mul h0]
  gcongr
  rw [lintegral_sub_left_eq_self (fun d => ENNReal.ofReal (near r d)) x]
  have e : (fun d => ENNReal.ofReal (near r d)) = (Ioo (-r) r).indicator 1 := by
    funext d
    by_cases hd : |d| < r
    · rw [indicator_of_mem (abs_lt.mp hd)]; simp [near, hd]
    · rw [indicator_of_notMem (fun h => hd (abs_lt.mpr h))]; simp [near, hd]
  rw [e, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- From a bound for the lower integral to a bound for the integral. -/
theorem to_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℝ} {c : ℝ}
    (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) (hc : 0 ≤ c)
    (h : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal c) : Integrable g μ ∧ ∫ x, g x ∂μ ≤ c := by
  refine ⟨⟨hg.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hg.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hc h

section
variable [IsProbabilityMeasure (densLaw f)] {K L : ℝ → ℝ} {c d : ℝ}

theorem single (hK : Measurable K) (h0 : ∀ x, 0 ≤ K x) (hc : 0 ≤ c)
    (h1 : ∀ x, ∫⁻ y, ENNReal.ofReal (K (x-y)) ∂densLaw f ≤ ENNReal.ofReal c) (a : ℝ) (i : Fin n) :
    Integrable (fun X => K (a - X i)) (sampleLaw f n) ∧
      ∫ X, K (a - X i) ∂sampleLaw f n ≤ c := by
  refine to_int (by fun_prop) (fun _ => h0 _) hc ?_
  have := peel (densLaw f) i (G := fun _ => 1) (K := fun X => ENNReal.ofReal (K (a - X i)))
    measurable_const (by fun_prop) (c := ENNReal.ofReal c) (fun _ _ => rfl)
    (fun X => by simpa using h1 a)
  simpa using this

/-- One more observation multiplies the mean by at most c. -/
theorem more (hK : Measurable K) (h0 : ∀ x, 0 ≤ K x) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : ∀ x, ∫⁻ y, ENNReal.ofReal (K (x-y)) ∂densLaw f ≤ ENNReal.ofReal c)
    {G : (Fin n → ℝ) → ℝ} (hG : Measurable G) (hG0 : ∀ X, 0 ≤ G X) {φ : (Fin n → ℝ) → ℝ} (hφ : Measurable φ)
    {m : Fin n} (hv : ∀ X y, φ (Function.update X m y) = φ X)
    (hu : ∀ X y, G (Function.update X m y) = G X) (hi : Integrable G (sampleLaw f n))
    (hm : ∫ X, G X ∂sampleLaw f n ≤ d) :
    Integrable (fun X => G X * K (φ X - X m)) (sampleLaw f n) ∧
      ∫ X, G X * K (φ X - X m) ∂sampleLaw f n ≤ d*c := by
  refine to_int (by fun_prop) (fun X => mul_nonneg (hG0 X) (h0 _)) (by positivity) ?_
  have := peel (densLaw f) m (G := fun X => ENNReal.ofReal (G X))
    (K := fun X => ENNReal.ofReal (K (φ X - X m))) hG.ennreal_ofReal (by fun_prop)
    (c := ENNReal.ofReal c) (fun X y => by rw [hu]) (fun X => by simpa [hv] using h1 (φ X))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hG0)] at this
  calc _ = ∫⁻ X, ENNReal.ofReal (G X) * ENNReal.ofReal (K (φ X - X m)) ∂sampleLaw f n :=
        lintegral_congr fun X => ENNReal.ofReal_mul (hG0 X)
    _ ≤ _ := this
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal d := by gcongr
    _ = _ := by rw [mul_comm, ENNReal.ofReal_mul hd]

end
end OracleCount.ClosePair
