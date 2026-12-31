import CountCurve.TopMean
import CountCurve.Critical

/-! # Means of losses and gaps from their limits in probability -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

/-- A mean over a sample of independent points, minus its expectation. -/
theorem iid_sq {P : Measure ℝ} [IsProbabilityMeasure P] {H : ℝ → ℝ} (hH : Measurable H) {B : ℝ}
    (hB : ∀ x, |H x| ≤ B) {n : ℕ} (hn : 0 < n) :
    MemLp (fun X : Fin n → ℝ => (∑ i, H (X i))/n - ∫ x, H x ∂P) 2 (iidLaw P n) ∧
    (∫ X, ((∑ i, H (X i))/n - ∫ x, H x ∂P) ∂iidLaw P n = 0) ∧
    ∫ X, ((∑ i, H (X i))/n - ∫ x, H x ∂P)^2 ∂iidLaw P n ≤ (∫ x, H x^2 ∂P)/n := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  let Y := fun x => H x - ∫ x, H x ∂P
  have hY : Measurable Y := hH.sub_const _
  have l1 : MemLp H 2 P := MemLp.of_bound hH.aestronglyMeasurable B (ae_of_all _ hB)
  have l2 : MemLp Y 2 P := l1.sub (memLp_const _)
  have hY0 : ∫ x, Y x ∂P = 0 := by
    simp only [Y]
    rw [integral_sub (l1.integrable one_le_two) (integrable_const _)]; simp
  have e (X : Fin n → ℝ) : (∑ i, H (X i))/n - ∫ x, H x ∂P = (∑ i, Y (X i))/n := by
    simp only [Y]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hn']
  have hLp (i : Fin n) : MemLp (fun X : Fin n → ℝ => Y (X i)) 2 (iidLaw P n) :=
    l2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => P) i)
  have hLs : MemLp (∑ i, fun X : Fin n → ℝ => Y (X i)) 2 (iidLaw P n) :=
    memLp_finsetSum' _ fun i _ => hLp i
  have hmean : (∫ X, (∑ i, fun X : Fin n → ℝ => Y (X i)) X ∂iidLaw P n) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hLp i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := measurePreserving_eval (fun _ : Fin n => P) i
    rw [← hY0]
    conv_rhs => rw [← h1.map_eq]
    rw [integral_map h1.measurable.aemeasurable hY.aestronglyMeasurable]; rfl
  have hv := variance_sum_pi (μ := fun _ : Fin n => P) (X := fun _ => Y) fun _ => l2
  change variance (∑ i, fun X : Fin n → ℝ => Y (X i)) (iidLaw P n) = _ at hv
  have hvar : variance Y P ≤ ∫ x, H x^2 ∂P := by
    simp only [Y]
    rw [variance_sub_const hH.aestronglyMeasurable]
    exact variance_le_expectation_sq hH.aestronglyMeasurable
  rw [variance_of_integral_eq_zero hLs.aemeasurable hmean] at hv
  simp only [Finset.sum_apply] at hv hmean
  simp_rw [e]
  refine ⟨?_, by rw [integral_div, hmean, zero_div], ?_⟩
  · have := hLs.const_mul ((n:ℝ)⁻¹)
    refine (memLp_congr_ae (ae_of_all _ fun X => ?_)).mp this
    simp only [Finset.sum_apply]; ring
  · simp_rw [div_pow]
    rw [integral_div, hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq,
      mul_div_mul_left _ _ hn']
    exact div_le_div_of_nonneg_right hvar (Nat.cast_nonneg n)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A variable near v outside a small set has a mean near v, if it is bounded by a square integrable
variable E and one with a small mean absolute value. -/
theorem mean_near [IsProbabilityMeasure μ] {Y E B : Ω → ℝ} {U : Set Ω} {A V b v ε s η : ℝ}
    (hs : 0 < s) (hY : Integrable Y μ) (hE : Integrable (fun x => E x^2) μ) (hB : Integrable B μ)
    (hYE : ∀ᵐ x ∂μ, |Y x| ≤ A*E x + |B x|) (hV : ∫ x, E x^2 ∂μ ≤ V) (hb : ∫ x, |B x| ∂μ ≤ b)
    (hU : MeasurableSet U) (hη : μ.real U ≤ η) (hv : ∀ x ∉ U, |Y x - v| ≤ ε) (hε : 0 ≤ ε) :
    |∫ x, Y x ∂μ - v| ≤ ε + s*V + b + (A^2/(4*s) + |v|)*η := by
  let M := A^2/(4*s) + |v|
  have hM : 0 ≤ M := by positivity
  have i1 : Integrable (U.indicator fun _ => M) μ := (integrable_const M).indicator hU
  have i2 : Integrable (fun x => ε + s*E x^2 + |B x|) μ :=
    ((integrable_const ε).add (hE.const_mul s)).add hB.abs
  have pt : ∀ᵐ x ∂μ, |Y x - v| ≤ ε + s*E x^2 + |B x| + U.indicator (fun _ => M) x := by
    filter_upwards [hYE] with x hx
    have q : 0 ≤ s*E x^2 := by positivity
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]
      have l2 : A*E x ≤ s*E x^2 + A^2/(4*s) := by
        have q : s*E x^2 + A^2/(4*s) - A*E x = (2*s*E x - A)^2/(4*s) := by field_simp; ring
        have := div_nonneg (sq_nonneg (2*s*E x - A)) (show 0 ≤ 4*s by positivity)
        linarith
      have := abs_sub (Y x) v
      simp only [M]; linarith
    · rw [indicator_of_notMem hxU]
      linarith [hv x hxU, abs_nonneg (B x)]
  have e : ∫ x, Y x ∂μ - v = ∫ x, (Y x - v) ∂μ := by
    rw [integral_sub hY (integrable_const _)]; simp
  rw [e]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae
    (hY.sub (integrable_const v)).abs (i2.add i1) pt).trans ?_)
  have e2 : ∫ x, (ε + s*E x^2 + |B x| + U.indicator (fun _ => M) x) ∂μ =
      ε + s*∫ x, E x^2 ∂μ + ∫ x, |B x| ∂μ + μ.real U*M := by
    rw [integral_add i2 i1, integral_add (f := fun x => ε + s*E x^2)
      ((integrable_const ε).add (hE.const_mul s)) hB.abs, integral_add (integrable_const _) (hE.const_mul s), integral_const_mul, integral_const,
      probReal_univ, one_smul, integral_indicator_const _ hU, smul_eq_mul]
  refine (le_of_eq e2).trans ?_
  have := mul_le_mul_of_nonneg_left hV hs.le
  have := mul_le_mul_of_nonneg_right hη hM
  change _ ≤ ε + s*V + b + M*η
  linarith

variable {f : ℝ → ℝ} {n : ℕ} {w C a τ Λ : ℝ} {R Z : (Fin n → ℝ) → ℝ}
  {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ}

theorem center_meas (h : H1Density f) : Measurable (center (n := n) f) :=
  ((Finset.measurable_sum _ fun i _ =>
    h.dens.cont.measurable.comp (measurable_pi_apply i)).div_const _).sub_const _

theorem center_mean (h : H1Density f) (hn : 0 < n) :
    Integrable (center (n := n) f) (sampleLaw f n) ∧ ∫ X, center f X ∂sampleLaw f n = 0 := by
  have := h.prob
  have hE := h.dens
  obtain ⟨F, hF⟩ := density_bound h
  have e1 : ∫ x, ext f x ∂densLaw f = ∫ x in (0:ℝ)..1, ext f x^2 := by
    rw [← h.law_ext, law_integral hE]; simp only [sq]
  obtain ⟨h1, h2, -⟩ := iid_sq (P := densLaw f) hE.cont.measurable (B := F)
    (fun x => by rw [abs_of_nonneg (hE.nonneg x)]; exact hF x) hn
  rw [e1] at h1 h2
  exact ⟨h1.integrable one_le_two, h2⟩

/-- The error in the mean of f over the sample, against its mean over k equal bins. -/
def evenErr (f : ℝ → ℝ) (k : ℕ) (X : Fin n → ℝ) : ℝ :=
  ∑ i, avg f (evenCuts k) i * massErr f X (evenCuts k i.castSucc) (evenCuts k i.succ) - center f X

theorem evenErr_sq (h : H1Density f) {F L : ℝ} (hF : ∀ x, ext f x ≤ F) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |ext f x - ext f y| ≤ L*|x-y|) (hn : 0 < n) {k : ℕ} (hk : 0 < k) :
    MemLp (evenErr (n := n) f k) 2 (sampleLaw f n) ∧
      ∫ X, evenErr f k X ∂sampleLaw f n = 0 ∧ ∫ X, evenErr f k X^2 ∂sampleLaw f n ≤ F*(L^2/k^2)/n := by
  have := h.prob
  have hE := h.dens
  have hc := evenCuts_cuts hk
  let H := fun x => stepFn (evenCuts k) (avg f (evenCuts k)) x - ext f x
  have hm : Measurable H := stepFn_meas.sub hE.cont.measurable
  let M := ∑ i, |avg f (evenCuts k) i|
  have hb : ∀ x, |H x| ≤ M + F := fun x => by
    have h1 := stepFn_bound hc (M := M) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun i => Finset.single_le_sum (f := fun i => |avg f (evenCuts k) i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)) x
    have h2 : |ext f x| ≤ F := by rw [abs_of_nonneg (hE.nonneg x)]; exact hF x
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have e : (evenErr (n := n) f k) = fun X => (∑ i, H (X i))/n - ∫ x, H x ∂densLaw f :=
    funext fun X => massErr_step hc h hn X
  obtain ⟨h1, h2, h3⟩ := iid_sq (P := densLaw f) hm hb hn
  rw [e]
  refine ⟨h1, h2, h3.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))⟩
  refine step_sq h hF hc ?_
  exact (stepLoss_ext hc _).le.trans (avg_loss hL0 hL h hk)

end OracleCount.CountCurve
