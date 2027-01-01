import Survey.OneRule
import Survey.Domains
import Survey.Links
import TameBins.NormalPlainNamed
import TameBins.LinksBins
import TwoNormal.NoLimit

/-! # How much the number of bins varies

Theorem 7.2 of oracle/survey.md and the remark after it. The densities live on ℝ, on [0,∞) or on [0,1], and some have
poles. So a fit consists of finitely many disjoint bins that contain all observations, and the loss leaves out ∫ f²,
which can be infinite. On [0,1] this is the same as with partitions: where a fit has no bin, one can add an empty one.

* `normal_limit`: the number of occupied bins has a normal limit, with one variance for all named densities.
* `no_variance_limit`: there are smooth densities for which the variance divided by n has two limit points, and so no
  limit. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ContDiff
noncomputable section
namespace Survey
variable {n : ℕ} {f : ℝ → ℝ} {D : Set ℝ}

/-- Finitely many disjoint bins with both edges in D that contain all observations. -/
structure FitIn (D : Set ℝ) (X : Sample n) (B : Bins) : Prop where
  fit : FitOn D X B
  right : ∀ e ∈ B, e.2 ∈ D

/-- The loss without ∫ f², that is ∫ (H² - 2Hf), where H is the histogram. -/
def excess (f : ℝ → ℝ) (X : Sample n) (B : Bins) : ℝ := ∫ x, (hist X B x^2 - 2 * hist X B x * f x)

/-- The numbers of occupied bins that occur for fits with loss arbitrarily close to the least. -/
def numbersNear (D : Set ℝ) (f : ℝ → ℝ) (X : Sample n) : Set ℕ :=
  {m | ∀ ε : ℝ, 0 < ε → ∃ B, FitIn D X B ∧ (∀ A, FitIn D X A → excess f X B ≤ excess f X A + ε) ∧ occupied X B = m}

/-- The least and the greatest of these numbers. -/
def fewest (D : Set ℝ) (f : ℝ → ℝ) (X : Sample n) : ℕ := sInf (numbersNear D f X)
def most (D : Set ℝ) (f : ℝ → ℝ) (X : Sample n) : ℕ := sSup (numbersNear D f X)

/-- (m - E m)/√n. -/
def centred (D : Set ℝ) (f : ℝ → ℝ) (m : ∀ n, Sample n → ℕ) (n : ℕ) (X : Sample n) : ℝ :=
  ((m n X : ℝ) - ∫ Y, (m n Y : ℝ) ∂samplesOn D f n) / √n

/-- (m - E m)/√n tends to N(0,v) in law. The means converge for all continuous functions φ that grow at most like z². So
the variance of m divided by n tends to v as well. -/
def NormalLimit (D : Set ℝ) (f : ℝ → ℝ) (m : ∀ n, Sample n → ℕ) (v : ℝ≥0) : Prop :=
  (∀ n, AEMeasurable (centred D f m n) (samplesOn D f n)) ∧
    ∀ φ : ℝ → ℝ, Continuous φ → (∃ K, ∀ z, |φ z| ≤ K * (1 + z^2)) →
      Tendsto (fun n => ∫ X, φ (centred D f m n X) ∂samplesOn D f n) atTop (𝓝 (∫ z, φ z ∂gaussianReal 0 v))

/-! ## The definitions of the library -/

theorem samplesOn_eq (hm : MeasurableSet D) (h : ∀ x ∉ D, f x = 0) (n : ℕ) :
    samplesOn D f n = TameBins.samples f n := by
  have h1 : law D f = TameBins.law f := by
    rw [law, TameBins.law, ← withDensity_indicator hm]
    congr 1
    funext x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, h x hx, ENNReal.ofReal_zero]
  simp only [samplesOn, TameBins.samples, h1]

theorem excess_eq (hf : Integrable f) {X : Sample n} {B : Bins} (h : OracleCount.LineFit X B) :
    excess f X B = ∑ e ∈ B, OracleCount.binValue f X e.1 e.2 := by
  let g : ℝ × ℝ → ℝ → ℝ := fun e => (Ico e.1 e.2).indicator fun x =>
    OracleCount.sampleHeight X e.1 e.2 ^ 2 - 2 * OracleCount.sampleHeight X e.1 e.2 * f x
  have hpt (x) : hist X B x^2 - 2 * hist X B x * f x = ∑ e ∈ B, g e x := by
    rw [hist_eq]
    by_cases hx : ∃ e ∈ B, x ∈ Ico e.1 e.2
    · obtain ⟨e, he, hx⟩ := hx
      rw [h.histogram_eq he hx, Finset.sum_eq_single_of_mem e he]
      · simp only [g, indicator_of_mem hx]
      · intro e' he' hne
        exact indicator_of_notMem (fun hy => disjoint_left.mp (h.disjoint he' he hne) hy hx) _
    · push Not at hx
      rw [OracleCount.histogram_eq_zero hx, Finset.sum_eq_zero fun e he => indicator_of_notMem (hx e he) _]
      ring
  have hgi (e : ℝ × ℝ) : IntegrableOn (fun x =>
      OracleCount.sampleHeight X e.1 e.2 ^ 2 - 2 * OracleCount.sampleHeight X e.1 e.2 * f x) (Ico e.1 e.2) :=
    (integrableOn_const (by simp)).sub (hf.integrableOn.const_mul _)
  have hg (e : ℝ × ℝ) : Integrable (g e) := (integrable_indicator_iff measurableSet_Ico).mpr (hgi e)
  unfold excess
  simp_rw [hpt]
  rw [integral_finsetSum _ fun e _ => hg e]
  refine Finset.sum_congr rfl fun e he => ?_
  have hw : 0 < e.2 - e.1 := sub_pos.mpr (h.proper e he)
  simp only [g]
  rw [integral_indicator measurableSet_Ico, integral_sub (integrableOn_const (by simp))
    (hf.integrableOn.const_mul _), integral_const_mul, setIntegral_const]
  simp only [Real.volume_real_Ico_of_le (h.proper e he).le, smul_eq_mul, OracleCount.binValue,
    OracleCount.sampleHeight]
  field_simp

theorem FitIn.line {X : Sample n} {B : Bins} (h : FitIn D X B) : OracleCount.LineFit X B :=
  ⟨h.fit.proper, h.fit.disjoint, h.fit.covers⟩

theorem numbersNear_eq (hf : Integrable f) (hD : D.OrdConnected) (h0 : D.Nonempty) {X : Sample n}
    (hX : Function.Injective X) (hr : ∀ i, X i ∈ D → ∃ b ∈ D, X i < b) :
    numbersNear D f X = List.length '' TameBins.best f D X := by
  ext m
  rw [TameBins.lengths_eq_bins (P := FitIn D X) (l := excess f X) hf hD h0 hX hr 0
    (fun B h => ⟨h.line, fun e he => ⟨h.fit.inside e he, h.right e he⟩⟩)
    (fun B h => by rw [excess_eq hf h.line, zero_add]) fun s hs hl => ?_]
  · simp only [numbersNear, mem_ofPred_eq, occupied_eq, and_assoc]
  · obtain ⟨B, h1, h2, h3, h4, -⟩ := hs.exists_bins hl f
    exact ⟨B, ⟨⟨h1.proper, h1.sep, h1.covers, fun e he => (h2 e he).1⟩, fun e he => (h2 e he).2⟩, h3, h4⟩

/-- The counts are those of the library for almost every sample. -/
theorem numbers_ae (hf : TameBins.Density f) (hD : TameBins.IsDomain f D) (h0 : D.Nonempty)
    (hr : ∀ᵐ x, x ∈ D → ∃ b ∈ D, x < b) (n : ℕ) : ∀ᵐ X ∂samplesOn D f n,
      fewest D f X = TameBins.least f D X ∧ most D f X = TameBins.greatest f D X := by
  rw [samplesOn_eq hD.closed.measurableSet hD.support]
  filter_upwards [TameBins.ae_injective f n, TameBins.ae_samples hf n (hr.mono fun _ h _ => h)] with X h1 h2
  simp only [fewest, most, numbersNear_eq hf.integrable hD.interval h0 h1 h2, TameBins.least, TameBins.greatest,
    and_self]

theorem normalLimit_of (hD : TameBins.IsDomain f D) {m : ∀ n, Sample n → ℕ} {c : ∀ {n : ℕ}, (Fin n → ℝ) → ℕ} {v : ℝ≥0}
    (h : ∀ n, ∀ᵐ X ∂samplesOn D f n, m n X = c X)
    (hc : TameBins.ConvergesTo f (TameBins.centred c f) (gaussianReal 0 v)) : NormalLimit D f m v := by
  have e (n : ℕ) : centred D f m n =ᵐ[samplesOn D f n] TameBins.centred c f n := by
    have h1 : ∫ Y, (m n Y : ℝ) ∂samplesOn D f n = ∫ Y, (c Y : ℝ) ∂TameBins.samples f n := by
      rw [← samplesOn_eq hD.closed.measurableSet hD.support]
      exact integral_congr_ae ((h n).mono fun X h => by simp only [h])
    filter_upwards [h n] with X h2
    rw [centred, TameBins.centred, h1, h2]
  refine ⟨fun n => ?_, fun φ hφ ⟨K, hK⟩ => ?_⟩
  · refine AEMeasurable.congr ?_ (e n).symm
    rw [samplesOn_eq hD.closed.measurableSet hD.support]
    exact hc.1 n
  · refine (hc.2 φ hφ ⟨K, fun z => by simpa using hK z⟩).congr fun n => ?_
    rw [← samplesOn_eq hD.closed.measurableSet hD.support]
    exact (integral_congr_ae ((e n).mono fun X h => by simp only [h])).symm

/-! ## The theorems -/

/-- The least and the greatest number both have the limit N(0,v). -/
def BothNormal (D : Set ℝ) (f : ℝ → ℝ) (v : ℝ≥0) : Prop :=
  NormalLimit D f (fun _ => fewest D f) v ∧ NormalLimit D f (fun _ => most D f) v

theorem bothNormal_of (hf : TameBins.Density f) (hD : TameBins.IsDomain f D) (h0 : D.Nonempty)
    (hr : ∀ᵐ x, x ∈ D → ∃ b ∈ D, x < b) {v : ℝ≥0} (h : TameBins.ClassicLimit v f D) : BothNormal D f v :=
  ⟨normalLimit_of hD (fun n => (numbers_ae hf hD h0 hr n).mono fun _ h => h.1) h.1,
    normalLimit_of hD (fun n => (numbers_ae hf hD h0 hr n).mono fun _ h => h.2) h.2⟩

theorem unit_right : ∀ᵐ x : ℝ, x ∈ Icc (0:ℝ) 1 → ∃ b ∈ Icc (0:ℝ) 1, x < b := by
  have h : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
  exact h.mono fun x h1 h2 => ⟨1, by simp, h2.2.lt_of_ne h1⟩

/-- **Normal limit.** Let f be a normal, Cauchy, exponential or Gamma density, or a Beta density that is not uniform. Let
m be the least number of occupied bins of fits with loss arbitrarily close to the least, or the greatest. Then
(m - E m)/√n tends to N(0,v) in law, with one v > 0 for all these densities. -/
theorem normal_limit : ∃ v : ℝ≥0, 0 < v ∧
    (∀ (μ : ℝ) (σ2 : ℝ≥0), σ2 ≠ 0 → BothNormal univ (gaussianPDFReal μ σ2) v) ∧
    (∀ (a : ℝ) (s : ℝ≥0), s ≠ 0 → BothNormal univ (cauchyPDFReal a s) v) ∧
    (∀ r : ℝ, 0 < r → BothNormal (Ici 0) (exponentialPDFReal r) v) ∧
    (∀ a r : ℝ, 0 < a → 0 < r → BothNormal (Ici 0) (gammaPDFReal a r) v) ∧
    (∀ α β : ℝ, 0 < α → 0 < β → (α ≠ 1 ∨ β ≠ 1) → BothNormal (Icc 0 1) (betaPDFReal α β) v) := by
  obtain ⟨v, hv, h1, h2, h3, h4, h5, -⟩ := TameBins.named_normalLimit
  have hu : ∀ᵐ x : ℝ, x ∈ (univ : Set ℝ) → ∃ b ∈ (univ : Set ℝ), x < b :=
    ae_of_all _ fun x _ => ⟨x+1, trivial, by linarith⟩
  have hi : ∀ᵐ x : ℝ, x ∈ Ici (0:ℝ) → ∃ b ∈ Ici (0:ℝ), x < b :=
    ae_of_all _ fun x (hx : 0 ≤ x) => ⟨x+1, show (0:ℝ) ≤ x+1 by linarith, by linarith⟩
  refine ⟨v, hv, fun μ s hs => ?_, fun a s hs => ?_, fun r hr => ?_, fun a r ha hr => ?_, fun α β hα hβ h => ?_⟩
  · obtain ⟨k1, -, -, k2⟩ := TameBins.normal_inClass μ hs
    exact bothNormal_of k1.density k2 univ_nonempty hu (h1 μ s hs)
  · obtain ⟨k1, -, -, k2⟩ := TameBins.cauchy_inClass a hs
    exact bothNormal_of k1.density k2 univ_nonempty hu (h2 a s hs)
  · obtain ⟨k1, -, -, k2⟩ := TameBins.exponential_inClass hr
    exact bothNormal_of k1.density k2 nonempty_Ici hi (h3 r hr)
  · obtain ⟨k1, -, -, k2⟩ := TameBins.gamma_inClass ha hr
    exact bothNormal_of k1.density k2 nonempty_Ici hi (h4 a r ha hr)
  · obtain ⟨k1, -, -, k2⟩ := TameBins.beta_inClass hα hβ
    exact bothNormal_of k1.density k2 ⟨0, by simp⟩ unit_right (h5 α β hα hβ h)

/-- The variance of m divided by n. -/
def varOverN (D : Set ℝ) (f : ℝ → ℝ) (m : ∀ n, Sample n → ℕ) (n : ℕ) : ℝ :=
  (∫ X, ((m n X : ℝ) - ∫ Y, (m n Y : ℝ) ∂samplesOn D f n)^2 ∂samplesOn D f n) / n

/-- The sequence u has two finite limit points: two subsequences have different limits. -/
def TwoLimits (u : ℕ → ℝ) : Prop := ∃ a b : ℝ, a ≠ b ∧ ∃ N M : ℕ → ℕ, StrictMono N ∧ StrictMono M ∧
  Tendsto (fun j => u (N j)) atTop (𝓝 a) ∧ Tendsto (fun j => u (M j)) atTop (𝓝 b)

/-- So it has no limit. -/
theorem TwoLimits.no_limit {u : ℕ → ℝ} (h : TwoLimits u) (L : ℝ) : ¬ Tendsto u atTop (𝓝 L) := fun hL => by
  obtain ⟨a, b, hab, N, M, hN, hM, h1, h2⟩ := h
  exact hab ((tendsto_nhds_unique h1 (hL.comp hN.tendsto_atTop)).trans
    (tendsto_nhds_unique h2 (hL.comp hM.tendsto_atTop)).symm)

/-- **No limit in general.** For every η > 0 there is a density on [0,1] with derivatives of all orders, within η of 1
and constant on no interval, for which the variance of the least number divided by n has two different limit points. So
it has no limit. The same density serves for the greatest number. -/
theorem no_variance_limit {η : ℝ} (h0 : 0 < η) : ∃ f, Density f ∧ ContDiffOn ℝ ∞ f (Icc 0 1) ∧
    (∀ x ∈ Icc (0:ℝ) 1, |f x - 1| ≤ η) ∧ (∀ a b c : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬ ∀ x ∈ Ioo a b, f x = c) ∧
    TwoLimits (varOverN (Icc 0 1) f fun _ => fewest (Icc 0 1) f) ∧
    TwoLimits (varOverN (Icc 0 1) f fun _ => most (Icc 0 1) f) := by
  obtain ⟨s, hs, H⟩ := TwoNormal.twoVariances
  obtain ⟨f, hf, hc, hq, hn, N, M, hN, hM, h1, h2, -⟩ := H (min η (1/4)) (by positivity)
    ((min_le_right _ _).trans_lt (by norm_num))
  have hne : ((CantorBins.mixedVar (TameBins.slopeMass f) : ℝ≥0) : ℝ) ≠
      TwoNormal.mixedWith s (TameBins.slopeMass f) := by
    exact_mod_cast (TwoNormal.mixed_ne hs (by linarith [min_le_right η (1/4)])).ne
  have hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x := fun x hx => by
    have := (abs_le.mp ((hf.close x hx).trans (min_le_right _ _))).1
    linarith
  have hm : ∫ x in (0:ℝ)..1, f x = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    refine Eq.trans ?_ hf.density.total
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf.domain.support x hx
  have e {m : ∀ n, Sample n → ℕ} {c : ∀ {n : ℕ}, (Fin n → ℝ) → ℕ}
      (h : ∀ n, ∀ᵐ X ∂samplesOn (Icc 0 1) f n, m n X = c X) :
      varOverN (Icc 0 1) f m = TwoNormal.varRatio c f := by
    funext n
    have h1 : ∫ Y, (m n Y : ℝ) ∂samplesOn (Icc 0 1) f n = ∫ Y, (c Y : ℝ) ∂samplesOn (Icc 0 1) f n :=
      integral_congr_ae ((h n).mono fun X h => by simp only [h])
    rw [varOverN, TwoNormal.varRatio, h1, ← samplesOn_eq measurableSet_Icc hf.domain.support]
    congr 1
    exact integral_congr_ae ((h n).mono fun X h => by simp only [h])
  have h3 (n : ℕ) := numbers_ae hf.density hf.domain ⟨0, by simp⟩ unit_right n
  refine ⟨f, density_smooth ⟨hc.of_le (by exact_mod_cast le_top), hp, hm⟩, hc,
    fun x hx => (hf.close x hx).trans (min_le_left _ _), hn, ?_, ?_⟩
  · rw [e fun n => (h3 n).mono fun _ h => h.1]
    exact ⟨_, _, hne, N, M, hN, hM, TwoNormal.varRatio_tendsto h1.1, TwoNormal.varRatio_tendsto h2.1⟩
  · rw [e fun n => (h3 n).mono fun _ h => h.2]
    exact ⟨_, _, hne, N, M, hN, hM, TwoNormal.varRatio_tendsto h1.2, TwoNormal.varRatio_tendsto h2.2⟩

end Survey
