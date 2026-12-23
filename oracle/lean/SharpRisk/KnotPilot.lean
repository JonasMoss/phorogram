module

public import SharpRisk.KnotRisk

/-! # Fitted histograms on any fine set of knots

An accurate pilot g is fitted by a histogram with knots in a set S, up to a tolerance τ = o(n^{-2/3}).
One error bound holds for all fine sets S and all such fits at once. So S, and the choice among the
fits, may depend on the sample in any way. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {S S' : Set ℝ} {d : ℝ}

/-! ### Examples of fine sets -/

theorem FineKnots.mono (h : FineKnots S d) (hS : S ⊆ S') : FineKnots S' d :=
  ⟨hS h.zero, hS h.one, fun z h1 h2 => (h.meets z h1 h2).mono (inter_subset_inter_left _ hS)⟩

/-- An equally spaced grid with any origin a and any spacing s ≤ d, together with 0 and 1. -/
theorem fine_lattice (a : ℝ) {s : ℝ} (hs : 0 < s) (hsd : s ≤ d) :
    FineKnots ({0, 1} ∪ range fun k : ℤ => a + k*s) d := by
  refine ⟨by simp, by simp, fun z _ _ => ⟨a + ⌊(z-a)/s⌋*s, Or.inr ⟨_, rfl⟩, ?_, ?_⟩⟩
  · have := Int.lt_floor_add_one ((z-a)/s)
    rw [div_lt_iff₀ hs] at this
    linarith
  · have := Int.floor_le ((z-a)/s)
    rw [le_div_iff₀ hs] at this
    linarith

/-! ### Fits -/

/-- B has knots in S and fits g within τ of the best such histogram. -/
def KnotFit {n : ℕ} (g : ℝ → ℝ) (X : Fin n → ℝ) (S : Set ℝ) (τ : ℝ) (B : Bins) : Prop :=
  PartitionOn (· ∈ S) B ∧ ∀ C, PartitionOn (· ∈ S) C → histLoss g X B ≤ histLoss g X C + τ

theorem sqrt_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : √(u+v) ≤ √u + √v := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v,
    mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]

theorem sqrt_two_add {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ) : 2*√D + √τ ≤ 2*√(2*D+τ) := by
  have h1 := Real.sq_sqrt hD
  have h2 := Real.sq_sqrt hτ
  have h3 := Real.sq_sqrt (show 0 ≤ 2*D+τ by linarith)
  have h4 := Real.sqrt_nonneg (2*D+τ)
  refine le_of_sq_le_sq ?_ (by linarith)
  nlinarith [sq_nonneg (2*√D - √τ)]

/-- A fit to g is almost as close to f as the best histogram with knots in S. -/
theorem KnotFit.attain {g : ℝ → ℝ} {τ a : ℝ} {B : Bins} (h : KnotFit g X S τ B) (hτ : 0 ≤ τ)
    (hf : MemLp f 2 unitVol) (hg : MemLp g 2 unitVol) (ha : knotLoss f X S ≤ a) :
    √(histLoss f X B) ≤ √a + 2 * √(2 * sqDist g f + τ) := by
  set c := √(histLoss f X B) - 2 * √(2 * sqDist g f + τ)
  suffices c ≤ √a by simp only [c] at this; linarith
  rcases le_total c 0 with hc | hc
  · exact hc.trans (Real.sqrt_nonneg a)
  have : Nonempty {C : Bins // PartitionOn (· ∈ S) C} := ⟨⟨B, h.1⟩⟩
  refine Real.le_sqrt_of_sq_le (le_trans (le_ciInf fun C => ?_) ha)
  have h0 := Real.sqrt_nonneg (histLoss f X C.val)
  have h1 := (Real.sqrt_le_sqrt (h.2 C.val C.2)).trans
    (sqrt_add_le (histLoss_nonneg g X C.val) hτ)
  have h2 := sqrt_sqDist_tri (histogram_memLp X B) hg hf
  have h3 := sqrt_sqDist_tri (histogram_memLp X C.val) hf hg
  rw [sqDist_comm f g] at h3
  simp only [← histLoss_eq_sqDist] at h2 h3
  have h4 : c ≤ √(histLoss f X C.val) := by
    have := sqrt_two_add (sqDist_nonneg g f) hτ
    simp only [c]; linarith
  calc c^2 ≤ √(histLoss f X C.val)^2 := pow_le_pow_left₀ hc h4 2
    _ = _ := Real.sq_sqrt (histLoss_nonneg _ _ _)

/-- **Any knots, any fit.** Let g have risk o(n^{-2/3}), let d n^{1/3} → 0 and τ n^{2/3} → 0. There
is one error R, depending on the sample only, with mean o(n^{-2/3}), such that for almost every
sample, for **every** set S that leaves no gap longer than d and **every** histogram with knots in S
that fits g within τ, the loss is at most R above the unrestricted oracle. -/
theorem any_knots (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : PilotRisk f g)
    {d τ : ℕ → ℝ} (hd0 : ∀ n, 0 ≤ d n) (hτ0 : ∀ n, 0 ≤ τ n)
    (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0))
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ R n X) ∧
      (∀ᶠ n in atTop, Integrable (R n) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, R n X ∂sampleLaw f n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ (S : Set ℝ) (B : Bins), FineKnots S (d n) →
        KnotFit (g n X) X S (τ n) B → histLoss f X B ≤ oracleLoss f X + R n X := by
  have hp := sampleLaw_prob h
  obtain ⟨R, hR0, hRi, hRl, hR⟩ := knots_uniform h hd0 hd
  obtain ⟨K, -, hK⟩ := oracle_risk h
  set ℓ := sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)
  let a (n : ℕ) (X : Fin n → ℝ) : ℝ := oracleLoss f X + R n X
  let E (n : ℕ) (X : Fin n → ℝ) : ℝ := 2 * sqDist (g n X) f + τ n
  have ha0 (n X) : 0 ≤ a n X := add_nonneg (oracleLoss_nonneg f X) (hR0 n X)
  have hE0 (n X) : 0 ≤ E n X := by have := sqDist_nonneg (g n X) f; have := hτ0 n; positivity
  have hai : ∀ᶠ n in atTop, Integrable (a n) (sampleLaw f n) := by
    filter_upwards [hRi, eventually_gt_atTop 0] with n h1 hn using (hK n hn).1.add h1
  have hEi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n) :=
    hg.int.mono fun n h1 => (h1.const_mul 2).add (integrable_const _)
  have hal : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, a n X ∂sampleLaw f n) atTop (𝓝 ℓ) := by
    have h1 := (oracle_tendsto h).add hRl
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hRi, eventually_gt_atTop 0] with n h1 hn
    rw [← mul_add, ← integral_add (hK n hn).1 h1]
  have hEl : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0) := by
    have h1 := (hg.lim.const_mul 2).add hτ
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hg.int] with n h1
    simp only [E]
    rw [integral_add (h1.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring
  -- The product term is small against a and E.
  have hs (η : ℝ) (hη : 0 < η) (n X) : 4 * √(a n X * E n X) ≤ 2*η * a n X + 2/η * E n X := by
    rw [Real.sqrt_mul (ha0 n X)]
    have h1 := Real.sq_sqrt (ha0 n X)
    have h2 := Real.sq_sqrt (hE0 n X)
    have h3 : 0 ≤ 2/η * (η * √(a n X) - √(E n X))^2 := by positivity
    have h4 : 2/η * (η * √(a n X) - √(E n X))^2 =
        2*η * √(a n X)^2 + 2/η * √(E n X)^2 - 4 * (√(a n X) * √(E n X)) := by field_simp; ring
    rw [h4, h1, h2] at h3
    linarith
  have hsi : ∀ᶠ n in atTop, Integrable (fun X => 4 * √(a n X * E n X)) (sampleLaw f n) := by
    filter_upwards [hai, hEi] with n h1 h2
    refine ((h1.const_mul (2*1)).add (h2.const_mul (2/1))).mono'
      ((Real.continuous_sqrt.comp_aestronglyMeasurable (h1.1.mul h2.1)).const_mul 4)
      (Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hs 1 one_pos n X
  have hsl : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, 4 * √(a n X * E n X) ∂sampleLaw f n) atTop
      (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun v hv => Eventually.of_forall fun n => hv.trans_le ?_,
      fun v hv => ?_⟩
    · exact mul_nonneg (by positivity) (integral_nonneg fun X => by positivity)
    · have hc : Tendsto (fun η : ℝ => 2*η*ℓ) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun η : ℝ => 2*η*ℓ) (𝓝 0) (𝓝 (2*0*ℓ)) :=
          Continuous.tendsto (by fun_prop) 0
        simpa using this.mono_left nhdsWithin_le_nhds
      obtain ⟨η, he, hη⟩ := ((hc.eventually_lt_const hv).and self_mem_nhdsWithin).exists
      have hη0 : 0 < η := hη
      have h1 := (hal.const_mul (2*η)).add (hEl.const_mul (2/η))
      rw [mul_zero, add_zero] at h1
      filter_upwards [h1.eventually_lt_const he, hai, hEi, hsi] with n h2 h3 h4 h5
      have h6 := integral_mono h5 ((h3.const_mul (2*η)).add (h4.const_mul (2/η))) (hs η hη0 n)
      simp only [Pi.add_apply] at h6
      rw [integral_add (h3.const_mul _) (h4.const_mul _), integral_const_mul (2*η) (a n),
        integral_const_mul (2/η) (E n)] at h6
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
      refine lt_of_le_of_lt (h7.trans_eq ?_) h2
      ring
  refine ⟨fun n X => R n X + 4 * √(a n X * E n X) + 4 * E n X, fun n X => ?_, ?_, ?_, ?_⟩
  · have := hR0 n X; have := hE0 n X; positivity
  · filter_upwards [hRi, hsi, hEi] with n h1 h2 h3 using (h1.add h2).add (h3.const_mul 4)
  · have h1 := (hRl.add hsl).add (hEl.const_mul 4)
    rw [mul_zero, add_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hRi, hsi, hEi] with n h1 h2 h3
    have h4 := integral_add (h1.add h2) (h3.const_mul 4)
    have h5 := integral_add h1 h2
    simp only [Pi.add_apply] at h4
    rw [h4, h5, integral_const_mul 4 (E n)]
    ring
  · filter_upwards [hR] with n h1
    filter_upwards [h1] with X hX S B hS hB
    have h2 := hB.attain (hτ0 n) (h1_memLp h) ((hg.l2 n).memLp X) (hX S hS)
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt (histLoss_nonneg _ _ _)] at h3
    have h4 := Real.sq_sqrt (ha0 n X)
    have h5 := Real.sq_sqrt (hE0 n X)
    change _ ≤ (√(a n X) + 2 * √(E n X))^2 at h3
    rw [Real.sqrt_mul (ha0 n X)]
    simp only [a] at h3 h4 ⊢
    nlinarith

/-- **The sharp risk for knots chosen from the sample.** -/
theorem any_knots_sharp (h : H1Density f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : PilotRisk f g)
    {d τ : ℕ → ℝ} (hd0 : ∀ n, 0 ≤ d n) (hτ0 : ∀ n, 0 ≤ τ n)
    (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0))
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {S : ∀ n : ℕ, (Fin n → ℝ) → Set ℝ} (hS : ∀ n X, FineKnots (S n X) (d n))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hB : ∀ n X, KnotFit (g n X) X (S n X) (τ n) (B n X))
    (hm : ∀ n, Measurable fun X => histLoss f X (B n X)) :
    (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  obtain ⟨R, hR0, hRi, hRl, hR⟩ := any_knots h hg hd0 hτ0 hd hτ
  obtain ⟨K, -, hK⟩ := oracle_risk h
  have hi : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) := by
    filter_upwards [hRi, hR, eventually_gt_atTop 0] with n h1 h2 hn
    refine ((hK n hn).1.add h1).mono' (hm n).aestronglyMeasurable (h2.mono fun X hX => ?_)
    rw [Real.norm_of_nonneg (histLoss_nonneg _ _ _)]
    exact hX _ _ (hS n X) (hB n X)
  have hu := (oracle_tendsto h).add hRl
  rw [add_zero] at hu
  refine ⟨hi, tendsto_of_tendsto_of_tendsto_of_le_of_le' (oracle_tendsto h) hu ?_ ?_⟩
  · filter_upwards [hi, eventually_gt_atTop 0] with n h1 hn
    exact mul_le_mul_of_nonneg_left (integral_mono (hK n hn).1 h1
      fun X => oracleLoss_le f X (hB n X).1.free) (by positivity)
  · filter_upwards [hi, hRi, hR, eventually_gt_atTop 0] with n h1 h2 h3 hn
    rw [← mul_add, ← integral_add (hK n hn).1 h2]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae h1 ((hK n hn).1.add h2)
      (h3.mono fun X hX => hX _ _ (hS n X) (hB n X))) (by positivity)

/-- **One pilot from the sample for all densities and all fine knots.** The pilot is the
cross-validated linear spline. Every fine enough set of knots, chosen from the sample in any way,
then gives the loss of the unrestricted oracle up to o(n^{-2/3}) in mean. -/
theorem any_knots_data : ∃ g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ, ∀ f : ℝ → ℝ, H1Density f →
    ∀ d τ : ℕ → ℝ, (∀ n, 0 ≤ d n) → (∀ n, 0 ≤ τ n) →
    Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) →
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) →
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ R n X) ∧
      (∀ᶠ n in atTop, Integrable (R n) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, R n X ∂sampleLaw f n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ (S : Set ℝ) (B : Bins), FineKnots S (d n) →
        KnotFit (g n X) X S (τ n) B → histLoss f X B ≤ oracleLoss f X + R n X := by
  obtain ⟨s, -, hs, -, -, hmin, -, -⟩ := data_driven_histogram
  exact ⟨fun n => cvSpline n (s n), fun f h d τ hd0 hτ0 hd hτ =>
    any_knots h (cvSpline_risk h hs hmin) hd0 hτ0 hd hτ⟩

end OracleCount.SharpRisk
