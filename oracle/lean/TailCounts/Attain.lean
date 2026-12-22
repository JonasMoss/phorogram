module

public import TailCounts.Line
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # From pilot error to oracle risk

If a histogram is chosen as the best fit to a pilot g, its distance to f exceeds the oracle
distance by at most 2‖g-f‖. A pilot with smaller error than the oracle risk therefore inherits any
limit of the normalized oracle risk. That limit is a hypothesis here, not a result. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

/-- **Attainment inequality.** 𝓗 is any family. H need only be optimal for g up to e. -/
theorem attainment {E : Type*} [SeminormedAddCommGroup E] {𝓗 : Set E} {f g H : E} {e : ℝ}
    (hne : 𝓗.Nonempty) (hmin : ∀ C ∈ 𝓗, ‖H - g‖ ≤ ‖C - g‖ + e) :
    ‖H - f‖ ≤ (⨅ C : 𝓗, ‖(C : E) - f‖) + 2 * ‖g - f‖ + e := by
  have : Nonempty 𝓗 := hne.to_subtype
  have h : ‖H - f‖ - (2 * ‖g - f‖ + e) ≤ ⨅ C : 𝓗, ‖(C : E) - f‖ := by
    refine le_ciInf fun C => ?_
    have h1 := norm_sub_le_norm_sub_add_norm_sub H g f
    have h2 := norm_sub_le_norm_sub_add_norm_sub (C : E) f g
    rw [norm_sub_rev f g] at h2
    linarith [hmin C C.2]
  linarith

/-- Losses s ≥ o with √s ≤ √o + 2√d. If r E o converges and r E d → 0, then r E|s-o| → 0. -/
theorem risk_transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {s o d : ∀ n, Ω n → ℝ} {r : ℕ → ℝ} {ℓ : ℝ} (hr : ∀ n, 0 ≤ r n)
    (hs : ∀ n, Integrable (s n) (P n)) (ho : ∀ n, Integrable (o n) (P n))
    (hd : ∀ n, Integrable (d n) (P n)) (ho0 : ∀ n ω, 0 ≤ o n ω) (hd0 : ∀ n ω, 0 ≤ d n ω)
    (hle : ∀ n ω, o n ω ≤ s n ω) (hsq : ∀ n ω, √(s n ω) ≤ √(o n ω) + 2 * √(d n ω))
    (hlim : Tendsto (fun n => r n * ∫ ω, o n ω ∂P n) atTop (𝓝 ℓ))
    (hsmall : Tendsto (fun n => r n * ∫ ω, d n ω ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => r n * ∫ ω, |s n ω - o n ω| ∂P n) atTop (𝓝 0) ∧
      Tendsto (fun n => r n * ∫ ω, s n ω ∂P n) atTop (𝓝 ℓ) := by
  have key (n) (ω) (η : ℝ) (hη : 0 < η) :
      |s n ω - o n ω| ≤ 2 * η * o n ω + (2 / η + 4) * d n ω := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hle n ω))]
    have a := Real.sq_sqrt (ho0 n ω)
    have b := Real.sq_sqrt (hd0 n ω)
    have c := Real.sq_sqrt ((ho0 n ω).trans (hle n ω))
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsq n ω) 2
    have h2 : 4 * (√(o n ω) * √(d n ω)) ≤ 2 * η * √(o n ω) ^ 2 + 2 / η * √(d n ω) ^ 2 := by
      have : 0 ≤ 2 / η * (η * √(o n ω) - √(d n ω)) ^ 2 := by positivity
      have e : 2 / η * (η * √(o n ω) - √(d n ω)) ^ 2 =
        2 * η * √(o n ω) ^ 2 + 2 / η * √(d n ω) ^ 2 - 4 * (√(o n ω) * √(d n ω)) := by
        field_simp; ring
      linarith
    rw [a, b] at h2
    have h3 : (√(o n ω) + 2 * √(d n ω)) ^ 2 =
        √(o n ω) ^ 2 + 4 * (√(o n ω) * √(d n ω)) + 4 * √(d n ω) ^ 2 := by ring
    rw [h3, a, b, c] at h1
    linarith
  have hdiff : Tendsto (fun n => r n * ∫ ω, |s n ω - o n ω| ∂P n) atTop (𝓝 0) := by
    have hnn (n) : 0 ≤ r n * ∫ ω, |s n ω - o n ω| ∂P n :=
      mul_nonneg (hr n) (integral_nonneg fun _ => abs_nonneg _)
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hnn n),
      fun ε hε => ?_⟩
    set M := |ℓ| + 1
    have hM : 0 < M := by positivity
    set η := ε / (8 * M)
    have hη : 0 < η := by positivity
    have e1 := hlim.eventually (gt_mem_nhds (show ℓ < M by linarith [le_abs_self ℓ]))
    have e2 := (hsmall.const_mul (2 / η + 4)).eventually
      (gt_mem_nhds (show (2 / η + 4) * 0 < ε / 2 by rw [mul_zero]; positivity))
    filter_upwards [e1, e2] with n h1 h2
    have hi : ∫ ω, |s n ω - o n ω| ∂P n ≤
        2 * η * ∫ ω, o n ω ∂P n + (2 / η + 4) * ∫ ω, d n ω ∂P n := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((ho n).const_mul _) ((hd n).const_mul _)]
      exact integral_mono ((hs n).sub (ho n)).abs (((ho n).const_mul _).add ((hd n).const_mul _))
        fun ω => key n ω η hη
    have h3 := mul_le_mul_of_nonneg_left hi (hr n)
    have h4 : 2 * η * (r n * ∫ ω, o n ω ∂P n) ≤ 2 * η * M :=
      mul_le_mul_of_nonneg_left h1.le (by positivity)
    have h5 : 2 * η * M = ε / 4 := by simp only [η]; field_simp; norm_num
    calc _ ≤ _ := h3
      _ = 2 * η * (r n * ∫ ω, o n ω ∂P n) + (2 / η + 4) * (r n * ∫ ω, d n ω ∂P n) := by ring
      _ < ε := by linarith
  refine ⟨hdiff, ?_⟩
  have := hlim.add hdiff
  rw [add_zero] at this
  refine this.congr fun n => ?_
  have ha := integral_add (ho n) ((hs n).sub (ho n)).abs
  simp only [Pi.sub_apply] at ha
  rw [← mul_add, ← ha]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  change o n ω + |s n ω - o n ω| = s n ω
  rw [abs_of_nonneg (sub_nonneg.mpr (hle n ω))]; ring

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {f g : ℝ → ℝ} {τ : ℝ}

private theorem sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

theorem norm_toLp_eq {u : ℝ → ℝ} (hu : MemLp u 2 volume) : ‖hu.toLp u‖ = √(∫ x, u x ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (hu.toLp u)), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx]; simp [pow_two]

theorem LineFit.memLp (_h : LineFit X B) : MemLp (histogram X B) 2 volume := by
  unfold histogram
  refine memLp_finsetSum _ fun e _ => ?_
  have hm : MeasurableSet (Ico e.1 e.2) := measurableSet_Ico
  have hv : volume (Ico e.1 e.2) ≠ ∞ := by simp
  exact memLp_indicator_const 2 hm.nullMeasurableSet (sampleHeight X e.1 e.2) (Or.inr hv)

/-- Smallest attainable loss at this sample. -/
def lineOracle (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ := ⨅ C : {C : Bins // LineFit X C}, lineLoss f X C

theorem lineOracle_le (f : ℝ → ℝ) (h : LineFit X B) : lineOracle f X ≤ lineLoss f X B :=
  ciInf_le ⟨0, by rintro _ ⟨C, rfl⟩; exact lineLoss_nonneg f X C⟩ (⟨B, h⟩ : {C : Bins // LineFit X C})

theorem lineOracle_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) : 0 ≤ lineOracle f X :=
  Real.iInf_nonneg fun _ => lineLoss_nonneg _ _ _

/-- The histogram fitted to the pilot g, up to τ, on the whole line. -/
theorem LineNear.attainment (h : LineNear g X τ B) (hτ : 0 ≤ τ) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    √(lineLoss f X B) ≤ √(lineOracle f X) + 2 * √(∫ x, (g x - f x) ^ 2) + √τ := by
  have hl {u : ℝ → ℝ} (hu : MemLp u 2 volume) {C : Bins} (hC : LineFit X C) :
      √(lineLoss u X C) = ‖hC.memLp.toLp _ - hu.toLp u‖ := by
    rw [← MemLp.toLp_sub, norm_toLp_eq]; rfl
  have hgf : √(∫ x, (g x - f x) ^ 2) = ‖hg.toLp g - hf.toLp f‖ := by
    rw [← MemLp.toLp_sub, norm_toLp_eq]; rfl
  have hstep (C : Bins) (hC : LineFit X C) :
      √(lineLoss f X B) - (2 * √(∫ x, (g x - f x) ^ 2) + √τ) ≤ √(lineLoss f X C) := by
    have h0 : √(lineLoss g X B) ≤ √(lineLoss g X C) + √τ :=
      (Real.sqrt_le_sqrt (h.2 C hC)).trans (sqrt_add_le' (lineLoss_nonneg _ _ _) hτ)
    rw [hl hg h.1, hl hg hC] at h0
    rw [hl hf h.1, hl hf hC, hgf]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (h.1.memLp.toLp _) (hg.toLp g) (hf.toLp f)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (hC.memLp.toLp _) (hf.toLp f) (hg.toLp g)
    rw [norm_sub_rev (hf.toLp f)] at h2
    linarith
  have : Nonempty {C : Bins // LineFit X C} := ⟨⟨B, h.1⟩⟩
  have hfin : √(lineLoss f X B) - (2 * √(∫ x, (g x - f x) ^ 2) + √τ) ≤ √(lineOracle f X) := by
    rcases le_or_gt (√(lineLoss f X B) - (2 * √(∫ x, (g x - f x) ^ 2) + √τ)) 0 with h0 | h0
    · exact h0.trans (Real.sqrt_nonneg _)
    · refine Real.le_sqrt_of_sq_le (le_ciInf fun C => ?_)
      rw [← Real.sq_sqrt (lineLoss_nonneg f X C)]
      exact pow_le_pow_left₀ h0.le (hstep C C.2) 2
  linarith

/-- **Pilot error of smaller order transfers the oracle limit.** For each n the sample lives on
Ω n, G is the pilot and B the histogram fitted to it up to the tolerance τ ≥ 0. Take r n = n^{2/3} for
the usual rate. The limit ℓ of the normalized oracle risk is assumed. Integrability of the four
random quantities is assumed as well. -/
theorem pilot_transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → Fin n → ℝ} {G : ∀ n, Ω n → ℝ → ℝ} {B : ∀ n, Ω n → Bins} {τ : ∀ n, Ω n → ℝ}
    {r : ℕ → ℝ} {ℓ : ℝ} (hr : ∀ n, 0 ≤ r n) (hf : MemLp f 2 volume)
    (hG : ∀ n ω, MemLp (G n ω) 2 volume) (hτ : ∀ n ω, 0 ≤ τ n ω)
    (hB : ∀ n ω, LineNear (G n ω) (X n ω) (τ n ω) (B n ω))
    (i₁ : ∀ n, Integrable (fun ω => lineLoss f (X n ω) (B n ω)) (P n))
    (i₂ : ∀ n, Integrable (fun ω => lineOracle f (X n ω)) (P n))
    (i₃ : ∀ n, Integrable (fun ω => ∫ x, (G n ω x - f x) ^ 2) (P n))
    (i₄ : ∀ n, Integrable (τ n) (P n))
    (horacle : Tendsto (fun n => r n * ∫ ω, lineOracle f (X n ω) ∂P n) atTop (𝓝 ℓ))
    (hpilot : Tendsto (fun n => r n * ∫ ω, (∫ x, (G n ω x - f x) ^ 2) ∂P n) atTop (𝓝 0))
    (htol : Tendsto (fun n => r n * ∫ ω, τ n ω ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => r n * ∫ ω, |lineLoss f (X n ω) (B n ω) - lineOracle f (X n ω)| ∂P n)
        atTop (𝓝 0) ∧
      Tendsto (fun n => r n * ∫ ω, lineLoss f (X n ω) (B n ω) ∂P n) atTop (𝓝 ℓ) := by
  have hp0 (n) (ω) : 0 ≤ ∫ x, (G n ω x - f x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine risk_transfer (d := fun n ω => 2 * (∫ x, (G n ω x - f x) ^ 2) + τ n ω / 2) hr i₁ i₂
    (fun n => ((i₃ n).const_mul 2).add ((i₄ n).div_const 2)) (fun n ω => lineOracle_nonneg _ _)
    (fun n ω => by have := hp0 n ω; have := hτ n ω; positivity)
    (fun n ω => lineOracle_le f (hB n ω).1) (fun n ω => ?_) horacle ?_
  · refine ((hB n ω).attainment (hτ n ω) hf (hG n ω)).trans ?_
    have h1 := Real.sq_sqrt (hp0 n ω)
    have h2 := Real.sq_sqrt (hτ n ω)
    have : √(∫ x, (G n ω x - f x) ^ 2) + √(τ n ω) / 2 ≤
        √(2 * (∫ x, (G n ω x - f x) ^ 2) + τ n ω / 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (√(∫ x, (G n ω x - f x) ^ 2) - √(τ n ω) / 2)]
    linarith
  · have := (hpilot.const_mul 2).add (htol.div_const 2)
    simp only [mul_zero, zero_div, add_zero] at this
    refine this.congr fun n => ?_
    rw [integral_add ((i₃ n).const_mul 2) ((i₄ n).div_const 2), integral_const_mul, integral_div]
    ring

end OracleCount
