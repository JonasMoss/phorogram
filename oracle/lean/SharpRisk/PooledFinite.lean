module

public import SharpRisk.Pooled

/-! # Finite-sample comparisons in root mean integrated squared error

The benchmark for selection is the best pilot on the realized sample,
with the minimum taken inside the expectation. The histogram comparison
also uses the empirical grid oracle on that very sample.
-/

open MeasureTheory Set Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

/-- Optimize the relative error in the hindsight bound. -/
theorem root_regret {a b C r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (bound : ∀ d : ℝ, 0 < d → d < 1 →
      (1-d)^2 * a ≤ (1+d)^2 * b + 4 * (d + C/d) * r) :
    √a ≤ √b + √(32 * (1+C) * r) := by
  rcases le_or_gt (√a) (√b) with h | h
  · exact h.trans (le_add_of_nonneg_right (sqrt_nonneg _))
  have hp := sqrt_nonneg b
  let d := (√a - √b) / (2 * (√a + √b))
  have hpos : 0 < 2 * (√a + √b) := by linarith
  have hd : 0 < d := div_pos (sub_pos.mpr h) hpos
  have ht : d ≤ 1/2 := (div_le_iff₀ hpos).mpr (by linarith)
  have he : d * (2 * (√a + √b)) = √a - √b := div_mul_cancel₀ _ hpos.ne'
  let p := (1-d)*√a
  let q := (1+d)*√b
  have hsub : p-q = (√a - √b)/2 := by dsimp only [p,q]; linarith
  have hadd : (√a + √b)/2 ≤ p+q := by
    dsimp only [p,q]
    nlinarith [sqrt_nonneg a]
  have hlo : (√a - √b)^2 / 8 ≤ d * (p^2 - q^2) := by
    rw [sq_sub_sq, mul_comm (p+q), hsub]
    calc
      _ = d * ((√a - √b)/2 * ((√a + √b)/2)) := by
        linear_combination -(√a - √b)/8 * he
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hadd (by linarith)) hd.le
  have hu : p^2 - q^2 ≤ 4 * (d + C/d) * r := by
    dsimp only [p,q]
    rw [mul_pow, mul_pow, sq_sqrt ha, sq_sqrt hb]
    linarith only [bound d hd (by linarith)]
  have hx : d * (4 * (d + C/d) * r) ≤ 4 * (1+C) * r := by
    rw [show d * (4 * (d + C/d) * r) = 4 * (d^2+C) * r by field_simp]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hr
  have hh := hlo.trans ((mul_le_mul_of_nonneg_left hu hd.le).trans hx)
  have hs : (√a - √b)^2 ≤ 32 * (1+C) * r := by linarith only [hh]
  linarith only [Real.le_sqrt_of_sq_le hs]

/-- Optimize the grid transfer, allowing zero risk on either side. -/
theorem root_transfer {H O E : ℝ} (hh : 0 ≤ H) (ho : 0 ≤ O) (he : 0 ≤ E)
    (bound : ∀ η : ℝ, 0 < η → H ≤ (1+2*η)*O + (2/η+4)*E) :
    √H ≤ √O + 2 * √E := by
  by_contra! h
  let ε := (√H - √O - 2 * √E) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let x := √O + ε
  let y := √E + ε
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hz : 0 < y / x := div_pos hy hx
  have h₁ : O ≤ x^2 := (sq_sqrt ho).symm.trans_le
    (pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_right hε.le) 2)
  have h₂ : E ≤ y^2 := (sq_sqrt he).symm.trans_le
    (pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_right hε.le) 2)
  have hu : H ≤ (x + 2*y)^2 := by
    calc
      _ ≤ _ := bound _ hz
      _ ≤ (1+2*(y/x))*x^2 + (2/(y/x)+4)*y^2 := by gcongr
      _ = _ := by field_simp; ring
  have hlt : x + 2*y < √H := by dsimp only [x,y,ε]; linarith
  have := pow_lt_pow_left₀ hlt (by positivity) (by decide : 2 ≠ 0)
  rw [sq_sqrt hh] at this
  exact this.not_ge hu

/-- A grid fit costs at most twice the pilot's root risk above the grid oracle. -/
theorem grid_root_bound {n G : ℕ} {f : ℝ → ℝ} (hf : H1Density f) (hn : 0 < n)
    (hG : 0 < G) {q : (Fin n → ℝ) → ℝ → ℝ} (hq : L2Pilot q)
    (hi : Integrable (fun X => sqDist (q X) f) (sampleLaw f n))
    {B : (Fin n → ℝ) → Bins} (hB : ∀ X, GridFit (q X) X G (B X))
    (hm : Measurable fun X => histLoss f X (B X)) :
    Integrable (fun X => histLoss f X (B X)) (sampleLaw f n) ∧
    √(∫ X, histLoss f X (B X) ∂sampleLaw f n) ≤
      √(∫ X, gridLoss f X G ∂sampleLaw f n) + 2 * √(∫ X, sqDist (q X) f ∂sampleLaw f n) := by
  have hg := h1_integrable_gridLoss hf hn hG
  have gap (η : ℝ) (hη : 0 < η) (X : Fin n → ℝ) :
      histLoss f X (B X) ≤ (1+2*η) * gridLoss f X G + (2/η+4) * sqDist (q X) f := by
    have := gap_le (histLoss_nonneg _ _ _) (gridLoss_nonneg f X G) (sqDist_nonneg _ _) hη
      ((hB X).attain (h1_memLp hf) (hq.memLp X))
    linarith
  have hb : Integrable (fun X => histLoss f X (B X)) (sampleLaw f n) := by
    refine ((hg.const_mul (1+2*1)).add (hi.const_mul (2/1+4))).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (histLoss_nonneg _ _ _)]
    exact gap 1 one_pos X
  refine ⟨hb, root_transfer (integral_nonneg fun _ => histLoss_nonneg _ _ _)
    (integral_nonneg fun _ => gridLoss_nonneg _ _ _)
    (integral_nonneg fun _ => sqDist_nonneg _ _) fun η hη => ?_⟩
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hg.const_mul _) (hi.const_mul _)]
  exact integral_mono hb ((hg.const_mul _).add (hi.const_mul _)) (gap η hη)

variable {I : ℕ → Type} [∀ n, Fintype (I n)]
  {K : ∀ n, I n → ℝ → ℝ → ℝ} {s : ∀ n, (Fin n → ℝ) → I n} {f : ℝ → ℝ}

/-- The benchmark can choose the pilot after seeing the truth. -/
def hindsight (f : ℝ → ℝ) (K : ∀ n, I n → ℝ → ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ X, ⨅ k, sqDist (linPilot (K n k) X) f ∂sampleLaw f n

/-- A finite-sample bound for both stages, including the fitted histogram.
No spline inclusion or grid growth assumption is needed for these inequalities. -/
theorem MenuOK.finite (hk : MenuOK K) (hs : ChoosesCV K s) (hf : H1Density f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      Integrable (fun X => sqDist (pooled K s n X) f) (sampleLaw f n) ∧
      Integrable (fun X => ⨅ k, sqDist (linPilot (K n k) X) f) (sampleLaw f n) ∧
      √(∫ X, sqDist (pooled K s n X) f ∂sampleLaw f n) ≤
        √(hindsight f K n) + C * √((Fintype.card (I n):ℝ) / n) ∧
      ∀ G : ℕ, 0 < G → ∀ B : (Fin n → ℝ) → Bins,
        (∀ X, GridFit (pooled K s n X) X G (B X)) → CountableRule B →
        Integrable (fun X => histLoss f X (B X)) (sampleLaw f n) ∧
        √(∫ X, histLoss f X (B X) ∂sampleLaw f n) ≤
          √(∫ X, gridLoss f X G ∂sampleLaw f n) +
            2 * (√(hindsight f K n) + C * √((Fintype.card (I n):ℝ) / n)) := by
  obtain ⟨A,D,hd⟩ := hk.good
  obtain ⟨C,hC,he⟩ := cv_hindsight_min hf A D
  refine ⟨√(32 * (1+C)), by positivity, fun n hn => ?_⟩
  obtain ⟨hi,hmin,hb⟩ := he n hn (K n) (hd n hn) (s n) (hs.level n) (hs.best n)
  have : Nonempty (I n) := ⟨s n 0⟩
  have h0 : 0 ≤ hindsight f K n :=
    integral_nonneg fun _ => le_ciInf fun _ => sqDist_nonneg _ _
  have hp : √(∫ X, sqDist (pooled K s n X) f ∂sampleLaw f n) ≤
      √(hindsight f K n) + √(32 * (1+C)) * √((Fintype.card (I n):ℝ) / n) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine root_regret (integral_nonneg fun _ => sqDist_nonneg _ _) h0 (by positivity)
      (fun d h₁ h₂ => ?_)
    rw [← mul_div_assoc]
    exact hb d h₁ h₂
  refine ⟨hi,hmin,hp,fun G hG B hB hr => ?_⟩
  have hc : ContinuousOn f (Icc 0 1) := by
    have := hf.ac.continuousOn
    rwa [uIcc_of_le zero_le_one] at this
  obtain ⟨hi',hb'⟩ := grid_root_bound hf (by omega : 0 < n) hG (hk.l2 hs n) hi hB
    (hr.measurable_comp (measurable_histLoss_fixed hc))
  exact ⟨hi', hb'.trans (add_le_add_right (mul_le_mul_of_nonneg_left hp (by norm_num)) _)⟩

end OracleCount.SharpRisk
