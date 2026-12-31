import HoldOut.Pick
import HoldOut.Tall
import CountCurve.Regret
import CountCurve.Exists

/-! # Plain hold-out for the number of bins

The sample is split into a training and a validation part. Histograms with k bins of width at least w
are fitted to the training part, for every k. The rule takes the k with the least validation score. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.HoldOut
open BinNumber FrequencyRule SharpRisk GeneralPilot CountCurve

variable {f : ℝ → ℝ} {n b v : ℕ} {F w τ : ℝ}

/-- The training part and the validation part of a sample X. The map s says which observations go
where. -/
def train (s : Fin b ⊕ Fin v → Fin n) (X : Fin n → ℝ) : Fin b → ℝ := fun i => X (s (.inl i))
def valid (s : Fin b ⊕ Fin v → Fin n) (X : Fin n → ℝ) : Fin v → ℝ := fun i => X (s (.inr i))

/-- The least squares score on the data Z of the histogram with bins B fitted to the data Y:
∫ g² - 2 (mean of g over Z). -/
def validScore (Y : Fin b → ℝ) (Z : Fin v → ℝ) (B : Bins) : ℝ :=
  (∫ x in (0:ℝ)..1, histogram Y B x^2) - 2*((∑ i, histogram Y B (Z i))/v)

/-- **The rule.** The number of bins K minimises the validation score of the training fits a k. -/
structure Rule (a : ∀ k : Numbers w, (Fin b → ℝ) → Fin (k + 1) → ℝ) (s : Fin b ⊕ Fin v → Fin n)
    (K : (Fin n → ℝ) → Numbers w) : Prop where
  meas : ∀ k, MeasurableSet {X | K X = k}
  best : ∀ X k, validScore (train s X) (valid s X) (cutBins (a (K X) (train s X))) ≤
    validScore (train s X) (valid s X) (cutBins (a k (train s X)))

/-- The parts of a sample are independent samples. -/
theorem split_law (h : H1Density f) {s : Fin b ⊕ Fin v → Fin n} (hs : Function.Injective s) :
    MeasurePreserving (fun X => (train s X, valid s X)) (sampleLaw f n)
      ((sampleLaw f b).prod (sampleLaw f v)) := by
  have := h.prob
  have h1 : iIndepFun (fun i (X : Fin n → ℝ) => X i) (Measure.pi fun _ : Fin n => densLaw f) :=
    iIndepFun_pi (μ := fun _ : Fin n => densLaw f) (X := fun _ x => x) fun _ => aemeasurable_id
  have h3 := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (s i)).aemeasurable)).mp (h1.precomp hs)
  have h5 : MeasurePreserving (fun (X : Fin n → ℝ) i => X (s i)) (Measure.pi fun _ : Fin n => densLaw f)
      (Measure.pi fun _ => densLaw f) := ⟨by fun_prop, by
    refine h3.trans ?_
    congr 1; funext i
    exact (measurePreserving_eval (fun _ : Fin n => densLaw f) (s i)).map_eq⟩
  exact (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin b ⊕ Fin v => ℝ) (fun _ => densLaw f)).comp h5

/-- The histogram is measurable in the sample and the point together. -/
theorem hist_joint {k : ℕ} {c : (Fin b → ℝ) → Fin (k+1) → ℝ} (hc : Measurable c)
    (h : ∀ Y, BinNumber.Cuts (c Y)) :
    Measurable (Function.uncurry fun Y x => histogram Y (cutBins (c Y)) x) := by
  have hj (j) : Measurable fun X => c X j := (measurable_pi_apply j).comp hc
  have e : (Function.uncurry fun X x => histogram X (cutBins (c X)) x) =
      fun p : (Fin b → ℝ) × ℝ => ∑ j : Fin k, (Ico (c p.1 j.castSucc) (c p.1 j.succ)).indicator
        (fun _ => sampleHeight p.1 (c p.1 j.castSucc) (c p.1 j.succ)) p.2 := by
    funext p
    exact (h p.1).sum fun e => (Ico e.1 e.2).indicator (fun _ => sampleHeight p.1 e.1 e.2) p.2
  rw [e]
  refine Finset.measurable_sum _ fun j _ => ?_
  simp only [indicator_apply]
  refine Measurable.ite ((measurableSet_le ((hj _).comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd ((hj _).comp measurable_fst))) ?_ measurable_const
  exact ((mass_meas (hj _) (hj _)).div ((hj _).sub (hj _))).comp measurable_fst

theorem ext_int (h : H1Density f) {g : ℝ → ℝ} (hg : MemLp g 2 unitVol) :
    (∫ x, g x ∂densLaw f = ∫ x in (0:ℝ)..1, g x*ext f x) ∧
    IntervalIntegrable (fun x => g x^2) volume 0 1 ∧ IntervalIntegrable (fun x => g x*ext f x) volume 0 1 ∧
    IntervalIntegrable (fun x => ext f x^2) volume 0 1 := by
  have h2 : MemLp (ext f) 2 unitVol := by
    obtain ⟨A, hA⟩ := density_bound h
    exact MemLp.of_bound h.dens.cont.aestronglyMeasurable A (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (h.dens.nonneg x)]; exact hA x)
  refine ⟨by rw [← h.law_ext, law_integral h.dens], ?_, ?_, (h.dens.cont.pow 2).intervalIntegrable _ _⟩ <;>
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  · exact hg.integrable_sq
  · exact hg.integrable_mul h2

/-- The validation score is the loss plus the error of a mean, up to a common term. -/
theorem valid_eq (h : H1Density f) (Y : Fin b → ℝ) (Z : Fin v → ℝ) (B : Bins) :
    validScore Y Z B = histLoss f Y B - (∫ x in (0:ℝ)..1, ext f x^2) - 2*err (densLaw f) (histogram Y B) Z := by
  obtain ⟨e1, i1, i2, i3⟩ := ext_int h (histogram_memLp Y B)
  have e2 : histLoss f Y B = (∫ x in (0:ℝ)..1, histogram Y B x^2) - 2*(∫ x in (0:ℝ)..1, histogram Y B x*ext f x) +
      ∫ x in (0:ℝ)..1, ext f x^2 := by
    rw [← histLoss_ext f]
    change ∫ x in (0:ℝ)..1, (histogram Y B x - ext f x)^2 = _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 (i2.const_mul 2),
      ← intervalIntegral.integral_add (i1.sub (i2.const_mul 2)) i3]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [validScore, err, e1, e2]; ring

/-- The variance of a difference of two histograms. -/
theorem diff_var (h : H1Density f) (hF : ∀ x, ext f x ≤ F) (Y : Fin b → ℝ) (B C : Bins) :
    ∫ x, (histogram Y B x - histogram Y C x)^2 ∂densLaw f ≤ 2*F*(histLoss f Y B + histLoss f Y C) := by
  have hF0 : 0 ≤ F := (h.dens.nonneg 0).trans (hF 0)
  have h2 : ∀ B, MemLp (fun x => histogram Y B x - ext f x) 2 unitVol := fun B => by
    obtain ⟨A, hA⟩ := density_bound h
    exact (histogram_memLp Y B).sub (MemLp.of_bound h.dens.cont.aestronglyMeasurable A (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (h.dens.nonneg x)]; exact hA x))
  have h3 : ∀ B, IntervalIntegrable (fun x => (histogram Y B x - ext f x)^2) volume 0 1 := fun B => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]; exact (h2 B).integrable_sq
  have e : ∀ B, histLoss f Y B = ∫ x in (0:ℝ)..1, (histogram Y B x - ext f x)^2 := fun B => by
    rw [← histLoss_ext f]; rfl
  rw [← h.law_ext, law_integral h.dens, e, e, ← intervalIntegral.integral_add (h3 B) (h3 C),
    ← intervalIntegral.integral_const_mul]
  have i0 := ((h3 B).add (h3 C)).const_mul (2*F)
  have key : ∀ x, (histogram Y B x - histogram Y C x)^2*ext f x ≤
      2*F*((histogram Y B x - ext f x)^2 + (histogram Y C x - ext f x)^2) := fun x => by
    nlinarith [mul_nonneg (sub_nonneg.mpr (hF x)) (sq_nonneg (histogram Y B x - histogram Y C x)),
      mul_nonneg hF0 (sq_nonneg ((histogram Y B x - ext f x) + (histogram Y C x - ext f x)))]
  refine intervalIntegral.integral_mono_on zero_le_one (i0.mono_fun ?_ (ae_of_all _ fun x => ?_)) i0 fun x _ => key x
  · exact ((((histogram_meas Y B).sub (histogram_meas Y C)).pow_const 2).mul
      h.dens.cont.measurable).aestronglyMeasurable
  · dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (h.dens.nonneg x))]
    exact (key x).trans (le_abs_self _)

end OracleCount.HoldOut
