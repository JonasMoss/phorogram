import ShortBins.Swap
import CountClt.Efron
import Mathlib.Tactic

/-! # The fourth moment of the upper deviation of a statistic

The effect of replacing one observation may depend on the new sample and on the old value. The
variance bound is used twice: for the statistic and for the square of its upper deviation. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.ScanCount

variable {n : ℕ}

/-- The new sample and the old value are independent. -/
theorem swap_law (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : Fin n) :
    MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (Function.update p.1 k (p.2 k), p.1 k))
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) ((Measure.pi fun _ => ν).prod ν) := by
  have h1 := CLT.swapOn_preserving (fun _ : Fin n => ν) {k}
  have h2 := (MeasurePreserving.id (Measure.pi fun _ : Fin n => ν)).prod
    (measurePreserving_eval (fun _ : Fin n => ν) k)
  convert h2.comp h1 using 1
  funext p
  simp only [Function.comp, Prod.map, id, CLT.swapOn]
  refine Prod.ext ?_ ?_
  · funext i
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  · simp

theorem stein_pair (ν : Measure ℝ) [IsProbabilityMeasure ν] {Z ψ T : (Fin n → ℝ) → ℝ}
    (hZ : Measurable Z) {M B : ℝ} (hM : ∀ X, |Z X| ≤ M) (hψ : Measurable ψ) (hψ0 : ∀ X, 0 ≤ ψ X)
    {S : Fin n → (Fin n → ℝ) → ℝ → ℝ} (hS : ∀ k, Measurable (Function.uncurry (S k)))
    (h0 : ∀ k X x, 0 ≤ S k X x) (hB : ∀ k X x, ψ X * S k X x ≤ B)
    (hT : ∀ X, ∑ k, ∫ x, S k X x^2 ∂ν ≤ T X) (hTi : Integrable (fun X => ψ X^2*T X) (Measure.pi fun _ => ν))
    (h : ∀ k X y, Z (Function.update X k y) - Z X ≤
      ψ (Function.update X k y) * S k (Function.update X k y) (X k)) :
    variance Z (Measure.pi fun _ => ν) ≤ ∫ X, ψ X^2*T X ∂(Measure.pi fun _ => ν) := by
  set P := Measure.pi (fun _ : Fin n => ν)
  have hm (k) : Measurable fun q : (Fin n → ℝ) × ℝ => (ψ q.1 * S k q.1 q.2)^2 :=
    ((hψ.comp measurable_fst).mul (hS k)).pow_const 2
  have hnn (k) (X) (x) : 0 ≤ ψ X * S k X x := mul_nonneg (hψ0 X) (h0 k X x)
  have hi (k) : Integrable (fun q : (Fin n → ℝ) × ℝ => (ψ q.1 * S k q.1 q.2)^2) (P.prod ν) := by
    refine Integrable.of_bound (hm k).aestronglyMeasurable (B^2) (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hnn _ _ _) (hB _ _ _) 2
  have h1 : ∀ k, ∫ p, (max (Z (Function.update p.1 k (p.2 k)) - Z p.1) 0)^2 ∂(P.prod P) ≤
      ∫ X, ψ X^2*∫ x, S k X x^2 ∂ν ∂P := fun k => by
    have hp := swap_law (n := n) ν k
    have e : ∫ q, (ψ q.1 * S k q.1 q.2)^2 ∂(P.prod ν) = ∫ p, (ψ (Function.update p.1 k (p.2 k)) *
        S k (Function.update p.1 k (p.2 k)) (p.1 k))^2 ∂(P.prod P) := by
      have := integral_map (μ := P.prod P) hp.measurable.aemeasurable (hm k).aestronglyMeasurable
      rwa [hp.map_eq] at this
    have e2 : ∫ q, (ψ q.1 * S k q.1 q.2)^2 ∂(P.prod ν) = ∫ X, ψ X^2*∫ x, S k X x^2 ∂ν ∂P := by
      rw [integral_prod _ (hi k)]
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      simp only [mul_pow]; rw [integral_const_mul]
    rw [← e2, e]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (hp.integrable_comp_of_integrable (hi k)) (ae_of_all _ fun p => ?_)
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (h _ _ _) (hnn _ _ _)) 2
  have hi2 (k) : Integrable (fun X => ψ X^2*∫ x, S k X x^2 ∂ν) P := by
    refine (hi k).integral_prod_left.congr (ae_of_all _ fun X => ?_)
    simp only [mul_pow]; rw [integral_const_mul]
  refine (SampleMenu.efron_stein ν hZ hM).trans ((Finset.sum_le_sum fun k _ => h1 k).trans ?_)
  rw [← integral_finsetSum _ fun k _ => hi2 k]
  refine integral_mono (integrable_finsetSum _ fun k _ => hi2 k) hTi fun X => ?_
  simp only
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hT X) (sq_nonneg _)

/-- **The fourth moment.** The sum of the squared effects is at most v outside the set E, and at
most v + V in E. -/
theorem fourth (ν : Measure ℝ) [IsProbabilityMeasure ν] {Z : (Fin n → ℝ) → ℝ}
    (hZ : Measurable Z) {M v V s : ℝ} (hM : ∀ X, |Z X| ≤ M) (hv : 0 ≤ v) (hV : 0 ≤ V)
    {S : Fin n → (Fin n → ℝ) → ℝ → ℝ} (hS : ∀ k, Measurable (Function.uncurry (S k)))
    (h0 : ∀ k X x, 0 ≤ S k X x) (hs : ∀ k X x, S k X x ≤ s)
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E)
    (hT : ∀ X, ∑ k, ∫ x, S k X x^2 ∂ν ≤ v + V*E.indicator 1 X)
    (h : ∀ k X y, Z (Function.update X k y) - Z X ≤ S k (Function.update X k y) (X k)) :
    ∫ X, (max (Z X - ∫ X', Z X' ∂(Measure.pi fun _ => ν)) 0)^4 ∂(Measure.pi fun _ => ν) ≤
      5*(v + (1+4*M^2)*V*(Measure.pi fun _ : Fin n => ν).real E)^2 +
        16*M^2*V*(Measure.pi fun _ : Fin n => ν).real E := by
  set P := Measure.pi (fun _ : Fin n => ν)
  set m := ∫ X', Z X' ∂P with hm
  set e := P.real E
  have he : 0 ≤ e := measureReal_nonneg
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => 0)
  have hZi : Integrable Z P := Integrable.of_bound hZ.aestronglyMeasurable M (ae_of_all _ hM)
  have hmM : |m| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := Z) (C := M) (ae_of_all _ hM)
    simpa using this
  have hEi : Integrable (E.indicator (1 : (Fin n → ℝ) → ℝ)) P := (integrable_const (1:ℝ)).indicator hE
  have hind : ∀ X, 0 ≤ E.indicator (1 : (Fin n → ℝ) → ℝ) X := fun X => indicator_nonneg (fun _ _ => zero_le_one) _
  set D := fun X => max (Z X - m) 0 with hD
  have hDm : Measurable D := (hZ.sub_const m).max measurable_const
  have hD0 : ∀ X, 0 ≤ D X := fun X => le_max_right _ _
  have hD1 : ∀ X, D X ≤ 2*M := fun X => max_le (by
    linarith [(abs_le.mp (hM X)).2, (abs_le.mp hmM).1]) (by linarith)
  have hs0 (X) (hn : Nonempty (Fin n)) : 0 ≤ s := (h0 hn.some X 0).trans (hs _ _ _)
  -- the variance
  have v1 : variance Z P ≤ v + V*e := by
    have := stein_pair ν hZ hM (ψ := fun _ => 1) (B := s) measurable_const (fun _ => zero_le_one) hS h0
      (fun k X x => by rw [one_mul]; exact hs k X x) hT
      (by simpa using (integrable_const v).add (hEi.const_mul V)) (fun k X y => by rw [one_mul]; exact h k X y)
    refine this.trans (le_of_eq ?_)
    simp only [one_pow, one_mul]
    rw [integral_add (integrable_const v) (hEi.const_mul V), integral_const_mul, integral_indicator_one hE]
    simp [P, e]
  have hDi (j : ℕ) : Integrable (fun X => D X^j) P :=
    Integrable.of_bound (hDm.pow_const j).aestronglyMeasurable ((2*M)^j) (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (pow_nonneg (hD0 X) j)]; exact pow_le_pow_left₀ (hD0 X) (hD1 X) j)
  have v2 : ∫ X, D X^2 ∂P ≤ v + V*e := by
    refine le_trans ?_ v1
    rw [variance_eq_integral hZ.aemeasurable]
    refine integral_mono (hDi 2) (Integrable.of_bound ((hZ.sub_const m).pow_const 2).aestronglyMeasurable
      ((2*M)^2) (ae_of_all _ fun X => ?_)) fun X => ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
      linarith [hM X]
    · change (max (Z X - m) 0)^2 ≤ (Z X - m)^2
      rcases le_total (Z X - m) 0 with h' | h'
      · rw [max_eq_right h']; nlinarith [sq_nonneg (Z X - m)]
      · rw [max_eq_left h']
  -- the variance of the square
  have hTi : Integrable (fun X => (2*D X)^2*(v + V*E.indicator 1 X)) P := by
    refine Integrable.of_bound (((hDm.const_mul 2).pow_const 2).mul
      (((measurable_one.indicator hE).const_mul V).const_add v)).aestronglyMeasurable
      ((2*(2*M))^2*(v+V)) (ae_of_all _ fun X => ?_)
    have h1 := hind X
    have h2 : E.indicator (1 : (Fin n → ℝ) → ℝ) X ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) _
    have h3 := hD0 X
    have h4 : 0 ≤ v + V*E.indicator (1 : (Fin n → ℝ) → ℝ) X := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    · exact hD1 X
    · exact mul_le_of_le_one_right hV h2
  have v3 : variance (fun X => D X^2) P ≤ 4*v*(v+V*e) + 16*M^2*V*e := by
    refine (stein_pair ν (hDm.pow_const 2) (M := (2*M)^2) (fun X => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hD0 X) (hD1 X) 2) (ψ := fun X => 2*D X)
      (B := 2*(2*M)*s) (hDm.const_mul 2) (fun X => by have := hD0 X; positivity) hS h0 (fun k X x => by
        have := hD0 X; have := h0 k X x; have := hD1 X; have := hs k X x
        gcongr) hT hTi ?_).trans ?_
    · intro k X y
      have h1 := h k X y
      have h2 := h0 k (Function.update X k y) (X k)
      set a := Z (Function.update X k y) - m with ha
      set b := Z X - m with hb
      set t := S k (Function.update X k y) (X k)
      have h3 : a - b ≤ t := by linarith
      change (max a 0)^2 - (max b 0)^2 ≤ 2*max a 0*t
      rcases le_total a 0 with h' | h'
      · rw [max_eq_right h']; nlinarith [sq_nonneg (max b 0)]
      · rw [max_eq_left h']
        have h4 : a - max b 0 ≤ t := by linarith [le_max_left b 0]
        nlinarith [sq_nonneg (a - max b 0), mul_le_mul_of_nonneg_left h4 h']
    · have hi1 := (hDi 2).const_mul (4*v)
      have hi2 := hEi.const_mul (16*M^2*V)
      have h1 : ∫ X, (2*D X)^2*(v + V*E.indicator 1 X) ∂P ≤
          ∫ X, (4*v*D X^2 + 16*M^2*V*E.indicator 1 X) ∂P := by
        refine integral_mono hTi (hi1.add hi2) fun X => ?_
        have h2 : D X^2 ≤ (2*M)^2 := pow_le_pow_left₀ (hD0 X) (hD1 X) 2
        have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hV (hind X))
        simp only
        linarith
      refine h1.trans ?_
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_indicator_one hE]
      have := mul_le_mul_of_nonneg_left v2 (show 0 ≤ 4*v by positivity)
      change _ + 16*M^2*V*e ≤ _
      linarith
  have v4 : ∫ X, D X^4 ∂P = variance (fun X => D X^2) P + (∫ X, D X^2 ∂P)^2 := by
    have h1 : MemLp (fun X => D X^2) 2 P := MemLp.of_bound (hDm.pow_const 2).aestronglyMeasurable ((2*M)^2)
      (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hD0 X) (hD1 X) 2)
    rw [variance_eq_sub h1]
    have : ∫ X, D X^4 ∂P = ∫ X, ((fun X => D X^2)^2) X ∂P := by
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      simp only [Pi.pow_apply]; ring
    rw [this]; ring
  rw [v4]
  have h5 : 0 ≤ ∫ X, D X^2 ∂P := integral_nonneg fun X => sq_nonneg _
  have h6 := pow_le_pow_left₀ h5 v2 2
  have h7 : v + V*e ≤ v + (1+4*M^2)*V*e := by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg M) hV) he]
  have h8 : 0 ≤ V*e := by positivity
  have h9 := pow_le_pow_left₀ (by positivity) h7 2
  nlinarith

end OracleCount.ScanCount
