module
public import GridCounts.CostVisit
import Mathlib.Tactic

/-! # A uniform second moment for the sample count factor

For oracle/notes/ratio-one-general.md, §5, step 1, (5.1). Divide the
maximal knot count by the fifth root of the natural resolution. One
bound works for every lattice offset and all windows of length at
most 2R in natural units.
-/

open MeasureTheory Set Real Filter Asymptotics
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem step_budget_moment {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {T G : ℕ → ℝ} {D E β₀ R : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hβ : 0 ≤ β₀) (_hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ {a l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ 1 →
      BoundedSlope l r E f → T n*(r-l) ≤ 2*R →
      Integrable (fun X => stepBudget n (T n) (G n) a l r D β₀ X ^ 2) (iidLaw (densLaw f) n) ∧
      (∫ X, stepBudget n (T n) (G n) a l r D β₀ X ^ 2 ∂iidLaw (densLaw f) n) ≤ C := by
  obtain ⟨C,hC,hcount⟩ := sample_count_interval (β₀ := β₀+1) hf hp h hsmall hD hE (by positivity)
  refine ⟨2*(1+((1+2*R)*C)^2),by positivity,?_⟩
  filter_upwards [h.root,h.size,hcount] with n ht hG hn
  intro a l r hl hlr hr hs hw
  obtain ⟨hint,hbound⟩ := hn (a := a) hl hlr hr hs
  let V := visitMax n (T n) (G n) a l r D (β₀+1)
  let u := (G n/T n)^((1:ℝ)/5)
  let B := stepBudget n (T n) (G n) a l r D β₀
  have hu : 0 < u := by unfold u; positivity
  have hd (X : Fin n → ℝ) : B X ^ 2 ≤ 2*(1 + V X ^ 2 / u^2) := by
    change (1+V X/u)^2 ≤ _
    simpa only [one_pow,div_pow] using (add_sq_le (a := 1) (b := V X/u))
  have hi := ((integrable_const (1:ℝ)).add (hint.div_const (u^2))).const_mul (2:ℝ)
  have hm : Measurable B := measurable_stepBudget hG
  have hb : Integrable (fun X => B X ^ 2) (iidLaw (densLaw f) n) := by
    refine hi.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall ?_)
    intro X
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hd X
  refine ⟨hb,(integral_mono hb hi hd).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (integrable_const _) (hint.div_const _),
    integral_const,probReal_univ,one_smul,integral_div]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by norm_num)
  rw [div_le_iff₀ (by positivity),← mul_pow]
  have hw' : 0 ≤ T n*(r-l) := mul_nonneg ht.le (sub_nonneg.mpr hlr)
  refine hbound.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (add_le_add_right hw _) (by positivity)

end OracleCount.GridCone
