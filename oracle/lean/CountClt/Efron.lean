module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # The inequality of Efron and Stein

The variance of a function of independent variables is at most half the sum of the mean squares of
the changes when one variable is drawn again. The proof draws the variables again one after the
other and uses that independent copies can be exchanged. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.CLT

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Exchange the coordinates in s between two configurations. -/
def swapOn (s : Finset ι) (p : (∀ i, Ω i) × (∀ i, Ω i)) : (∀ i, Ω i) × (∀ i, Ω i) :=
  (fun i => if i ∈ s then p.2 i else p.1 i, fun i => if i ∈ s then p.1 i else p.2 i)

omit [DecidableEq ι] in
/-- Pairs of configurations are configurations of pairs. -/
theorem pair_preserving : MeasurePreserving
    (fun z : ∀ i, Ω i × Ω i => ((fun i => (z i).1), fun i => (z i).2))
    (Measure.pi fun i => (μ i).prod (μ i)) ((Measure.pi μ).prod (Measure.pi μ)) := by
  have hm : Measurable (fun z : ∀ i, Ω i × Ω i => ((fun i => (z i).1), fun i => (z i).2)) := by
    fun_prop
  refine ⟨hm, (Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi isPiSystem_pi
    isPiSystem_pi ?_ ?_ ?_).symm⟩
  · exact Measure.FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn
  · exact Measure.FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hs' (i) : MeasurableSet (s i) := hs i (mem_univ i)
    have ht' (i) : MeasurableSet (t i) := ht i (mem_univ i)
    rw [Measure.map_apply hm ((MeasurableSet.univ_pi hs').prod (.univ_pi ht'))]
    have h : (fun z : ∀ i, Ω i × Ω i => ((fun i => (z i).1), fun i => (z i).2)) ⁻¹'
        (univ.pi s ×ˢ univ.pi t) = univ.pi fun i => s i ×ˢ t i := by
      ext z; simp [Set.mem_pi, forall_and]
    rw [h, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    simp

theorem swapOn_preserving (s : Finset ι) : MeasurePreserving (swapOn s)
    ((Measure.pi μ).prod (Measure.pi μ)) ((Measure.pi μ).prod (Measure.pi μ)) := by
  have h1 := measurePreserving_pi (fun i => (μ i).prod (μ i)) (fun i => (μ i).prod (μ i))
    (f := fun i (q : Ω i × Ω i) => if i ∈ s then q.swap else q) (fun i => by
      split_ifs
      · exact Measure.measurePreserving_swap
      · exact .id _)
  have h2 := (pair_preserving μ).comp h1
  have hm : Measurable (swapOn (Ω := Ω) s) := by
    unfold swapOn
    refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun i => ?_) <;>
      split_ifs <;> fun_prop
  refine ⟨hm, ?_⟩
  conv_lhs => rw [← (pair_preserving μ).map_eq]
  rw [Measure.map_map hm (pair_preserving μ).measurable, ← h2.map_eq]
  congr 1
  funext z
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    by_cases h : i ∈ s <;> simp [swapOn, h]

omit [Fintype ι] [∀ i, MeasurableSpace (Ω i)] in
theorem swapOn_comp {s t u : Finset ι} (h : ∀ i, i ∈ u ↔ ¬(i ∈ s ↔ i ∈ t))
    (p : (∀ i, Ω i) × (∀ i, Ω i)) : swapOn s (swapOn t p) = swapOn u p := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    by_cases h1 : j ∈ s <;> by_cases h2 : j ∈ t <;> simp [swapOn, h, h1, h2]

omit [Fintype ι] [∀ i, MeasurableSpace (Ω i)] in
theorem swapOn_singleton (i : ι) (p : (∀ i, Ω i) × (∀ i, Ω i)) :
    (swapOn {i} p).1 = Function.update p.1 i (p.2 i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [swapOn]
  · simp [swapOn, h]

/-- **The inequality of Efron and Stein.** -/
theorem efron_stein {T : (∀ i, Ω i) → ℝ} (hT : MemLp T 2 (Measure.pi μ)) :
    Var[T; Measure.pi μ] ≤ ∑ i, (1/2) * ∫ p, (T p.1 - T (Function.update p.1 i (p.2 i)))^2
      ∂((Measure.pi μ).prod (Measure.pi μ)) := by
  set P := (Measure.pi μ).prod (Measure.pi μ) with hP
  have h0 : MemLp (fun p : (∀ i, Ω i) × (∀ i, Ω i) => T p.1) 2 P :=
    hT.comp_measurePreserving measurePreserving_fst
  -- T after the exchange of the coordinates in s
  let Z (s : Finset ι) (p : (∀ i, Ω i) × (∀ i, Ω i)) : ℝ := T (swapOn s p).1
  have hZ (s) : MemLp (Z s) 2 P := h0.comp_measurePreserving (swapOn_preserving μ s)
  have hZ0 : Z ∅ = fun p => T p.1 := by funext p; simp [Z, swapOn]
  have hZ1 : Z Finset.univ = fun p => T p.2 := by funext p; simp [Z, swapOn]
  have inv (s) (g : (∀ i, Ω i) × (∀ i, Ω i) → ℝ) (hg : AEStronglyMeasurable g P) :
      ∫ p, g (swapOn s p) ∂P = ∫ p, g p ∂P := by
    have h := swapOn_preserving μ s
    conv_rhs => rw [hP, ← h.map_eq]
    exact (integral_map h.aemeasurable (by rw [h.map_eq]; exact hg)).symm
  have mul (s t u) : Integrable (fun p => Z s p * (Z t p - Z u p)) P :=
    (hZ s).integrable_mul ((hZ t).sub (hZ u))
  have sqi (s t) : Integrable (fun p => (Z s p - Z t p)^2) P := ((hZ s).sub (hZ t)).integrable_sq
  -- one more exchange
  have step (s : Finset ι) (i : ι) (hi : i ∉ s) :
      ∫ p, Z ∅ p * (Z s p - Z (insert i s) p) ∂P ≤ 1/2 * ∫ p, (Z ∅ p - Z {i} p)^2 ∂P := by
    have e1 := swapOn_comp (Ω := Ω) (s := s) (t := {i}) (u := insert i s) (by grind)
    have e2 := swapOn_comp (Ω := Ω) (s := insert i s) (t := {i}) (u := s) (by grind)
    have e3 := swapOn_comp (Ω := Ω) (s := {i}) (t := s) (u := insert i s) (by grind)
    have h1 := inv {i} _ (mul ∅ s (insert i s)).aestronglyMeasurable
    have h2 : ∫ p, Z {i} p * (Z (insert i s) p - Z s p) ∂P =
        ∫ p, Z ∅ p * (Z s p - Z (insert i s) p) ∂P := by
      rw [← h1]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [Z, e1, e2]
      simp [swapOn]
    have h3 : ∫ p, (Z s p - Z (insert i s) p)^2 ∂P = ∫ p, (Z ∅ p - Z {i} p)^2 ∂P := by
      rw [← inv s _ (sqi ∅ {i}).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [Z, e3]
      simp [swapOn]
    have h4 : 2 * ∫ p, Z ∅ p * (Z s p - Z (insert i s) p) ∂P =
        ∫ p, (Z ∅ p - Z {i} p) * (Z s p - Z (insert i s) p) ∂P := by
      rw [two_mul]
      nth_rewrite 2 [← h2]
      rw [← integral_add (mul _ _ _) (mul _ _ _)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only; ring
    have h5 : ∫ p, (Z ∅ p - Z {i} p) * (Z s p - Z (insert i s) p) ∂P ≤
        ∫ p, (1/2 * (Z ∅ p - Z {i} p)^2 + 1/2 * (Z s p - Z (insert i s) p)^2) ∂P := by
      refine integral_mono (((hZ _).sub (hZ _)).integrable_mul ((hZ _).sub (hZ _)))
        (((sqi _ _).const_mul _).add ((sqi _ _).const_mul _)) fun p => ?_
      simp only
      nlinarith [sq_nonneg ((Z ∅ p - Z {i} p) - (Z s p - Z (insert i s) p))]
    rw [integral_add ((sqi _ _).const_mul _) ((sqi _ _).const_mul _), integral_const_mul,
      integral_const_mul, h3] at h5
    linarith
  have main (s : Finset ι) : ∫ p, Z ∅ p * (Z ∅ p - Z s p) ∂P ≤
      ∑ i ∈ s, 1/2 * ∫ p, (Z ∅ p - Z {i} p)^2 ∂P := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have h : ∫ p, Z ∅ p * (Z ∅ p - Z (insert i s) p) ∂P =
          ∫ p, Z ∅ p * (Z ∅ p - Z s p) ∂P + ∫ p, Z ∅ p * (Z s p - Z (insert i s) p) ∂P := by
        rw [← integral_add (mul _ _ _) (mul _ _ _)]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only; ring
      linarith [step s i hi]
  have h1 := main Finset.univ
  have h2 : ∫ p, Z ∅ p * (Z ∅ p - Z Finset.univ p) ∂P = Var[T; Measure.pi μ] := by
    rw [variance_eq_sub hT, hZ0, hZ1]
    simp only [mul_sub]
    have hs : Integrable (fun p : (∀ i, Ω i) × (∀ i, Ω i) => T p.1 * T p.1) P :=
      h0.integrable_mul h0
    have hTi := hT.integrable one_le_two
    rw [integral_sub hs (Integrable.mul_prod hTi hTi), integral_prod_mul]
    simp only [← sq]
    rw [hP, integral_fun_fst (fun x => T x ^ 2)]
    simp
  rw [h2] at h1
  refine h1.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [hZ0]
  simp only [Z, swapOn_singleton]

end OracleCount.CLT
