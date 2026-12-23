module

public import H1Counts.Public
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Two product laws overlap on an event

Two densities f, h on a probability space with mean square distance of order 1/n. An event that has
probability at least 1/2 under the product law of f has a positive amount of common mass of the two
product laws. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform

variable {n : ℕ} {f h : ℝ → ℝ} {μ : Measure ℝ}

/-- The product density. -/
def dens (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ := ∏ i, f (X i)

theorem dens_meas (hf : Measurable f) : Measurable (dens (n := n) f) :=
  Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)

theorem dens_nonneg (hf : ∀ x, 0 ≤ f x) (X : Fin n → ℝ) : 0 ≤ dens f X :=
  Finset.prod_nonneg fun _ _ => hf _

theorem dens_pos (hf : ∀ x, 0 < f x) (X : Fin n → ℝ) : 0 < dens f X :=
  Finset.prod_pos fun _ _ => hf _

theorem bdd_int [IsProbabilityMeasure μ] (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => h x)

theorem dens_int [IsProbabilityMeasure μ] (hf : Measurable f) {C : ℝ} (h0 : ∀ x, 0 ≤ f x)
    (h : ∀ x, f x ≤ C) : Integrable (dens (n := n) f) (Measure.pi fun _ => μ) := by
  refine (integrable_const (C^n)).mono' (dens_meas hf).aestronglyMeasurable
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (dens_nonneg h0 X)]
  refine (Finset.prod_le_prod₀ (fun _ _ => h0 _) fun _ _ => h _).trans_eq (by simp)

theorem dens_integral [SigmaFinite μ] :
    ∫ X, dens (n := n) f X ∂(Measure.pi fun _ => μ) = (∫ x, f x ∂μ)^n := by
  have := integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) f
  rwa [Fintype.card_fin] at this

/-- The law of the sample has the product density. -/
theorem iid_density [IsProbabilityMeasure μ] (hf : Measurable f) {C : ℝ} (h0 : ∀ x, 0 ≤ f x)
    (h : ∀ x, f x ≤ C) : iidLaw (μ.withDensity fun x => ENNReal.ofReal (f x)) n =
      (Measure.pi fun _ => μ).withDensity fun X => ENNReal.ofReal (dens f X) := by
  have hi := bdd_int (μ := μ) hf fun x => (abs_of_nonneg (h0 x)).trans_le (h x)
  have hfin : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have e1 (i : Fin n) : (μ.withDensity fun x => ENNReal.ofReal (f x)) (s i) =
      ENNReal.ofReal (∫ x, (s i).indicator f x ∂μ) := by
    rw [withDensity_apply _ (hs i), integral_indicator (hs i),
      ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ h0)]
  have e2 : (univ.pi s).indicator (dens (n := n) f) = fun X => ∏ i, (s i).indicator f (X i) := by
    funext X
    by_cases hX : X ∈ univ.pi s
    · rw [indicator_of_mem hX]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hX i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hX]
      simp only [mem_pi, mem_univ, true_imp_iff, not_forall] at hX
      obtain ⟨i, hi⟩ := hX
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [← ofReal_integral_eq_lintegral_ofReal (dens_int hf h0 h).integrableOn
      (ae_of_all _ (dens_nonneg h0)), ← integral_indicator (MeasurableSet.univ_pi hs), e2,
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ =>
      integral_nonneg fun x => indicator_nonneg (fun _ _ => h0 _) _]
  exact Finset.prod_congr rfl fun i _ => (e1 i).symm

/-- **Common mass of two product laws.** -/
theorem overlap [IsProbabilityMeasure μ] (hf : Measurable f) (hh : Measurable h)
    (f1 : ∀ x, 1/2 ≤ f x) (f2 : ∀ x, f x ≤ 2) (h1 : ∀ x, 1/2 ≤ h x) (h2 : ∀ x, h x ≤ 2)
    (mf : ∫ x, f x ∂μ = 1) (mh : ∫ x, h x ∂μ = 1) {θ : ℝ}
    (hd : n * ∫ x, (f x - h x)^2 ∂μ ≤ θ) {G : Set (Fin n → ℝ)}
    (hp : 1/2 ≤ ∫ X in G, dens f X ∂(Measure.pi fun _ => μ)) :
    1/(4*(1+Real.exp (2*θ))) ≤ ∫ X in G, min (dens f X) (dens h X) ∂(Measure.pi fun _ => μ) := by
  have f0 (x) : 0 < f x := by linarith [f1 x]
  have h0 (x) : 0 < h x := by linarith [h1 x]
  let r (x : ℝ) := f x ^ 2 / h x
  have hr : Measurable r := (hf.pow_const 2).div hh
  have r0 (x) : 0 ≤ r x := by have := h0 x; simp only [r]; positivity
  have r2 (x) : r x ≤ 8 := by
    simp only [r]; rw [div_le_iff₀ (h0 x)]; nlinarith [f0 x, f2 x, h1 x]
  have if1 := bdd_int (μ := μ) hf fun x => (abs_of_pos (f0 x)).trans_le (f2 x)
  have ih1 := bdd_int (μ := μ) hh fun x => (abs_of_pos (h0 x)).trans_le (h2 x)
  have id : Integrable (fun x => (f x - h x)^2) μ :=
    bdd_int (C := 4) ((hf.sub hh).pow_const 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [f1 x, f2 x, h1 x, h2 x]
  have hr1 : ∫ x, r x ∂μ ≤ 1 + 2 * ∫ x, (f x - h x)^2 ∂μ := by
    have e := integral_mono (bdd_int hr fun x => (abs_of_nonneg (r0 x)).trans_le (r2 x))
      (((if1.const_mul 2).sub ih1).add (id.const_mul 2)) fun x => by
        change f x ^ 2 / h x ≤ 2 * f x - h x + 2 * (f x - h x)^2
        rw [div_le_iff₀ (h0 x)]
        nlinarith [sq_nonneg (f x - h x), h1 x]
    refine e.trans_eq ?_
    have a1 := integral_add ((if1.const_mul 2).sub ih1) (id.const_mul 2)
    have a2 := integral_sub (if1.const_mul 2) ih1
    simp only [Pi.sub_apply, integral_const_mul, mf, mh] at a1 a2
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [a1, a2]; ring
  have hrn : ∫ X, dens (n := n) r X ∂(Measure.pi fun _ => μ) ≤ Real.exp (2*θ) := by
    rw [dens_integral]
    calc _ ≤ (Real.exp (2 * ∫ x, (f x - h x)^2 ∂μ))^n := by
          refine pow_le_pow_left₀ (integral_nonneg r0) (hr1.trans ?_) n
          linarith [Real.add_one_le_exp (2 * ∫ x, (f x - h x)^2 ∂μ)]
      _ = Real.exp (2 * (n * ∫ x, (f x - h x)^2 ∂μ)) := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  set E := Real.exp (2*θ)
  have hE : 0 < E := Real.exp_pos _
  let t := 1/(4*(1+E))
  have ht : 0 < t := by positivity
  set π := Measure.pi fun _ : Fin n => μ
  have jf : Integrable (dens (n := n) f) π := dens_int hf (fun x => (f0 x).le) f2
  have jh : Integrable (dens (n := n) h) π := dens_int hh (fun x => (h0 x).le) h2
  have jr : Integrable (dens (n := n) r) π := dens_int hr r0 r2
  have jm : Integrable (fun X => min (dens (n := n) f X) (dens h X)) π := jf.inf jh
  have hpt (X : Fin n → ℝ) : dens f X ≤
      (1/(4*t)) * min (dens f X) (dens h X) + t * (dens f X + dens r X) := by
    have a := dens_pos f0 X
    have b := dens_pos h0 X
    have e : dens r X = dens f X ^ 2 / dens h X := by
      simp only [dens, r, Finset.prod_div_distrib, Finset.prod_pow]
    set m := min (dens f X) (dens h X)
    have hm : 0 < m := lt_min a b
    have h3 : dens f X ^ 2 / m ≤ dens f X + dens r X := by
      rcases min_choice (dens f X) (dens h X) with h | h
      · simp only [m, h]; rw [pow_two, mul_div_assoc, div_self a.ne', mul_one]
        have := dens_nonneg r0 X; linarith
      · simp only [m, h]; rw [← e]; linarith
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 ht.le))
    have h4 : 1/(4*t)*m + t*(dens f X ^ 2/m) - dens f X = (m - 2*t*dens f X)^2/(4*t*m) := by
      field_simp; ring
    have h5 : 0 ≤ (m - 2*t*dens f X)^2/(4*t*m) := by positivity
    linarith
  have h3 := setIntegral_mono jf.integrableOn
    ((jm.integrableOn.const_mul (1/(4*t))).add ((jf.integrableOn.add jr.integrableOn).const_mul t))
    (s := G) hpt
  have e1 := integral_add (μ := π.restrict G) (jm.integrableOn.const_mul (1/(4*t)))
    ((jf.integrableOn.add jr.integrableOn).const_mul t)
  simp only [Pi.add_apply, integral_const_mul] at h3 e1
  rw [e1] at h3
  have h4 : ∫ X in G, (dens f X + dens r X) ∂π ≤ 1 + E := by
    refine (setIntegral_le_integral (jf.add jr) (ae_of_all _ fun X =>
      add_nonneg (dens_pos f0 X).le (dens_nonneg r0 X))).trans ?_
    have e2 := integral_add jf jr
    simp only [Pi.add_apply] at e2 ⊢
    rw [e2]
    have e3 : ∫ X, dens (n := n) f X ∂π = 1 := by rw [dens_integral, mf, one_pow]
    linarith
  have h5 : t * ∫ X in G, (dens f X + dens r X) ∂π ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left h4 ht.le).trans_eq ?_
    simp only [t]; field_simp
  have h6 : 1/4 ≤ 1/(4*t) * ∫ X in G, min (dens f X) (dens h X) ∂π := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h6
  change t ≤ _
  linarith

end OracleCount.NoUniform
