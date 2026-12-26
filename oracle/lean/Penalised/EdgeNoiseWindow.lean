module
public import Penalised.GlueExpected
import Penalised.DKW
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! Second moment of the largest mass error on subintervals of a
deterministic window. A direct count estimate covers sparse windows. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {f : ℝ → ℝ} {n : ℕ} {a b : ℝ}

private theorem edge_law (hf : H1Density f) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (densLaw f).real (Ico a b) = prim (ext f) b - prim (ext f) a := by
  rw [← hf.law_ext, measureReal_def, densLaw, withDensity_apply _ measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico]
  have he : (Ico a b ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] Ioc a b := by
    filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume b] with x hx hx'
    refine ⟨fun h => ⟨h.1.1.lt_of_ne hx.symm, h.1.2.le⟩, fun h => ?_⟩
    exact ⟨⟨h.1.le, h.2.lt_of_ne hx'⟩, ha.trans_lt h.1, h.2.trans hb⟩
  rw [Measure.restrict_congr_set he, ← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall hf.dens.nonneg) hf.dens.cont.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le hab, ← prim_sub hf.dens.cont]

private theorem count_sq {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hn : 0 < n) (hs : n * Q.real (Ico a b) ≤ 1) :
    Integrable (fun X => sampleMass X a b ^ 2) (iidLaw Q n) ∧
      (∫ X, sampleMass X a b ^ 2 ∂iidLaw Q n) ≤ 2 * Q.real (Ico a b) / n := by
  let g := (Ico a b).indicator (fun _ => (1:ℝ))
  let T := ∑ i : Fin n, fun X : Fin n → ℝ => g (X i)
  let μ := iidLaw Q n
  have hg : MemLp g 2 Q := (memLp_const _).indicator measurableSet_Ico.nullMeasurableSet
  have hm (i : Fin n) : MeasurePreserving (fun X : Fin n → ℝ => X i) μ Q :=
    measurePreserving_eval (fun _ => Q) i
  have hi (i : Fin n) : MemLp (fun X => g (X i)) 2 μ := hg.comp_measurePreserving (hm i)
  have ht : MemLp T 2 μ := by
    simp only [T,show (∑ i : Fin n, fun X : Fin n → ℝ => g (X i)) =
      (fun X => ∑ i, g (X i)) by ext; rw [Finset.sum_apply]]
    exact memLp_finsetSum _ (fun i _ => hi i)
  have hmean : (∫ X, T X ∂μ) = n * Q.real (Ico a b) := by
    simp only [T,Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hi i).integrable (by norm_num))]
    have he (i : Fin n) : (∫ X, g (X i) ∂μ) = Q.real (Ico a b) := by
      refine ((hm i).hasLaw.integral_comp hg.aestronglyMeasurable).trans ?_
      simp [g,integral_indicator_const,measurableSet_Ico]
    simp [he]
  have hv : Var[T;μ] ≤ n * Q.real (Ico a b) := by
    have h := variance_sum_pi (ι := Fin n) (X := fun _ => g) (μ := fun _ => Q) (fun _ => hg)
    change Var[T;μ] = _ at h
    rw [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (variance_le_expectation_sq hg.aestronglyMeasurable).trans ?_
    have he : g^2 = g := by
      ext t
      by_cases h : t ∈ Ico a b <;> simp [g,h]
    rw [he]
    simp [g,integral_indicator_const,measurableSet_Ico]
  rw [variance_eq_sub ht,hmean] at hv
  have hc : (∫ X, T X ^ 2 ∂μ) ≤ 2 * (n * Q.real (Ico a b)) := by
    simp only [Pi.pow_apply] at hv
    linarith [mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg n)
      (measureReal_nonneg (μ := Q) (s := Ico a b))) hs]
  have he : (fun X : Fin n → ℝ => sampleMass X a b ^ 2) = fun X => (T X)^2/n^2 := by
    ext X
    simp [sampleMass,div_pow,T,g,Finset.sum_apply,indicator,mem_Ico]
  rw [he]
  refine ⟨ht.integrable_sq.div_const _,?_⟩
  rw [integral_div]
  exact (div_le_div_of_nonneg_right hc (sq_nonneg _)).trans_eq (by field_simp)

open SharpRisk

theorem edge_window : ∃ K : ℝ, 0 < K ∧ ∀ {f : ℝ → ℝ} {a b : ℝ} {n : ℕ},
    H1Density f → 0 ≤ a → a ≤ b → b ≤ 1 → 0 < n →
    ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (iidLaw (densLaw f) n) ∧
      (∫ X, Y X ∂iidLaw (densLaw f) n) ≤ K * (prim (ext f) b - prim (ext f) a) / n ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, a ≤ l → l ≤ r → r ≤ b →
        massErr (ext f) X l r ^ 2 ≤ Y X := by
  obtain ⟨M,hM,hmax⟩ := window_pairs
  let K := 8 + 2 * √M
  have hK : 8 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,by linarith,?_⟩
  intro f a b n hf ha hab hb hn
  have := hf.prob
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : 0 < (n:ℝ) := by positivity
  let Q := densLaw f
  let m := prim (ext f) b - prim (ext f) a
  have hm : 0 ≤ m := sub_nonneg.mpr (hf.dens.mono hab)
  by_cases hbig : 1/2 ≤ m
  · have hi : Integrable (fun X : Fin n → ℝ => discrepancy Q X ^ 2) (iidLaw Q n) := by
      refine (integrable_const 1).mono'
        ((measurable_discrepancy _).pow_const 2).aestronglyMeasurable ?_
      filter_upwards with X
      have h₀ : 0 ≤ discrepancy Q X := kolmogorovSmirnovDist_nonneg _ _
      have h₁ : discrepancy Q X ≤ 1 := kolmogorovSmirnovDist_le_one _ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith
    refine ⟨fun X => 4 * discrepancy Q X ^ 2,fun _ => by positivity,hi.const_mul _,?_,?_⟩
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (discrepancy_second (n := n) Q)
        (by norm_num : (0:ℝ) ≤ 4)).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by change 4 * 1 ≤ K*m; nlinarith) hn'.le
    filter_upwards with X l r hl hlr hr
    unfold massErr
    rw [← edge_law hf (ha.trans hl) (hr.trans hb) hlr,← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (sampleMass_sub_le_discrepancy Q X hlr) 2).trans_eq
      (by ring)
  by_cases hs : n*m ≤ 1
  · obtain ⟨hi,hb'⟩ := count_sq (Q := Q) (a := a) (b := b) hn
      (by unfold Q; rw [edge_law hf ha hb hab]; exact hs)
    rw [show Q.real (Ico a b) = m from edge_law hf ha hb hab] at hb'
    refine ⟨fun X => sampleMass X a b ^ 2 + m^2,fun _ => by positivity,
      hi.add (integrable_const _),?_,?_⟩
    · rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
      apply (add_le_add_left hb' (m^2)).trans
      rw [le_div_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
      change _ ≤ K*m
      linarith [mul_le_mul_of_nonneg_right hs hm,mul_le_mul_of_nonneg_right hK hm]
    filter_upwards with X l r hl hlr hr
    have hu : sampleMass X l r ≤ sampleMass X a b := by
      rw [sampleMass_card,sampleMass_card]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.monotone_filter_right _ fun _ _ hx => Ico_subset_Ico hl hr hx))) hn'.le
    have hv : prim (ext f) r - prim (ext f) l ≤ m :=
      sub_le_sub (hf.dens.mono hr) (hf.dens.mono hl)
    have hw := sub_nonneg.mpr (hf.dens.mono hlr)
    have ht := (mass_bounds X l r).1
    unfold massErr
    nlinarith [pow_le_pow_left₀ ht hu 2,pow_le_pow_left₀ hw hv 2,mul_nonneg ht hw]
  have hn₂ : 2 ≤ n := by
    by_contra! h
    have : n = 1 := by omega
    rw [this,Nat.cast_one,one_mul] at hs
    linarith
  obtain ⟨V,_,hv,hi,hm',hb'⟩ := hmax _ _ hf.dens n hn₂ a b ha hab hb (le_of_not_ge hbig)
  rw [hf.law_ext] at hi hm' hb'
  obtain ⟨hi',hu⟩ := mean_sqrt hi hv (by change 0 ≤ n*m+1; positivity) hm'
  refine ⟨fun X => √(V X)/n^2,fun _ => by positivity,hi'.div_const _,?_,?_⟩
  · rw [integral_div]
    refine (div_le_div_of_nonneg_right hu (sq_nonneg _)).trans ?_
    change √M * (n*m+1) / (n:ℝ)^2 ≤ K*m/n
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)^2),sq,← mul_assoc,div_mul_cancel₀ _ hn'.ne']
    unfold K
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hs) (Real.sqrt_nonneg M),mul_nonneg hn'.le hm]
  filter_upwards [hb'] with X hX l r hl hlr hr
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)^2),mul_comm,← mul_pow]
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul]
  exact hX l r hl hlr hr

end OracleCount.Penalised
