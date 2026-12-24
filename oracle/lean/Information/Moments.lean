module

public import CountClt.WindowMoments
public import SharpRisk.MassVar
public import Information.Threshold

@[expose] public section

/-! Second and fourth moments of the centered, scaled empirical height of a bin. -/
open MeasureTheory ProbabilityTheory Set
namespace OracleCount.Information
open GeneralPilot SharpRisk

private theorem sum_moments {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} {v : ℝ} (hi : iIndepFun Y P)
    (hm : ∀ a, Measurable (Y a)) (h0 : ∀ a, ∫ w, Y a w ∂P = 0)
    (h2 : ∀ a, ∫ w, Y a w ^ 2 ∂P = v)
    (hb : ∀ a w, |Y a w| ≤ 1) (s : Finset ι) :
    Integrable (fun w => (∑ a ∈ s, Y a w)^2) P ∧
    Integrable (fun w => (∑ a ∈ s, Y a w)^4) P ∧
    (∫ w, (∑ a ∈ s, Y a w)^2 ∂P) = s.card*v ∧
    (∫ w, (∑ a ∈ s, Y a w)^4 ∂P) ≤ 3*(s.card*v)^2 + s.card*v := by
  classical
  have h1 (a) : Integrable (Y a) P :=
    Integrable.of_mem_Icc (-1) 1 (hm a).aemeasurable
      (Filter.Eventually.of_forall fun w => abs_le.mp (hb a w))
  have hi' (a) (k : ℕ) : Integrable (fun w => Y a w ^ k) P :=
    Integrable.of_bound ((hm a).pow_const k).aestronglyMeasurable 1
      (ae_of_all _ fun w => by
        rw [norm_pow,Real.norm_eq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hb a w))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨_, i4, m2, m4⟩ := ih
    have hind : IndepFun (fun w => ∑ b ∈ s, Y b w) (Y a) P := by
      have := hi.indepFun_finsetSum_of_notMem hm ha
      simpa [Finset.sum_fn] using this
    have hsm : Measurable fun w => ∑ b ∈ s, Y b w := Finset.measurable_sum _ fun b _ => hm b
    have m1 : (∫ w, ∑ b ∈ s, Y b w ∂P) = 0 := by
      rw [integral_finsetSum _ fun b _ => h1 b]
      exact Finset.sum_eq_zero fun b _ => h0 b
    obtain ⟨j4, j2, k2, k4⟩ := CLT.indep_four hind hsm.aestronglyMeasurable
      (hm a).aestronglyMeasurable i4 (hi' a 4) m1 (h0 a)
    simp only [Finset.sum_insert ha, add_comm (Y a _), Finset.card_insert_of_notMem ha]
    push_cast
    refine ⟨j2, j4, ?_, ?_⟩
    · rw [k2,m2,h2]; ring
    · have hv : (∫ w, Y a w^4 ∂P) ≤ v := by
        refine (integral_mono (hi' a 4) (hi' a 2) ?_).trans_eq (h2 a)
        intro w
        have hw := pow_le_one₀ (abs_nonneg _) (hb a w) (n := 2)
        rw [sq_abs] at hw
        dsimp
        nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg (Y a w))]
      rw [k4,m2,h2]
      nlinarith [sq_nonneg v]

theorem bin_moments {f : ℝ → ℝ} (hf : H1Density f) {n : ℕ} (hn : 0 < n)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    let m := widthScale n
    let h := r-l
    let p := ∫ x in l..r, f x
    let V := fun X : Fin n → ℝ => m * (sampleMass X l r - p) / h
    let v := p * (1-p) / (m * h^2)
    Integrable (fun X => V X ^ 2) (sampleLaw f n) ∧
    Integrable (fun X => V X ^ 4) (sampleLaw f n) ∧
    (∫ X, V X ^ 2 ∂sampleLaw f n) = v ∧
    (∫ X, V X ^ 4 ∂sampleLaw f n) ≤ 3*v^2 + v/(m^4*h^2) := by
  intro m h p V v
  have := hf.prob
  have hp : (densLaw f).real (Ico l r) = p := by
    rw [← hf.law_ext,densLaw_Ico hf.dens hl hlr.le hr,prim_sub hf.dens.cont]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hlr.le]
    exact fun x hx => ext_eq ⟨hl.trans hx.1,hx.2.trans hr⟩
  let I := (Ico l r).indicator (fun _ : ℝ => (1:ℝ))
  let Y := fun i (X : Fin n → ℝ) => I (X i) - p
  let Q := sampleLaw f n
  have hI : Measurable I := measurable_const.indicator measurableSet_Ico
  have hY (i) : Measurable (Y i) := (hI.comp (measurable_pi_apply i)).sub_const _
  have hind : iIndepFun Y Q :=
    iIndepFun_pi (μ := fun _ : Fin n => densLaw f) (X := fun _ x => I x - p)
      fun _ => (hI.sub_const _).aemeasurable
  have hI01 (x) : I x = 0 ∨ I x = 1 := by
    unfold I; by_cases hy : x ∈ Ico l r <;> simp [hy]
  have hii (i : Fin n) : Integrable (fun X : Fin n → ℝ => I (X i)) Q :=
    Integrable.of_mem_Icc 0 1 (hI.comp (measurable_pi_apply i)).aemeasurable
      (ae_of_all _ fun X => by rcases hI01 (X i) with hh|hh <;> simp [hh])
  have he (i : Fin n) : (∫ X : Fin n → ℝ, I (X i) ∂Q) = p := by
    have heval := measurePreserving_eval (fun _ : Fin n => densLaw f) i
    change (∫ X, (Function.eval i ⁻¹' Ico l r).indicator (fun _ => (1:ℝ)) X ∂Q) = _
    rw [integral_indicator (measurableSet_Ico.preimage (measurable_pi_apply i)),
      setIntegral_const,smul_eq_mul,mul_one]
    exact (heval.measureReal_preimage measurableSet_Ico.nullMeasurableSet).trans hp
  have h0 (i) : (∫ X, Y i X ∂Q) = 0 := by
    unfold Y
    rw [integral_sub (hii i) (integrable_const _),he]; simp
  have h2 (i) : (∫ X, Y i X ^ 2 ∂Q) = p*(1-p) := by
    have e (X) : Y i X ^ 2 = (1-2*p)*I (X i) + p^2 := by
      rcases hI01 (X i) with hh|hh <;> simp only [Y,hh] <;> ring
    simp_rw [e]
    rw [integral_add ((hii i).const_mul _) (integrable_const _),integral_const_mul,he]
    simp only [integral_const, probReal_univ, one_smul]; ring
  have hb (i X) : |Y i X| ≤ 1 := by
    have h1 := hp.symm.trans_le (measureReal_le_one (μ := densLaw f) (s := Ico l r))
    have h0' := hp ▸ (measureReal_nonneg : 0 ≤ (densLaw f).real (Ico l r))
    rcases hI01 (X i) with hh|hh <;> simp only [Y,hh,abs_le] <;> constructor <;> linarith
  obtain ⟨i2,i4,e2,e4⟩ := sum_moments hind hY h0 h2 hb Finset.univ
  simp only [Finset.card_univ,Fintype.card_fin] at e2 e4
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm : 0 < m := by unfold m widthScale; positivity
  have hh : 0 < h := sub_pos.mpr hlr
  have hc : m ^ 3 = n := scale_cube n
  have hs (X : Fin n → ℝ) : V X = (m/(n*h)) * ∑ i, Y i X := by
    unfold V sampleMass Y I
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [indicator_apply,mem_Ico]
    field_simp
  simp_rw [hs,mul_pow]
  refine ⟨i2.const_mul _,i4.const_mul _,?_,?_⟩
  · rw [integral_const_mul,e2]
    unfold v
    rw [← hc]; field_simp
  · rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left e4 (by positivity)).trans
    unfold v
    rw [← hc]
    exact le_of_eq (by field_simp)

/-- A uniform kurtosis bound for cells with at least half an expected
observation and probability at most one half. -/
theorem bin_moments_ratio {f : ℝ → ℝ} (hf : H1Density f) {n : ℕ} (hn : 0 < n)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (h1 : 1/2 ≤ (n:ℝ) * (∫ x in l..r, f x)) (h2 : (∫ x in l..r, f x) ≤ 1/2) :
    let m := widthScale n
    let h := r-l
    let p := ∫ x in l..r, f x
    let V := fun X : Fin n → ℝ => m * (sampleMass X l r - p) / h
    let v := p * (1-p) / (m * h^2)
    Integrable (fun X => V X ^ 2) (sampleLaw f n) ∧
    Integrable (fun X => V X ^ 4) (sampleLaw f n) ∧
    (∫ X, V X ^ 2 ∂sampleLaw f n) = v ∧
    (∫ X, V X ^ 4 ∂sampleLaw f n) ≤ 7*v^2 := by
  intro m h p V v
  obtain ⟨i2,i4,e2,e4⟩ := bin_moments hf hn hl hlr hr
  refine ⟨i2,i4,e2,e4.trans ?_⟩
  change 3*v^2 + v/(m^4*h^2) ≤ 7*v^2
  change 1/2 ≤ (n:ℝ)*p at h1
  change p ≤ 1/2 at h2
  have hm : 0 < m := by unfold m widthScale; positivity
  have hh : 0 < h := sub_pos.mpr hlr
  have hc : m ^ 3 = n := scale_cube n
  have hv : 0 ≤ v := (integral_nonneg (μ := sampleLaw f n) fun x => sq_nonneg (V x)).trans_eq e2
  have hw : 1 ≤ 4 * v * (m^4*h^2) := by
    have hh' : 1/2 ≤ 1-p := by linarith
    have hp := mul_le_mul h1 hh' (by norm_num) (by linarith)
    rw [← hc] at hp
    unfold v
    field_simp
    nlinarith
  have hx : v/(m^4*h^2) ≤ 4*v^2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hw hv]
  linarith

end OracleCount.Information
