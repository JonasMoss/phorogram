module

public import H1Counts.Bound
public import H1Counts.Public
public import H1Counts.Local
public import Mathlib.Probability.Moments.Variance

/-! Risk of equal bins, and the upper bound for the largest optimal count. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g : ℝ → ℝ} {n : ℕ}

theorem Dens.mass_var (hD : Dens f g) (hn : 0 < n) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : Integrable (fun X => massErr f X l r ^ 2) (iidLaw (densLaw f) n) ∧
      (∫ X, massErr f X l r ^ 2 ∂iidLaw (densLaw f) n) ≤ (prim f r - prim f l)/n := by
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let p := prim f r - prim f l
  have hp : 0 ≤ p := sub_nonneg.mpr (hD.mono hlr)
  let I := (Ico l r).indicator (fun _ : ℝ => (1:ℝ))
  have hIi : Integrable I (densLaw f) := (integrable_const 1).indicator measurableSet_Ico
  have hIp : (∫ x, I x ∂densLaw f) = p := by
    unfold I
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, densLaw, withDensity_apply _ measurableSet_Ico,
      Measure.restrict_restrict measurableSet_Ico]
    have h1 : (Ico l r ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] Ioc l r := by
      have h2 : ∀ᵐ x : ℝ, x ≠ l := Measure.ae_ne volume l
      have h3 : ∀ᵐ x : ℝ, x ≠ r := Measure.ae_ne volume r
      filter_upwards [h2, h3] with x hx hx'
      refine ⟨fun h => ⟨h.1.1.lt_of_ne hx.symm, h.1.2.le⟩, fun h => ?_⟩
      exact ⟨⟨h.1.le, h.2.lt_of_ne hx'⟩, hl.trans_lt h.1, h.2.trans hr⟩
    rw [Measure.restrict_congr_set h1, ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall hD.nonneg) hD.cont.aestronglyMeasurable,
      ← intervalIntegral.integral_of_le hlr, ← prim_sub hD.cont]
  let Y := fun x => I x - p
  have hYm : Measurable Y := (measurable_const.indicator measurableSet_Ico).sub_const p
  have hI01 (x) : I x = 0 ∨ I x = 1 := by
    unfold I; by_cases h : x ∈ Ico l r <;> simp [h]
  have hY2 : MemLp Y 2 (densLaw f) := MemLp.of_bound hYm.aestronglyMeasurable (1+p)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_le]
      rcases hI01 x with h | h <;> simp only [Y, h] <;> constructor <;> linarith)
  have hY0 : (∫ x, Y x ∂densLaw f) = 0 := by
    unfold Y; rw [integral_sub hIi (integrable_const _), hIp]; simp
  have hvar : ProbabilityTheory.variance Y (densLaw f) ≤ p := by
    rw [ProbabilityTheory.variance_of_integral_eq_zero hYm.aemeasurable hY0]
    have h1 (x) : Y x ^ 2 = (1-2*p)*I x + p^2 := by
      rcases hI01 x with h | h <;> simp only [Y, h] <;> ring
    simp_rw [h1]
    rw [integral_add (hIi.const_mul _) (integrable_const _), integral_const_mul, hIp]
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg p]
  have hsum (X : Fin n → ℝ) : massErr f X l r = (∑ i, Y (X i))/n := by
    unfold massErr sampleMass Y I
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hn'.ne']
    simp only [indicator_apply, mem_Ico]; rfl
  have hLp (i : Fin n) : MemLp (fun X : Fin n → ℝ => Y (X i)) 2 (iidLaw (densLaw f) n) :=
    hY2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => densLaw f) i)
  have hLs : MemLp (∑ i, fun X : Fin n → ℝ => Y (X i)) 2 (iidLaw (densLaw f) n) :=
    memLp_finsetSum' _ fun i _ => hLp i
  have hv := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin n => densLaw f)
    (X := fun _ => Y) fun _ => hY2
  have hmean : (∫ X, (∑ i, fun X : Fin n → ℝ => Y (X i)) X ∂iidLaw (densLaw f) n) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hLp i).integrable (by norm_num)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := measurePreserving_eval (fun _ : Fin n => densLaw f) i
    rw [← hY0]
    conv_rhs => rw [← h1.map_eq]
    rw [integral_map h1.measurable.aemeasurable hYm.aestronglyMeasurable]; rfl
  change ProbabilityTheory.variance (∑ i, fun X : Fin n → ℝ => Y (X i)) (iidLaw (densLaw f) n) = _ at hv
  rw [ProbabilityTheory.variance_of_integral_eq_zero hLs.aemeasurable hmean] at hv
  have hs2 := hLs.integrable_sq
  simp only [Finset.sum_apply] at hv hs2
  simp_rw [hsum, div_pow]
  refine ⟨hs2.div_const _, ?_⟩
  rw [integral_div, hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_le_div_iff₀ (by positivity) hn']
  have := mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ (n:ℝ)*n)
  change (n:ℝ)*_*n ≤ p*(n:ℝ)^2
  linarith

theorem Dens.cheap (hD : Dens f g) {T : ℝ} (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) :
    ∃ D : (Fin n → ℝ) → ℝ, Integrable D (iidLaw (densLaw f) n) ∧
      (∫ X, D X ∂iidLaw (densLaw f) n) ≤ ((∫ x in (0:ℝ)..1, g x ^ 2) + 2)*T ∧
      ∀ X, ∃ C, FreePartition C ∧ (n:ℝ)*lossOf f X C ≤ D X := by
  have := hD.prob
  have hT0 : 0 < T := by linarith
  have hn' : (0:ℝ) < n := by rw [hn]; positivity
  have hn0 : 0 < n := by exact_mod_cast hn'
  obtain ⟨N, hN⟩ : ∃ N, ⌈T⌉₊ = N+1 := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hT0).ne'
  have hN1 : T ≤ (N+1:ℕ) := by rw [← hN]; exact Nat.le_ceil T
  have hN2 : ((N+1:ℕ):ℝ) ≤ 2*T := by
    rw [← hN]; linarith [Nat.ceil_lt_add_one hT0.le]
  have hNp : (0:ℝ) < (N+1:ℕ) := by linarith
  let G := ∫ x in (0:ℝ)..1, g x ^ 2
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  let w : ℝ := 1/(N+1:ℕ)
  have hw : 0 < w := by positivity
  have e : 0+(N+1:ℕ)*w = 1 := by unfold w; field_simp; simp
  have hcell (i : ℕ) (hi : i ∈ Finset.range (N+1)) :
      0 ≤ 0+(i:ℝ)*w ∧ 0+(i:ℝ)*w ≤ 0+(i+1:ℕ)*w ∧ 0+(i+1:ℕ)*w ≤ 1 := by
    have hi1 : ((i+1:ℕ):ℝ) ≤ (N+1:ℕ) := by exact_mod_cast Finset.mem_range.mp hi
    have h3 : 0 ≤ (i:ℝ)*w := by positivity
    refine ⟨by linarith, by push_cast; nlinarith, ?_⟩
    rw [← e]; have := mul_le_mul_of_nonneg_right hi1 hw.le; linarith
  have hv (i : ℕ) (hi : i ∈ Finset.range (N+1)) :=
    hD.mass_var hn0 (hcell i hi).1 (hcell i hi).2.1 (hcell i hi).2.2
  let D (X : Fin n → ℝ) := (n:ℝ)*(w^2*G +
    ∑ i ∈ Finset.range (N+1), massErr f X (0+i*w) (0+(i+1:ℕ)*w)^2/w)
  have hs : Integrable (fun X : Fin n → ℝ => ∑ i ∈ Finset.range (N+1),
      massErr f X (0+i*w) (0+(i+1:ℕ)*w)^2/w) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun i hi => (hv i hi).1.div_const w
  refine ⟨D, ((integrable_const _).add hs).const_mul _, ?_, fun X => ?_⟩
  · unfold D
    rw [integral_const_mul, integral_add (integrable_const _) hs, integral_const, probReal_univ,
      one_smul, integral_finsetSum _ fun i hi => (hv i hi).1.div_const w]
    have h1 : (∑ i ∈ Finset.range (N+1), ∫ X, massErr f X (0+i*w) (0+(i+1:ℕ)*w)^2/w
        ∂iidLaw (densLaw f) n) ≤ 1/n/w := by
      have h2 : ∀ i ∈ Finset.range (N+1), (∫ X, massErr f X (0+i*w) (0+(i+1:ℕ)*w)^2/w
          ∂iidLaw (densLaw f) n) ≤ (prim f (0+(i+1:ℕ)*w) - prim f (0+(i:ℕ)*w))/(n*w) := by
        intro i hi
        rw [integral_div, ← div_div]
        exact div_le_div_of_nonneg_right (hv i hi).2 hw.le
      refine (Finset.sum_le_sum h2).trans_eq ?_
      rw [← Finset.sum_div, Finset.sum_range_sub (fun i : ℕ => prim f (0+(i:ℕ)*w)), e, hD.prim_one]
      simp only [Nat.cast_zero, zero_mul, add_zero, prim_zero, sub_zero]
      rw [div_div]
    have h3 : (n:ℝ)*(1/n/w) = (N+1:ℕ) := by unfold w; field_simp
    have h4 : (n:ℝ)*(w^2*G) ≤ T*G := by
      have h5 : w ≤ 1/T := one_div_le_one_div_of_le hT0 hN1
      calc (n:ℝ)*(w^2*G) ≤ (n:ℝ)*((1/T)^2*G) := by gcongr
        _ = T*G := by rw [hn]; field_simp
    have h6 := mul_le_mul_of_nonneg_left h1 hn'.le
    rw [h3] at h6
    rw [mul_add]
    change _ ≤ (G+2)*T
    linarith
  · obtain ⟨C, hC, -, hl⟩ := hD.equal_patch X 0 hw N
    rw [e] at hC hl
    exact ⟨C, ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩, mul_le_mul_of_nonneg_left hl hn'.le⟩

theorem Dens.upper (hD : Dens f g) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (∫ X, hiCount f X ∂iidLaw (densLaw f) n) ≤ C*(n:ℝ)^(2/3:ℝ) := by
  have := hD.prob
  obtain ⟨C, hC, h⟩ := hD.majorant
  let G := ∫ x in (0:ℝ)..1, g x ^ 2
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  refine ⟨C+24*(G+3)+2, by positivity, fun n => ?_⟩
  obtain ⟨hT0, hn, he⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ)
  rw [← he]
  have hi := (hD.counts_integrable n).2
  by_cases hT : 2 ≤ T
  · have hn' : (0:ℝ) < n := by rw [hn]; positivity
    obtain ⟨V, hVi, hVe, hV⟩ := h n T hT hn
    obtain ⟨D, hDi, hDe, hDc⟩ := hD.cheap (by linarith : 1 ≤ T) hn
    have hb : ∀ᵐ X ∂iidLaw (densLaw f) n, hiCount f X ≤ V X + 24*T*(D X + 1) := by
      filter_upwards [hV] with X hX
      obtain ⟨k, hk, hk'⟩ := hiCount_greatest f X
      obtain ⟨B, hB, hb, hBk⟩ := hk.1 (1/n) (by positivity)
      obtain ⟨E, hE, hEl⟩ := hDc X
      have h1 := mul_le_mul_of_nonneg_left (hb E hE) hn'.le
      rw [hE.histLoss_cont X hD.cont, mul_add, mul_one_div_cancel hn'.ne'] at h1
      have h2 := hX _ B hB
      rw [hBk] at h2
      rw [hk']
      have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add hEl le_rfl))
        (by positivity : 0 ≤ 24*T)
      linarith
    have hDi1 : Integrable (fun X => 24*T*(D X + 1)) (iidLaw (densLaw f) n) :=
      (hDi.add (integrable_const (1:ℝ))).const_mul (24*T)
    refine (integral_mono_ae hi (hVi.add hDi1) hb).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hVi hDi1, integral_const_mul, integral_add hDi (integrable_const _), integral_const, probReal_univ, one_smul]
    have h1 : 24*T*((∫ X, D X ∂iidLaw (densLaw f) n) + 1) ≤ 24*T*((G+2)*T+T) := by
      gcongr; linarith
    nlinarith [sq_nonneg T]
  · refine (integral_mono hi (integrable_const (n:ℝ)) fun X => (counts_range f X).2.2).trans ?_
    rw [integral_const, probReal_univ, one_smul, hn]
    have h1 : T*T^2 ≤ (C+24*(G+3)+2)*T^2 := by gcongr; linarith [show 0 ≤ 24*(G+3) by positivity]
    linarith

/-- **Upper bound for every H¹ density**, zeros and the uniform density included. -/
theorem h1_upper (h : H1Density f) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (∫ X, hiCount f X ∂iidLaw (densLaw f) n) ≤ C*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨C, hC, hu⟩ := h.dens.upper
  refine ⟨C, hC, fun n => ?_⟩
  have := hu n
  rwa [h.law_ext, counts_ext.2] at this

end OracleCount
