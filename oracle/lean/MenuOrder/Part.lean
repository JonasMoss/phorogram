import MenuOrder.Rare
import MenuOrder.Mean
import MenuOrder.Fine
import MenuOrder.Half

/-! # The noise of a part of a cell

A weight Φ depends on the sample only through the cells of the observations. Given the cells, the
observations of one cell are independent. So the noise of a part of the cell is a share of the noise
of the cell plus a term with mean zero and small variance (`part_mean`). -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {μ : Measure ℝ} {n : ℕ} {C : Set ℝ} {Φ : (Fin n → ℝ) → ℝ} {ξ : ℝ → ℝ} {B : ℝ}

theorem update_law [IsProbabilityMeasure μ] (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2) ((iidLaw μ n).prod μ)
      (iidLaw μ n) := by
  have hm : Measurable fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2 := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j = i
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, ?_⟩
  unfold iidLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' univ.pi s =
      (univ.pi (Function.update s i univ)) ×ˢ s i := by
    ext p
    simp only [mem_preimage, mem_pi, mem_univ, forall_const, mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [e, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ) (fun j => μ (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Two different observations: the mean is zero. -/
theorem cross_zero [IsProbabilityMeasure μ] (hC : C.Nonempty) (hΦm : Measurable Φ) (hΦ : ∀ X, |Φ X| ≤ B)
    (hinv : ∀ (X : Fin n → ℝ) i x y, x ∈ C → y ∈ C → Φ (Function.update X i x) = Φ (Function.update X i y))
    (hξm : Measurable ξ) (hξ : ∀ x, |ξ x| ≤ C.indicator (fun _ => 1) x) (h0 : ∫ x, ξ x ∂μ = 0)
    {i j : Fin n} (hij : i ≠ j) : ∫ X, Φ X * (ξ (X i) * ξ (X j)) ∂iidLaw μ n = 0 := by
  obtain ⟨z, hz⟩ := hC
  have hξ1 (x : ℝ) : |ξ x| ≤ 1 := (hξ x).trans (indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) x)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hΦ fun _ => 0)
  have hH : Measurable fun X : Fin n → ℝ => Φ X * (ξ (X i) * ξ (X j)) := by fun_prop
  have hi : Integrable (fun X : Fin n → ℝ => Φ X * (ξ (X i) * ξ (X j))) (iidLaw μ n) :=
    Integrable.of_bound hH.aestronglyMeasurable (B*(1*1)) (ae_of_all _ fun X => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      gcongr
      exacts [hΦ X, hξ1 _, hξ1 _])
  have hp := update_law (μ := μ) i
  have h1 := integral_map (μ := (iidLaw μ n).prod μ) hp.measurable.aemeasurable
    (f := fun X : Fin n → ℝ => Φ X * (ξ (X i) * ξ (X j))) (by rw [hp.map_eq]; exact hH.aestronglyMeasurable)
  rw [hp.map_eq] at h1
  refine h1.trans ((integral_prod _ ((hp.integrable_comp hH.aestronglyMeasurable).2 hi)).trans ?_)
  refine integral_eq_zero_of_ae (ae_of_all _ fun X => ?_)
  have e : ∀ y, Φ (Function.update X i y) * (ξ (Function.update X i y i) * ξ (Function.update X i y j)) =
      Φ (Function.update X i z) * ξ (X j) * ξ y := fun y => by
    rw [Function.update_self, Function.update_of_ne hij.symm]
    by_cases hy : y ∈ C
    · rw [hinv X i y z hy hz]; ring
    · have := hξ y
      rw [indicator_of_notMem hy] at this
      rw [abs_nonpos_iff.1 this]; ring
  refine (integral_congr_ae (ae_of_all _ e)).trans ?_
  rw [integral_const_mul, h0, mul_zero, Pi.zero_apply]

/-- **The square of a sum with mean zero in every cell.** -/
theorem cell_square [IsProbabilityMeasure μ] (hC : C.Nonempty) (hCm : MeasurableSet C) (hΦm : Measurable Φ)
    (hΦ0 : ∀ X, 0 ≤ Φ X) (hΦ : ∀ X, Φ X ≤ B)
    (hinv : ∀ (X : Fin n → ℝ) i x y, x ∈ C → y ∈ C → Φ (Function.update X i x) = Φ (Function.update X i y))
    (hξm : Measurable ξ) (hξ : ∀ x, |ξ x| ≤ C.indicator (fun _ => 1) x) (h0 : ∫ x, ξ x ∂μ = 0) :
    ∫ X, Φ X * (∑ i, ξ (X i))^2 ∂iidLaw μ n ≤
      ∫ X, Φ X * ∑ i, C.indicator (fun _ => (1:ℝ)) (X i) ∂iidLaw μ n := by
  have hB : 0 ≤ B := (hΦ0 fun _ => 0).trans (hΦ _)
  have hΦ' : ∀ X, |Φ X| ≤ B := fun X => by rw [abs_of_nonneg (hΦ0 X)]; exact hΦ X
  have ind1 (x : ℝ) : C.indicator (fun _ => (1:ℝ)) x ≤ 1 := indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) x
  have ind0 (x : ℝ) : 0 ≤ C.indicator (fun _ => (1:ℝ)) x := indicator_nonneg (fun _ _ => zero_le_one) x
  have hξ1 (x : ℝ) : |ξ x| ≤ 1 := (hξ x).trans (ind1 x)
  have hCi : Measurable (C.indicator fun _ => (1:ℝ)) := measurable_const.indicator hCm
  have i1 (i j : Fin n) : Integrable (fun X : Fin n → ℝ => Φ X * (ξ (X i) * ξ (X j))) (iidLaw μ n) :=
    Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable (B*(1*1)) (ae_of_all _ fun X => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      gcongr
      exacts [hΦ' X, hξ1 _, hξ1 _])
  have i2 (i : Fin n) : Integrable (fun X : Fin n → ℝ => Φ X * C.indicator (fun _ => (1:ℝ)) (X i)) (iidLaw μ n) :=
    Integrable.of_bound (hΦm.mul (hCi.comp (measurable_pi_apply i))).aestronglyMeasurable (B*1)
      (ae_of_all _ fun X => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ind0 (X i))]
        exact mul_le_mul (hΦ' X) (ind1 _) (ind0 _) hB)
  have e : ∀ X : Fin n → ℝ, Φ X * (∑ i, ξ (X i))^2 = ∑ i, ∑ j, Φ X * (ξ (X i) * ξ (X j)) := fun X => by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  simp only [e, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j, integral_finsetSum _ fun i _ => i2 i]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => i1 i j, Finset.sum_eq_single i
    (fun j _ hj => cross_zero hC hΦm hΦ' hinv hξm hξ h0 hj.symm) fun h => absurd (Finset.mem_univ i) h]
  refine integral_mono (i1 i i) (i2 i) fun X => mul_le_mul_of_nonneg_left ?_ (hΦ0 X)
  have h1 := hξ (X i)
  calc ξ (X i) * ξ (X i) ≤ |ξ (X i)| * |ξ (X i)| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ C.indicator (fun _ => 1) (X i) * 1 := mul_le_mul h1 (hξ1 _) (abs_nonneg _) (ind0 _)
    _ = _ := mul_one _

variable {f f' : ℝ → ℝ} {N k : ℕ} {a b : ℝ}

/-- **The noise of a part [a,b) of the cell k,** with a weight Φ that depends only on the cells. -/
theorem part_mean (hD : Dens f f') (hn : 0 < n) (hk : k < N) (ha : gp N k ≤ a) (hab : a ≤ b)
    (hb : b ≤ gp N (k+1)) (hΦm : Measurable Φ) (hΦ0 : ∀ X, 0 ≤ Φ X) (hΦ : ∀ X, Φ X ≤ B)
    (hinv : ∀ (X : Fin n → ℝ) i x y, x ∈ Ico (gp N k) (gp N (k+1)) → y ∈ Ico (gp N k) (gp N (k+1)) →
      Φ (Function.update X i x) = Φ (Function.update X i y)) :
    ∫ X, Φ X * dev f X a b ^ 2 ∂iidLaw (densLaw f) n ≤
      2 * ∫ X, Φ X * dev f X (gp N k) (gp N (k+1)) ^ 2 ∂iidLaw (densLaw f) n +
      2 * ∫ X, Φ X * cnt X N k (k+1) ∂iidLaw (densLaw f) n := by
  have hprob := hD.prob
  have hN : 0 < N := by omega
  have hlt := (gp_lt hN).2 k.lt_succ_self
  have h0 := gp_nonneg N k
  have h1 : gp N (k+1) ≤ 1 := (gp_le_one hN).2 hk
  have hB : 0 ≤ B := (hΦ0 fun _ => 0).trans (hΦ _)
  set C := Ico (gp N k) (gp N (k+1)) with hC
  set p := prim f b - prim f a with hp
  set q := prim f (gp N (k+1)) - prim f (gp N k) with hq
  have p0 : 0 ≤ p := sub_nonneg.2 (hD.mono hab)
  have pq : p ≤ q := by have := hD.mono ha; have := hD.mono hb; rw [hp, hq]; linarith
  set θ := p/q with hθ
  have θ0 : 0 ≤ θ := div_nonneg p0 (p0.trans pq)
  have θ1 : θ ≤ 1 := div_le_one_of_le₀ pq (p0.trans pq)
  have θq : θ*q = p := by
    rcases eq_or_ne q 0 with h | h
    · rw [h, mul_zero]; linarith
    · rw [hθ]; field_simp
  let ξ (x : ℝ) : ℝ := (Ico a b).indicator (fun _ => (1:ℝ)) x - θ * C.indicator (fun _ => (1:ℝ)) x
  have hsub : Ico a b ⊆ C := Ico_subset_Ico ha hb
  have mab : Measurable ((Ico a b).indicator fun _ => (1:ℝ)) := measurable_const.indicator measurableSet_Ico
  have mC : Measurable (C.indicator fun _ => (1:ℝ)) := measurable_const.indicator measurableSet_Ico
  have hξm : Measurable ξ := mab.sub (mC.const_mul θ)
  have hξ : ∀ x, |ξ x| ≤ C.indicator (fun _ => 1) x := fun x => by
    simp only [ξ]
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      by_cases hx' : x ∈ Ico a b
      · rw [indicator_of_mem hx', abs_le]; constructor <;> linarith
      · rw [indicator_of_notMem hx', abs_le]; constructor <;> linarith
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (hsub h)]; simp
  have hz : ∫ x, ξ x ∂densLaw f = 0 := by
    have j1 : Integrable ((Ico a b).indicator fun _ => (1:ℝ)) (densLaw f) :=
      (integrable_const _).indicator measurableSet_Ico
    have j2 : Integrable (C.indicator fun _ => (1:ℝ)) (densLaw f) :=
      (integrable_const _).indicator measurableSet_Ico
    have k1 : ∫ x, (Ico a b).indicator (fun _ => (1:ℝ)) x ∂densLaw f = p := by
      rw [integral_indicator_const _ measurableSet_Ico, densLaw_Ico hD (h0.trans ha) hab (hb.trans h1),
        smul_eq_mul, mul_one]
    have k2 : ∫ x, C.indicator (fun _ => (1:ℝ)) x ∂densLaw f = q := by
      rw [integral_indicator_const _ measurableSet_Ico, densLaw_Ico hD h0 hlt.le h1, smul_eq_mul, mul_one]
    have k3 := integral_sub j1 (j2.const_mul θ)
    rw [integral_const_mul, k1, k2, θq, sub_self] at k3
    exact k3
  have h2 := cell_square (n := n) (C := C) ⟨gp N k, le_rfl, hlt⟩ measurableSet_Ico hΦm hΦ0 hΦ hinv hξm hξ hz
  have e1 (X : Fin n → ℝ) : dev f X a b = ∑ i, ξ (X i) + θ * dev f X (gp N k) (gp N (k+1)) := by
    rw [dev_eq hn, dev_eq hn, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ξ]
    rw [mul_sub, θq]; ring
  have sm : Measurable fun X : Fin n → ℝ => ∑ i, ξ (X i) := by fun_prop
  have bd {F : (Fin n → ℝ) → ℝ} (hF : Measurable F) {K : ℝ} (hK : ∀ X, |F X| ≤ K) :
      Integrable (fun X => Φ X * F X) (iidLaw (densLaw f) n) :=
    Integrable.of_bound (hΦm.mul hF).aestronglyMeasurable (B*K) (ae_of_all _ fun X => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ0 X)]
      exact mul_le_mul (hΦ X) (hK X) (abs_nonneg _) hB)
  have bsum {g : ℝ → ℝ} (hg : ∀ x, |g x| ≤ 2) (X : Fin n → ℝ) : |(∑ i, g (X i))^2| ≤ (n*2)^2 := by
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) 2
    refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => hg _).trans ?_
    simp
  have q1 : 0 ≤ q ∧ q ≤ 1 := ⟨p0.trans pq, by
    have a1 := hD.mono h1; have a2 := hD.mono h0
    rw [hD.prim_one] at a1; rw [prim_zero] at a2; rw [hq]; linarith⟩
  have ind (S : Set ℝ) (x : ℝ) : 0 ≤ S.indicator (fun _ => (1:ℝ)) x ∧ S.indicator (fun _ => (1:ℝ)) x ≤ 1 :=
    ⟨indicator_nonneg (fun _ _ => zero_le_one) x, indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) x⟩
  have i1 := bd (sm.pow_const 2) (bsum fun x => (hξ x).trans (by linarith [(ind C x).2]))
  have i2 := bd ((dev_meas f n _ _).pow_const 2) (K := (n*2)^2) fun X => by
    simp only [dev_eq hn]
    exact bsum (g := fun x => C.indicator (fun _ => (1:ℝ)) x - q) (fun x => by
      have := ind C x
      rw [abs_le]; constructor <;> linarith [q1.1, q1.2]) X
  refine (integral_mono_of_nonneg (ae_of_all _ fun X => mul_nonneg (hΦ0 X) (sq_nonneg _))
    ((i2.const_mul 2).add (i1.const_mul 2)) (ae_of_all _ fun X => ?_)).trans ?_
  · have h3 : dev f X a b ^ 2 ≤ 2 * dev f X (gp N k) (gp N (k+1)) ^ 2 + 2 * (∑ i, ξ (X i))^2 := by
      rw [e1 X]
      set D := dev f X (gp N k) (gp N (k+1))
      have : (θ*D)^2 ≤ D^2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ θ0 θ1)
      nlinarith [sq_nonneg (∑ i, ξ (X i) - θ*D)]
    have := mul_le_mul_of_nonneg_left h3 (hΦ0 X)
    simp only [Pi.add_apply]; linarith
  · rw [integral_add' (i2.const_mul 2) (i1.const_mul 2), integral_const_mul, integral_const_mul]
    have : ∫ X, Φ X * ∑ i, C.indicator (fun _ => (1:ℝ)) (X i) ∂iidLaw (densLaw f) n =
        ∫ X, Φ X * cnt X N k (k+1) ∂iidLaw (densLaw f) n := rfl
    linarith

end OracleCount.MenuOrder
