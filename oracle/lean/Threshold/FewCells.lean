module

public import SharpCount.SampleSum
import Mathlib.Tactic

/-! # Few cells contain few up-crossings

An interval of times is cut into cells of length w⁸/T. Any D T of these cells, chosen after the
sample and the partition, contain at most a small multiple of T² up-crossings if w is small. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount

/-- Lemma 3 of the note. -/
theorem few_cells : ∃ C : ℝ, 1 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 2 ≤ T →
    (n:ℝ) = T^3 → ∀ w h t₀ t₁ L D : ℝ, 0 < w → w ≤ 1 → 1 ≤ T*w^4 → h = w^8/T → 0 ≤ t₀ → t₁ ≤ 1 →
    0 ≤ L → 0 ≤ D → ∀ N : ℕ, t₀+N*h ≤ t₁ →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ C*(1+L+D)*w*T^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        HasEnergyOn (timeCurve f X B T) t₀ t₁ (L*T) → ∀ J ⊆ Finset.range N, (J.card:ℝ) ≤ D*T →
        ∑ j ∈ J, upsTime f X B (Ioc (t₀+j*h) (t₀+j*h+h)) ≤ R X := by
  obtain ⟨C, hC, H⟩ := cell_bounds
  refine ⟨2*C, by linarith, ?_⟩
  intro f g hD n T hT2 hn w h t₀ t₁ L D hw hw1 hTw hh ht0 ht1 hL hD0 N hN1
  have := hD.prob
  let μ := iidLaw (densLaw f) n
  have hT : 0 < T := by linarith
  have hh0 : 0 < h := by rw [hh]; positivity
  have hwp (k : ℕ) : w^k ≤ 1 := pow_le_one₀ hw.le hw1
  have hh2 : h ≤ 1/2 := by
    rw [hh, div_le_iff₀ hT]; linarith [hwp 8]
  have hnh : (n:ℝ)*h = (T*w^4)^2 := by rw [hn, hh]; field_simp
  have hs : √((n:ℝ)*h) = T*w^4 := by rw [hnh, Real.sqrt_sq (by positivity)]
  have hnh1 : 1 ≤ (n:ℝ)*h := by rw [hnh]; exact one_le_pow₀ hTw
  have hR0 : 0 < T*w^4 := by positivity
  have hNT : (N:ℝ)*w^8 ≤ T := by
    have h1 : (N:ℝ)*h ≤ 1 := by linarith
    rw [hh, ← mul_div_assoc, div_le_one hT] at h1; exact h1
  choose Q V h0 hQ hQ4 hV hb using H f g hD n T hT hn h hh0 hh2 hnh1
  let q (j : ℕ) := Q (t₀+j*h)
  let v (j : ℕ) := V (t₀+j*h)
  let y (j : ℕ) (X : Fin n → ℝ) := q j X^4 + v j X
  let R (X : Fin n → ℝ) := T*w^4*(D*T/w^2 + w^6*∑ j ∈ Finset.range N, y j X + C*(1/w^3)*(L*T))
  have hy0 (j X) : 0 ≤ y j X := add_nonneg (pow_nonneg (h0 _ X).1 4) (h0 _ X).2
  have hyi (j) : Integrable (y j) μ := (hQ4 _).1.add (hV _).1
  have hym (j) : (∫ X, y j X ∂μ) ≤ 2*C := by
    have e : (∫ X, y j X ∂μ) = (∫ X, q j X^4 ∂μ) + ∫ X, v j X ∂μ :=
      integral_add (hQ4 _).1 (hV _).1
    rw [e]; linarith [(hQ4 (t₀+j*h)).2, (hV (t₀+j*h)).2]
  have hsi : Integrable (fun X => ∑ j ∈ Finset.range N, y j X) μ :=
    integrable_finsetSum _ fun j _ => hyi j
  have i1 : Integrable (fun X => D*T/w^2 + w^6*∑ j ∈ Finset.range N, y j X) μ :=
    (integrable_const _).add (hsi.const_mul _)
  refine ⟨R, fun X => ?_, ?_, ?_, ?_⟩
  · have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range N) => hy0 j X
    positivity
  · exact (i1.add (integrable_const _)).const_mul _
  · have h1 : (∫ X, R X ∂μ) = T*w^4*(D*T/w^2 + w^6*∑ j ∈ Finset.range N, (∫ X, y j X ∂μ) +
        C*(1/w^3)*(L*T)) := by
      change (∫ X, T*w^4*(_ + _) ∂μ) = _
      rw [integral_const_mul, integral_add i1 (integrable_const _),
        integral_add (integrable_const _) (hsi.const_mul _), integral_const_mul,
        integral_finsetSum _ fun j _ => hyi j]
      simp only [integral_const, probReal_univ, one_smul]
    have h2 : ∑ j ∈ Finset.range N, (∫ X, y j X ∂μ) ≤ N*(2*C) := by
      refine (Finset.sum_le_sum fun j _ => hym j).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hww : w^2 ≤ w := by nlinarith
    have t1 : T*w^4*(D*T/w^2) ≤ D*(w*T^2) := by
      calc _ = D*(w^2*T^2) := by field_simp
        _ ≤ _ := by gcongr
    have t2 : T*w^4*(w^6*(N*(2*C))) ≤ 2*C*(w*T^2) := by
      calc _ = 2*C*(T*w^2*(N*w^8)) := by ring
        _ ≤ 2*C*(T*w*T) := by gcongr
        _ = _ := by ring
    have t3 : T*w^4*(C*(1/w^3)*(L*T)) = C*L*(w*T^2) := by field_simp
    have h3 : (∫ X, R X ∂μ) ≤ T*w^4*(D*T/w^2 + w^6*(N*(2*C)) + C*(1/w^3)*(L*T)) := by
      rw [h1]; gcongr
    have hwT : 0 ≤ w*T^2 := by positivity
    refine h3.trans ?_
    rw [mul_add, mul_add]
    have p1 := mul_nonneg hwT hL
    have p2 := mul_nonneg (mul_nonneg hwT hD0) (sub_nonneg.mpr hC)
    have p3 := mul_nonneg p1 (by linarith : (0:ℝ) ≤ C)
    have p4 := mul_nonneg hwT hD0
    nlinarith
  · filter_upwards [ae_all_iff.mpr fun j : ℕ => hb (t₀+j*h)] with X hX B hB hE J hJ hJD
    have hA : 1 ≤ 1/w^3 := (one_le_div (by positivity)).mpr (hwp 3)
    have hA2 (x : ℝ) : x/(1/w^3)^2 = w^6*x := by field_simp
    rw [hs] at hX
    obtain ⟨e, he1, he2⟩ := energy_cells hh0 (N := N) (hE.mono le_rfl hN1 le_rfl)
    have he0 (j) (hj : j ∈ Finset.range N) : 0 ≤ e j := (he1 j (Finset.mem_range.mp hj)).nonneg
    have hcell (j) (hj : j ∈ J) : upsTime f X B (Ioc (t₀+j*h) (t₀+j*h+h)) ≤
        T*w^4*(1/w^2 + w^6*y j X + C*(1/w^3)*e j) := by
      have hj' := hJ hj
      have hj := Finset.mem_range.mp hj'
      have hj1 : t₀+j*h+h ≤ t₁ := by
        have : ((j:ℕ):ℝ) + 1 ≤ N := by exact_mod_cast hj
        nlinarith
      have h4 := hX j (by positivity) (by linarith) B hB _ _ hA (he1 j hj) (1/T) le_rfl
      rw [hA2] at h4
      refine (le_max_left _ _).trans (h4.trans (mul_le_mul_of_nonneg_left ?_ hR0.le))
      have h9 := split_fourth (h0 (t₀+j*h) X).1 (y := 1/w^2) (by positivity)
      have h10 : Q (t₀+j*h) X^4/(1/w^2)^3 = w^6*q j X^4 := by
        simp only [q]; field_simp
      rw [h10] at h9
      have h5 : 0 ≤ C*(1/w^3)*e j := mul_nonneg (by positivity) (he0 j hj')
      have h6 : 0 ≤ 1/w^2 + w^6*q j X^4 := by
        have := pow_nonneg (h0 (t₀+j*h) X).1 4
        positivity
      simp only [y, mul_add]
      change _ + w^6*V (t₀+j*h) X ≤ _ + (_ + w^6*V (t₀+j*h) X) + _
      split_ifs <;> linarith
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have k1 : (J.card:ℝ)*(1/w^2) ≤ D*T/w^2 := by
      rw [mul_one_div]; gcongr
    have k2 : ∑ j ∈ J, y j X ≤ ∑ j ∈ Finset.range N, y j X :=
      Finset.sum_le_sum_of_subset_of_nonneg hJ fun j _ _ => hy0 j X
    have k3 : ∑ j ∈ J, e j ≤ L*T :=
      (Finset.sum_le_sum_of_subset_of_nonneg hJ fun j hj _ => he0 j hj).trans he2
    simp only [R]
    gcongr

end OracleCount.Threshold
