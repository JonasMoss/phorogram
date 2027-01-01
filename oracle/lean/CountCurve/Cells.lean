import CountCurve.Sizes
import Penalised.Noise

/-! # The bound Z for the fluctuations in the cells, with its second moment -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot

private theorem arith {u w M s v : ℝ} (hu : 0 < u) (hw : 0 < w) (hm : 0 ≤ M)
    (hv : 0 ≤ v) (h : v ≤ s*(2*w)) (huw : 1 ≤ u*w) :
    M*(u*v+1)^2/(u^2*w)^2 ≤ (M*(2*s+1)^2)/u^2 := by
  have hh : u*v + 1 ≤ (2*s+1)*(u*w) := by nlinarith [mul_le_mul_of_nonneg_left h hu.le]
  have h₂ := pow_le_pow_left₀ (by positivity) hh 2
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hm)
    (by positivity : 0 ≤ (u^2*w)^2)).trans_eq (by field_simp)

theorem cells {f g : ℝ → ℝ} (h : Dens f g) :
    ∃ D : ℝ, 0 < D ∧ ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (w : ℝ), 0 < w → w ≤ w₀ → 1 ≤ n*w →
      ∀ (m : ℕ) (r : ℝ), w ≤ r → r ≤ 2*w → m*r = 1 →
      ∃ Z : (Fin n → ℝ) → ℝ, Measurable Z ∧ (∀ X, 0 ≤ Z X) ∧
        Integrable (fun X => Z X ^ 2) (iidLaw (densLaw f) n) ∧
        ∫ X, Z X ^ 2 ∂iidLaw (densLaw f) n ≤ D/(n*w)^2 ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, ∃ M, CellBound f X m r M ∧
          (∑ j ∈ Finset.range m, M j ^ 2)/w = Z X := by
  have := h.prob
  obtain ⟨M, hM, hmax⟩ := window_pairs
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  let S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  have hS : 0 < S := add_pos_of_pos_of_nonneg zero_lt_two
    (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _)
  refine ⟨M*(2*S+1)^2, by positivity, 1/(4*S), by positivity, ?_⟩
  intro n hn w hw hw₀ hnw m r hwr hr2 hmr
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr := hw.trans_le hwr
  have key : ∀ j : ℕ, ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧
      Integrable K (iidLaw (densLaw f) n) ∧ (∫ X, K X ∂iidLaw (densLaw f) n) ≤ M*(2*S+1)^2/n^2 ∧
      (j < m → ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ a b, (j:ℝ)*r ≤ a → a ≤ b → b ≤ ((j:ℝ)+1)*r →
        (massErr f X a b ^ 2 / w)^2 ≤ K X) := by
    intro j
    by_cases hj : j < m
    swap
    · exact ⟨fun _ => 0, measurable_const, fun _ => le_rfl, integrable_zero _ _ _,
        by simp only [integral_zero]; positivity, fun h => (hj h).elim⟩
    have hj' : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
    have p0 : 0 ≤ (j:ℝ)*r := by positivity
    have pq : (j:ℝ)*r ≤ ((j:ℝ)+1)*r := by nlinarith
    have q1 : ((j:ℝ)+1)*r ≤ 1 := (mul_le_mul_of_nonneg_right hj' hr.le).trans_eq hmr
    have hv : prim f (((j:ℝ)+1)*r) - prim f (j*r) ≤ S*(2*w) :=
      (dens_mass_le h p0 pq q1).trans (mul_le_mul_of_nonneg_left (by linarith) hS.le)
    have hsmall : prim f (((j:ℝ)+1)*r) - prim f (j*r) ≤ 1/2 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 4*S)).mp hw₀]
    obtain ⟨V, hVm, hv₀, hi, hmean, hbound⟩ := hmax f g h n hn _ _ p0 pq q1 hsmall
    have hmass : 0 ≤ prim f (((j:ℝ)+1)*r) - prim f (j*r) := sub_nonneg.mpr (h.mono pq)
    refine ⟨fun X => V X / (n^2*w)^2, hVm.div_const _, fun X => div_nonneg (hv₀ X) (sq_nonneg _),
      hi.div_const _, ?_, fun _ => ?_⟩
    · rw [integral_div]
      exact (div_le_div_of_nonneg_right hmean (sq_nonneg _)).trans
        (arith hn' hw hM₀.le hmass hv hnw)
    filter_upwards [hbound] with X hX l q hl hlq hq
    refine le_trans ?_ (div_le_div_of_nonneg_right (hX l q hl hlq hq) (sq_nonneg _))
    exact le_of_eq (by field_simp)
  choose K hKm hK0 hKi hKe hKb using key
  let Y := fun X => (m:ℝ) * ∑ j ∈ Finset.range m, K j X
  have hle : ∀ X, (∑ j ∈ Finset.range m, √(K j X))^2 ≤ Y X := fun X => by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range,
      Real.sq_sqrt (hK0 _ X)] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ => (1:ℝ)) (fun j => √(K j X))
  have hYi : Integrable Y (iidLaw (densLaw f) n) :=
    (integrable_finsetSum _ fun j _ => hKi j).const_mul _
  have hZm : Measurable fun X => ∑ j ∈ Finset.range m, √(K j X) :=
    Finset.measurable_sum _ fun j _ => (hKm j).sqrt
  have hZi : Integrable (fun X => (∑ j ∈ Finset.range m, √(K j X))^2) (iidLaw (densLaw f) n) :=
    hYi.mono' (hZm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle X)
  refine ⟨fun X => ∑ j ∈ Finset.range m, √(K j X), hZm,
    fun X => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _, hZi, ?_, ?_⟩
  · refine (integral_mono hZi hYi hle).trans ?_
    simp only [Y]
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hKi j]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hKe j)
      (Nat.cast_nonneg m)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmw : (m:ℝ) ≤ 1/w := by
      rw [le_div_iff₀ hw, ← hmr]; gcongr
    calc _ = (m:ℝ)^2 * (M*(2*S+1)^2/n^2) := by ring
      _ ≤ (1/w)^2 * (M*(2*S+1)^2/n^2) := by gcongr
      _ = _ := by field_simp
  · have hall : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ j, j < m → ∀ a b, (j:ℝ)*r ≤ a → a ≤ b →
        b ≤ ((j:ℝ)+1)*r → (massErr f X a b ^ 2 / w)^2 ≤ K j X := by
      refine ae_all_iff.mpr fun j => ?_
      by_cases hj : j < m
      · exact (hKb j hj).mono fun X hX _ => hX
      · exact ae_of_all _ fun X h => (hj h).elim
    filter_upwards [hall] with X hX
    refine ⟨fun j => √(w*√(K j X)), fun j hj a b h1 h2 h3 => ?_, ?_⟩
    · refine Real.abs_le_sqrt ?_
      rw [mul_comm, ← div_le_iff₀ hw]
      exact Real.le_sqrt_of_sq_le (hX j hj a b h1 h2 h3)
    · simp only [Real.sq_sqrt (mul_nonneg hw.le (Real.sqrt_nonneg _))]
      rw [← Finset.mul_sum]; field_simp

end OracleCount.CountCurve
