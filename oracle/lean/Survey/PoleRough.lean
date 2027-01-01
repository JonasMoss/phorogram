import Survey.RoughRate

/-! # Steep poles have infinite roughness

For f = (1-β) x^(-β) with 1/4 ≤ β < 1/2, the roughness V_(2/3)(f²) is infinite. On (q/2, q] the function f² has a squared
distance from its average of order q^(1-4β), which does not go to 0 with q. So each of the intervals (q/2, q], for
q = 1, 1/2, 1/4, ..., adds at least a fixed amount to the sum. -/

open MeasureTheory Set Filter
noncomputable section
namespace Survey
open OracleCount OracleCount.RoughRisk OracleCount.TameRisk

variable {β q : ℝ}

theorem pole_sq {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : pole β x ^ 2 = (1-β)^2 * x^(-(2*β)) := by
  rw [show pole β x = (1-β) * x^(-β) from Shape.pow_eq ⟨hx, hx1⟩, mul_pow, ← Real.rpow_mul_natCast hx.le]
  congr 2; push_cast; ring

/-- **The part of one interval.** -/
theorem pole_dyadic (h0 : 0 < β) (h1 : β < 1/2) : ∃ b : ℝ, 0 < b ∧ ∀ q, 0 < q → q ≤ 1 →
    b * q^(1-4*β) ≤ SharpRisk.bias (fun x => pole β x ^ 2) (q/2) q := by
  set u := (1-β)^2 * (5/8:ℝ)^(-(2*β))
  set w := (1-β)^2 * (7/8:ℝ)^(-(2*β))
  have hw : w < u := by
    have : (0:ℝ) < 1-β := by linarith
    have h2 : (7/8:ℝ)^(-(2*β)) < (5/8:ℝ)^(-(2*β)) := Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by linarith)
    simp only [u, w]; gcongr
  refine ⟨((u-w)/2)^2/8, by have := sub_pos.mpr hw; positivity, fun q hq hq1 => ?_⟩
  rw [SharpRisk.bias]
  generalize (prim (fun x => pole β x ^ 2) q - prim (fun x => pole β x ^ 2) (q/2)) / (q - q/2) = c
  set t := q^(-(2*β)) with ht
  have ht0 : 0 < t := by positivity
  have hc : IntervalIntegrable (fun x => (pole β x ^ 2 - c)^2) volume (q/2) q := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    have : ContinuousOn (fun x : ℝ => ((1-β)^2 * x^(-(2*β)) - c)^2) (Icc (q/2) q) :=
      (((continuousOn_id.rpow_const fun x hx => Or.inl (by simp only [id]; linarith [hx.1])).const_mul _).sub
        continuousOn_const).pow 2
    exact this.congr fun x hx => by beta_reduce; rw [pole_sq (by linarith [hx.1]) (hx.2.trans hq1)]
  have part {a b d : ℝ} (ha : q/2 ≤ a) (hab : a ≤ b) (hb : b ≤ q) (hF : ∀ x ∈ Icc a b, d ≤ (pole β x ^ 2 - c)^2) :
      (b-a)*d ≤ ∫ x in (q/2)..q, (pole β x ^ 2 - c)^2 := by
    have h3 := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := d))
      (hc.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (by linarith)]; exact Icc_subset_Icc ha hb)) hF
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3
    exact h3.trans (intervalIntegral.integral_mono_interval ha hab hb (ae_of_all _ fun x => sq_nonneg _) hc)
  have e : ((u-w)/2)^2/8 * q^(1-4*β) = q/8 * (t*((u-w)/2))^2 := by
    have : q^(1-4*β) = q * t^2 := by
      rw [ht, ← Real.rpow_mul_natCast hq.le, show 1-4*β = 1 + -(2*β)*(2:ℕ) by push_cast; ring, Real.rpow_add hq, Real.rpow_one]
    rw [this]; ring
  have hm : 0 < t*((u-w)/2) := by have := sub_pos.mpr hw; positivity
  have val {y : ℝ} (hy : 0 ≤ y) : (1-β)^2 * (y*q)^(-(2*β)) = t*((1-β)^2*y^(-(2*β))) := by
    rw [Real.mul_rpow hy hq.le]; ring
  rw [e]
  rcases le_total c (t*((u+w)/2)) with h | h
  · refine le_trans (le_of_eq (by ring)) (part (a := q/2) (b := 5/8*q) (d := (t*((u-w)/2))^2) le_rfl (by linarith) (by linarith) fun x hx => ?_)
    have hx0 : 0 < x := by linarith [hx.1]
    have h3 : t*u ≤ pole β x ^ 2 := by
      rw [pole_sq hx0 (by linarith [hx.2]), ← val (by norm_num)]
      gcongr ?_ * ?_
      exact Real.rpow_le_rpow_of_nonpos hx0 hx.2 (by linarith)
    exact pow_le_pow_left₀ hm.le (by linarith) 2
  · refine le_trans (le_of_eq (by ring)) (part (a := 7/8*q) (b := q) (d := (t*((u-w)/2))^2) (by linarith) (by linarith) le_rfl fun x hx => ?_)
    have hx0 : 0 < x := by linarith [hx.1]
    have h3 : pole β x ^ 2 ≤ t*w := by
      rw [pole_sq hx0 (by linarith [hx.2]), ← val (by norm_num)]
      gcongr ?_ * ?_
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 (by linarith)
    rw [← neg_sq (pole β x ^ 2 - c)]
    exact pow_le_pow_left₀ hm.le (by linarith) 2

theorem pole_sq_int (h1 : β < 1/2) : IntegrableOn (fun x => pole β x ^ 2) (Ioc 0 1) := (Shape.pow_dens h1).two.integrable_sq

/-- **Steep poles.** For 1/4 ≤ β < 1/2 the density (1-β) x^(-β) has V_(2/3)(f²) = ∞. -/
theorem pole_infinite (h0 : 1/4 ≤ β) (h1 : β < 1/2) : ¬ FiniteRoughness (2/3) fun x => pole β x ^ 2 := by
  rintro ⟨V, hV⟩
  obtain ⟨b, hb, H⟩ := pole_dyadic (by linarith : 0 < β) h1
  have key (N : ℕ) : N * b^(1/3:ℝ) ≤ V := by
    let I (k : ℕ) : ℝ × ℝ := ((1/2)^k/2, (1/2)^k)
    have inj : Function.Injective I := fun i j h =>
      pow_right_injective₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num) (Prod.mk.inj h).2
    have lt {i j : ℕ} (h : i < j) : (1/2:ℝ)^j ≤ (1/2)^i/2 := by
      calc _ ≤ (1/2:ℝ)^(i+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
        _ = _ := by rw [pow_succ]; ring
    have hS : Disjoint01 ((Finset.range N).image I) := by
      refine ⟨fun J hJ => ?_, fun J hJ J' hJ' hne => ?_⟩
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hJ
        have : (0:ℝ) < (1/2)^k := by positivity
        exact ⟨by simp only [I]; positivity, by simp only [I]; linarith, pow_le_one₀ (by norm_num) (by norm_num)⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hJ)
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hJ')
        rcases lt_trichotomy i j with h | rfl | h
        · exact (Ioc_disjoint_Ioc_of_le (lt h)).symm
        · exact absurd rfl hne
        · exact Ioc_disjoint_Ioc_of_le (lt h)
    have h2 : roughSum (2/3) (fun x => pole β x ^ 2) _ ≤ V := hV _ hS
    rw [roughSum_eq (pole_sq_int h1) hS, RoughRisk.rough, Finset.sum_image inj.injOn] at h2
    refine le_trans ?_ h2
    rw [← nsmul_eq_mul]
    nth_rw 1 [← Finset.card_range N]
    refine Finset.card_nsmul_le_sum _ _ _ fun k _ => Real.rpow_le_rpow hb.le (le_trans ?_ (H _ (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)))) (by norm_num)
    exact le_mul_of_one_le_right hb.le (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt (V / b^(1/3:ℝ))
  rw [div_lt_iff₀ (by positivity)] at hN
  exact absurd (key N) (not_le.mpr hN)

/-- **Which poles have V_(2/3)(f²) < ∞.** -/
theorem pole_finite_iff (h0 : 0 < β) (h1 : β < 1/2) : FiniteRoughness (2/3) (fun x => pole β x ^ 2) ↔ β < 1/4 :=
  ⟨fun h => not_le.mp fun h2 => pole_infinite h2 h1 h, fun h => (pole_two_thirds h0 h).rough⟩

end Survey
