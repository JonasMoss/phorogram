import ShortBins.Rates
import ShortBins.Long
import ShortBins.Mesh
import Penalised.DKW
import Mathlib.Tactic

/-! # What holds for all partitions at once

`facts`: with one error Y of small mean, the inequalities of `Fact` hold for every partition with
bins of width at least w. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot

variable {f : ℝ → ℝ} {κ : ℝ} {w : ℕ → ℝ}

theorem disc_mean {n : ℕ} (hn : 0 < n) (h : H1Density f) : ∃ D : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ D X) ∧
    Integrable D (sampleLaw f n) ∧ ∫ X, D X ∂sampleLaw f n ≤ (n:ℝ)^(-(1/2):ℝ) ∧
    ∀ X, ∀ t ∈ Icc (0:ℝ) 1, |gap (ext f) X t| ≤ D X := by
  have hD := h.dens
  have := hD.prob
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm := Penalised.measurable_discrepancy (n := n) (densLaw (ext f))
  have h0 (X : Fin n → ℝ) : 0 ≤ Penalised.discrepancy (densLaw (ext f)) X := kolmogorovSmirnovDist_nonneg _ _
  have h1 (X : Fin n → ℝ) : Penalised.discrepancy (densLaw (ext f)) X ≤ 1 := kolmogorovSmirnovDist_le_one _ _
  have h2 := Penalised.discrepancy_second (n := n) (Q := densLaw (ext f))
  have e : sampleLaw f n = Measure.pi fun _ : Fin n => densLaw (ext f) := by
    unfold sampleLaw; rw [h.law_ext]; rfl
  have hP : IsProbabilityMeasure (sampleLaw f n) := by rw [e]; infer_instance
  rw [← e] at h2
  have hi : Integrable (fun X => Penalised.discrepancy (densLaw (ext f)) X) (sampleLaw f n) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (h0 X)]; exact h1 X)
  have hi2 : Integrable (fun X => Penalised.discrepancy (densLaw (ext f)) X^2) (sampleLaw f n) :=
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (h0 X) (h1 X))
  refine ⟨_, h0, hi, ?_, fun X t ht => gap_le hD ht.1 ht.2⟩
  have h3 := (mean_sqrt (μ := sampleLaw f n) hi2 (fun X => sq_nonneg _) (M := 1) (a := 1/√n)
    (by positivity) (h2.trans_eq (by rw [one_mul, div_pow, Real.sq_sqrt hn'.le, one_pow]))).2
  simp only [Real.sqrt_sq (h0 _)] at h3
  refine h3.trans_eq ?_
  rw [Real.sqrt_one, one_mul, Real.sqrt_eq_rpow, one_div, Real.rpow_neg hn'.le]

/-- The error before the change of units. -/
theorem raw (h : H1Density f) (hr : InRange κ w) {F : ℝ} (hF0 : 0 < F)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ A > 0, ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (sampleLaw f n) ∧
      ∫ X, Y X ∂sampleLaw f n ≤ A*((n:ℝ)^(-(1/2):ℝ) + n*w n + 1/(n*beta w n)) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ l, Chain (w n) 0 1 l →
        |2*total (cross (ext f) X) l| ≤ Y X ∧ total (noise (ext f) X) l ≤
          4/uu w n*(min ((l.length:ℝ) - longs (beta w n) l) ((l.length+1)/2) + 3*ε*l.length) + Y X := by
  have hD := h.dens
  have hF' : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ F := fun x hx => by rw [ext_eq hx]; exact hF x hx
  have hlaw (n) : sampleLaw (ext f) n = sampleLaw f n := by unfold sampleLaw; rw [h.law_ext]
  obtain ⟨t₀, ht₀, hcalm⟩ := hr.calm hD hF0 hF' hε
  obtain ⟨C, hC, β₀, hβ₀, hlong⟩ := long_mean hD
  set c₁ := crossC (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) with hc₁
  have hc0 : 0 ≤ c₁ := crossC_nonneg hD
  have ht0 : (0:ℝ) < t₀ := by exact_mod_cast (show 0 < t₀ by omega)
  set K := (t₀:ℝ)^2*(F*(t₀:ℝ)^2/ε)^2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨2*c₁ + 1 + F^2 + K + C, by positivity, ?_⟩
  have b1 := (hr.beta_u.const_mul (F^2)).eventually (gt_mem_nhds (show F^2*0 < 4*ε by rw [mul_zero]; positivity))
  filter_upwards [hcalm, hr.u_one, hr.w_pos, hr.beta_pos, hr.beta_n_one,
    hr.beta_zero.eventually (gt_mem_nhds hβ₀), b1, eventually_ge_atTop 2] with n ⟨E, hE, hcal, hPE⟩ hu hw hβ
    hnβ hβ1 hβu hn
  have := h.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hu0 : 0 < uu w n := by linarith
  obtain ⟨D, D0, Di, Dm, Dg⟩ := disc_mean (n := n) (by omega) h
  obtain ⟨Z, -, Z0, Zi, Zm, Zl⟩ := hlong n hn (beta w n) hβ hβ1.le hnβ
  rw [hlaw] at Zi Zm Zl hPE
  set s := 2*((t₀:ℝ)^2*(w n/(4*ε))) with hs
  obtain ⟨Pi, Pm⟩ := crowded_mean (n := n) hD hF0.le hF' (s := s) (by positivity)
  rw [hlaw] at Pi Pm
  set M := 1/w n + F^2 with hM
  have hM0 : 0 < M := by positivity
  let Y : (Fin n → ℝ) → ℝ := fun X => 2*(c₁*D X) + (t₀:ℝ)^2/uu w n*(∑ i, partners s X i) + Z X +
    E.indicator (fun _ => M) X
  have P0 (X : Fin n → ℝ) : 0 ≤ (t₀:ℝ)^2/uu w n*(∑ i, partners s X i) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => partners_nonneg _ _ _)
  have D1 (X) : 0 ≤ 2*(c₁*D X) := by have := D0 X; positivity
  have I0 (X) : 0 ≤ E.indicator (fun _ => M) X := indicator_nonneg (fun _ _ => hM0.le) _
  have i1 : Integrable (fun X => 2*(c₁*D X)) (sampleLaw f n) := (Di.const_mul _).const_mul _
  have i2 : Integrable (fun X => (t₀:ℝ)^2/uu w n*(∑ i, partners s X i)) (sampleLaw f n) := Pi.const_mul _
  have i3 : Integrable (E.indicator fun _ => M) (sampleLaw f n) := (integrable_const M).indicator hE
  refine ⟨Y, fun X => by have := P0 X; have := D1 X; have := I0 X; have := Z0 X; simp only [Y]; positivity,
    ((i1.add i2).add Zi).add i3, ?_, ?_⟩
  · have e1 : ∫ X, Y X ∂sampleLaw f n = 2*(c₁*∫ X, D X ∂sampleLaw f n) +
        (t₀:ℝ)^2/uu w n*(∫ X, ∑ i, partners s X i ∂sampleLaw f n) + ∫ X, Z X ∂sampleLaw f n +
        (sampleLaw f n).real E*M := by
      simp only [Y]
      have i12 : Integrable (fun X => 2*(c₁*D X) + (t₀:ℝ)^2/uu w n*(∑ i, partners s X i))
        (sampleLaw f n) := i1.add i2
      have i123 : Integrable (fun X => 2*(c₁*D X) + (t₀:ℝ)^2/uu w n*(∑ i, partners s X i) + Z X)
        (sampleLaw f n) := i12.add Zi
      rw [integral_add i123 i3, integral_add i12 Zi, integral_add i1 i2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_indicator_const _ hE, smul_eq_mul]
    have e2 : (t₀:ℝ)^2/uu w n*(n*(n*(n*(F*(2*s)*(F*(2*s)))))) = K*(n*w n) := by
      rw [hK, hs, uu]; field_simp; ring
    have e3 : (sampleLaw f n).real E*M ≤ (1+F^2)*(n:ℝ)^(-(1/2):ℝ) := by
      have a1 : M ≤ (1+F^2)*n^2 := by
        have : 1/w n ≤ n^2 := by rw [div_le_iff₀ hw]; exact hu
        have : (1:ℝ) ≤ n^2 := one_le_pow₀ hn1
        nlinarith [sq_nonneg F]
      have a2 : 1/(n:ℝ)^7 ≤ (n:ℝ)^(-(1/2):ℝ) := by
        rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hn'.le]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      calc _ ≤ 1/(n:ℝ)^9*((1+F^2)*n^2) := by gcongr
        _ = (1+F^2)*(1/(n:ℝ)^7) := by field_simp
        _ ≤ _ := by gcongr
    have e4 : (t₀:ℝ)^2/uu w n*(∫ X, ∑ i, partners s X i ∂sampleLaw f n) ≤ K*(n*w n) := by
      rw [← e2]; gcongr
    have e5 : C/(n*beta w n) = C*(1/(n*beta w n)) := by ring
    rw [e5] at Zm
    have e6 : 2*(c₁*∫ X, D X ∂sampleLaw f n) ≤ 2*(c₁*(n:ℝ)^(-(1/2):ℝ)) := by gcongr
    have p1 : 0 ≤ (n:ℝ)^(-(1/2):ℝ) := by positivity
    have p2 : 0 ≤ n*w n := by positivity
    have p3 : 0 ≤ 1/(n*beta w n) := by positivity
    rw [e1]
    nlinarith [mul_nonneg hc0 p2, mul_nonneg hc0 p3, mul_nonneg hK0.le p1, mul_nonneg hK0.le p3,
      mul_nonneg hC.le p1, mul_nonneg hC.le p2, mul_nonneg (sq_nonneg F) p2, mul_nonneg (sq_nonneg F) p3]
  · filter_upwards [Zl] with X hZ l hl
    have hA := hl.cross_le hw hD (Dg X)
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_two]
      have := P0 X; have := I0 X; have := Z0 X
      simp only [Y]
      change _ ≤ c₁*D X at hA
      linarith
    · by_cases hX : X ∈ E
      · have h1 := noise_top hD hF' hw hl X
        have h2 : (longs (beta w n) l:ℝ) ≤ l.length := by exact_mod_cast longs_le _ l
        have h3 : 0 ≤ 4/uu w n*(min ((l.length:ℝ) - longs (beta w n) l) ((l.length+1)/2) + 3*ε*l.length) := by
          have : 0 ≤ min ((l.length:ℝ) - longs (beta w n) l) ((l.length+1)/2) :=
            le_min (by linarith) (by positivity)
          positivity
        have h4 : E.indicator (fun _ => M) X = M := indicator_of_mem hX _
        have := P0 X; have := D1 X; have := Z0 X
        simp only [Y, h4]; linarith
      · have h1 := noise_le (n := n) (by omega) hw hε rfl (hcal X hX) hD hβ.le hF' (by
          change _ ≤ ε*(4/uu w n)
          rw [← mul_div_assoc, le_div_iff₀ hu0]; linarith) hl
        change _ ≤ 4/uu w n*_ + (t₀:ℝ)^2/uu w n*_ + _ at h1
        have := D1 X; have := I0 X; have := hZ (w n) l hw hl
        simp only [Y]; linarith

/-- **All partitions at once.** -/
theorem facts (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hr : InRange κ w) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧
      Integrable Y (sampleLaw f n) ∧ ∫ X, Y X ∂sampleLaw f n ≤ η ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ l, Chain (w n) 0 1 l →
        |2*total (cross (ext f) X) l/unit f (uu w n)| ≤ Y X ∧
        ∃ y, Fact (l.length/best f (uu w n)) y (risk f X l/unit f (uu w n))
          (total (noise (ext f) X) l/unit f (uu w n)) (total (bias (ext f)) l/unit f (uu w n))
          (2*total (cross (ext f) X) l/unit f (uu w n)) (η*(l.length/best f (uu w n)+1) + Y X) := by
  have hc := cst_pos h hne
  obtain ⟨F, hF0, hF⟩ : ∃ F > 0, ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F := by
    obtain ⟨F, hF⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.dens.cont.continuousOn (s := Icc (0:ℝ) 1))
    exact ⟨max F 1, by positivity, fun x hx => by
      have := (le_abs_self _).trans (hF x hx)
      rw [ext_eq hx] at this; exact this.trans (le_max_left _ _)⟩
  set ε := min (1/2) (η/8) with hεd
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1/2 := min_le_left _ _
  have hε2 : 8*ε ≤ η := by have := min_le_right (1/2) (η/8); linarith
  obtain ⟨m₀, -, hbias⟩ := bias_lower h hF (mul_pos hε hc)
  obtain ⟨A, hA, hraw⟩ := raw h hr hF0 hF hε
  have l1 := hr.unit_small hc (q := fun n => A*((n:ℝ)^(-(1/2):ℝ) + n*w n + 1/(n*beta w n))) (by
    have q1 := hr.power (a := 2/3) (b := 1/2) (by norm_num) (by norm_num)
    have q2 := hr.power (a := 5/3) (b := 1) (by norm_num) (by norm_num)
    have q3 := ((q1.add q2).add hr.beta_n).const_mul A
    rw [add_zero, add_zero, mul_zero] at q3
    refine q3.congr' ?_
    filter_upwards [hr.u_one, eventually_gt_atTop 0] with n hu hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hu0 : 0 < uu w n := by linarith
    have e1 : (n:ℝ)*w n = uu w n^(1:ℝ)*(n:ℝ)^(-1:ℝ) := by
      rw [Real.rpow_one, Real.rpow_neg_one, uu]; field_simp
    have e2 : uu w n^(5/3:ℝ)*(n:ℝ)^(-1:ℝ) = uu w n^(2/3:ℝ)*(n*w n) := by
      rw [e1, ← mul_assoc, ← Real.rpow_add hu0]; norm_num
    rw [e2]; ring)
  have l2 := (hr.best_top hc).eventually_ge_atTop (4*(m₀+1)/η)
  have b1 := (hr.beta_u.const_mul (F^2)).eventually (gt_mem_nhds (show F^2*0 < 4*ε by rw [mul_zero]; positivity))
  filter_upwards [hraw, l1.eventually (gt_mem_nhds hη), l2, hr.u_one, hr.w_pos, hr.beta_pos, b1]
    with n ⟨Y, Y0, Yi, Ym, Yf⟩ h1 h2 hu hw hβ hβu
  have hu0 : 0 < uu w n := by linarith
  have hun := unit_pos hc hu0
  have hb := best_pos hc hu0
  refine ⟨fun X => Y X/unit f (uu w n), fun X => div_nonneg (Y0 X) hun.le, Yi.div_const _, ?_, ?_⟩
  · rw [integral_div]
    exact (div_le_div_of_nonneg_right Ym hun.le).trans h1.le
  · filter_upwards [Yf] with X hX l hl
    obtain ⟨g1, g2⟩ := hX l hl
    refine ⟨by rw [abs_div, abs_of_pos hun]; gcongr, ?_⟩
    obtain ⟨y, hy⟩ := chain_fact h hc hu0 hw hl (Y0 X) hε hε1
      (by rw [← mul_div_assoc, le_div_iff₀ hu0]; linarith) (hbias _ _ l hw hβ.le hl) g2 g1
    refine ⟨y, ?_⟩
    have e : 8*ε*(l.length/best f (uu w n)) + 4*(m₀+1)/best f (uu w n) + Y X/unit f (uu w n) ≤
        η*(l.length/best f (uu w n)+1) + Y X/unit f (uu w n) := by
      have : 4*((m₀:ℝ)+1)/best f (uu w n) ≤ η := by
        rw [div_le_iff₀ hb]; rw [div_le_iff₀ hη] at h2; linarith
      have : 8*ε*(l.length/best f (uu w n)) ≤ η*(l.length/best f (uu w n)) := by gcongr
      linarith
    exact ⟨hy.y_pos, hy.e_nonneg.trans e, hy.score, hy.cross.trans e, hy.noise.trans (by linarith),
      hy.noise_nonneg, by linarith [hy.bias]⟩

end OracleCount.ShortBins
