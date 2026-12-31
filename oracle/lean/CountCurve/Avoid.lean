import CountCurve.Leave

/-! # For small n^(1/3) w hindsight and the perfect correction leave bins unused -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

/-- A nonnegative variable with mean at most 1/2 that is near x with probability 1 - e. -/
theorem near_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : ∀ ω, 0 ≤ Y ω) (hi : Integrable Y μ) (hm : ∫ ω, Y ω ∂μ ≤ 1/2) {x e : ℝ}
    (he : e ≤ 1/20) (hB : μ.real {ω | e < |Y ω - x|} ≤ e) : x ≤ 3/5 := by
  by_contra! hx
  have h1 := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hY) hi (x-e)).trans hm
  have h2 : 1 - e ≤ μ.real {ω | x-e ≤ Y ω} := by
    have h3 : (univ : Set Ω) ⊆ {ω | x-e ≤ Y ω} ∪ {ω | e < |Y ω - x|} := fun ω _ => by
      by_cases hω : e < |Y ω - x|
      · exact .inr hω
      · refine .inl ?_
        have := (abs_le.mp (not_lt.mp hω)).1
        change x-e ≤ Y ω; linarith
    have h4 := (measureReal_mono (μ := μ) h3).trans (measureReal_union_le _ _)
    rw [probReal_univ] at h4
    linarith
  have h5 : (11/20)*(19/20) ≤ (x-e)*μ.real {ω | x-e ≤ Y ω} :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  linarith

/-- The samples on which a fit with k w ≥ 1 - ρ comes within 1/(4 n w) of hindsight. -/
def topGood {n : ℕ} {w : ℝ} (f : ℝ → ℝ) (d : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (ρ : ℝ) : Set (Fin n → ℝ) :=
  {X | ∃ k : Numbers w, 1-ρ ≤ k*w ∧ n*w*listLoss f d k X ≤ n*w*hindsight f d X + 1/4}

/-- **For small c hindsight leaves bins unused.** Let f = 1/2 + x and n^(1/3) w → c with
0 < c ≤ c₀. Then for some ρ > 0, with probability tending to one, every fit with more than
(1-ρ)/w bins has loss larger than hindsight by at least 1/(4 n w). -/
theorem hindsight_leaves : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ (w τ : ℕ → ℝ)
    (d : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ),
    Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c) → (∀ n, 0 ≤ τ n) →
    Tendsto (fun n : ℕ => n*w n*τ n) atTop (𝓝 0) → (∀ n, Fits (w n) (τ n) (d n)) →
    (∀ᶠ n : ℕ in atTop, n*w n*∫ X, hindsight lin (d n) X ∂sampleLaw lin n ≤ 1/2) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ Tendsto (fun n => (sampleLaw lin n).real (topGood lin (d n) ρ)) atTop (𝓝 0) := by
  obtain ⟨c₀, z, hc₀, hz, hz1, F⟩ := few_bins
  have h : FactorFour.Density lin := linear_density.1
  have hne : ∃ x ∈ Icc (0:ℝ) 1, lin x ≠ 1 := linear_density.2
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  refine ⟨c₀, hc₀, fun c hc hcc w τ d hw hτ hτ0 hd => ?_⟩
  have base := (F c hc hcc w hw).and ((width_window hc (show 0 < min (z/2) w₀ by positivity)
    hw).and (hτ0.eventually (gt_mem_nhds (show (0:ℝ) < 1/32 by norm_num))))
  constructor
  · filter_upwards [base] with n hn
    obtain ⟨h1, ⟨n2, hpos, hle, hone, -⟩, h3⟩ := hn
    obtain ⟨w1, w2⟩ := le_min_iff.mp hle
    obtain ⟨k, k1, k2⟩ := exists_part hpos (by linarith) w1
    obtain ⟨R, Z, H'⟩ := hctl n n2 (w n) hpos w2 hone
    obtain ⟨-, i2⟩ := H'.choice_int (K := fun _ => k) h.h1 hpos hC ha (hd n)
      (fun _ => MeasurableSet.const _) (hτ n)
    refine le_trans (mul_le_mul_of_nonneg_left (integral_mono i2
      (H'.loss_int h.h1 hpos hC (hd n) k) fun X => hindsight_le X k) (by linarith))
      (h1 _ _ (hd n) h3.le k k1 k2)
  obtain ⟨ρ, hρ, -, T⟩ := top_loss h hne hc hw (show (0:ℝ) < 1/20 by norm_num)
  refine ⟨ρ, hρ, Metric.tendsto_atTop'.mpr fun η hη => ?_⟩
  let e := min (η/4) (1/20)
  have he : 0 < e := by positivity
  have he1 : e ≤ η/4 := min_le_left _ _
  have he2 : e ≤ 1/20 := min_le_right _ _
  obtain ⟨κ, hκ, T⟩ := T e he
  obtain ⟨D, κ', σ, hκ', hσ, hD⟩ := loss_family h hne hc (ι := Unit) (fun _ => hw)
    (half_pos hz) he
  refine eventually_atTop.mp ?_ |>.imp fun N hN n hn => hN n hn.le
  filter_upwards [base, T, hD (), hτ0.eventually (gt_mem_nhds hκ),
    hτ0.eventually (gt_mem_nhds hκ')] with n hn t1 t2 t3 t4
  obtain ⟨h1, ⟨n2, hpos, hle, hone, -⟩, h3⟩ := hn
  obtain ⟨w1, w2⟩ := le_min_iff.mp hle
  obtain ⟨k, k1, k2⟩ := exists_part hpos (by linarith) w1
  obtain ⟨R, Z, H'⟩ := hctl n n2 (w n) hpos w2 hone
  have := sampleLaw_prob h.h1 n
  have hs0 : 0 < n*w n := zero_lt_one.trans_le hone
  have b1 := t1 _ _ (hd n) (hτ n) t3.le
  have b2 := t2 _ _ (hd n) (hτ n) t4.le (fun k => k*w n) fun k _ => by
    rw [sub_self, abs_zero]; exact hσ.le
  have hx : D (k*w n) ≤ 3/5 := near_mean (μ := sampleLaw lin n)
    (Y := fun X => n*w n*listLoss lin (d n) k X)
    (fun X => mul_nonneg hs0.le (histLoss_nonneg _ _ _))
    ((H'.loss_int h.h1 hpos hC (hd n) k).const_mul _)
    (by rw [integral_const_mul]; exact h1 _ _ (hd n) h3.le k k1 k2) he2
    (le_trans (measureReal_mono fun X (hX : e < _) =>
      (⟨k, k1, hX⟩ : X ∈ lossBad lin (d n) D (fun k => k*w n) (z/2) e)) b2)
  have hsub : topGood lin (d n) ρ ⊆
      lossBad lin (d n) (fun _ => packedLoss lin c) (fun k => k*w n) (1-ρ) (1/20) ∪
      lossBad lin (d n) D (fun k => k*w n) (z/2) e := by
    rintro X ⟨j, hj, hle⟩
    by_contra hno
    rw [mem_union, not_or] at hno
    have q1 : |n*w n*listLoss lin (d n) j X - packedLoss lin c| ≤ 1/20 := by
      by_contra hlt; exact hno.1 ⟨j, hj, not_le.mp hlt⟩
    have q2 : |n*w n*listLoss lin (d n) k X - D (k*w n)| ≤ e := by
      by_contra hlt; exact hno.2 ⟨k, k1, not_le.mp hlt⟩
    have q3 := mul_le_mul_of_nonneg_left (hindsight_le (f := lin) (c := d n) X k) hs0.le
    have q4 := packed_ge lin hc
    have q5 := (abs_le.mp q1).1
    have q6 := (abs_le.mp q2).2
    linarith
  have := (measureReal_mono (μ := sampleLaw lin n) hsub).trans (measureReal_union_le _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- **For small c a choice that matches hindsight leaves bins unused.** With f = 1/2 + x and
n^(1/3) w → c, 0 < c ≤ c₀, there is ρ > 0 such that the chosen number of bins is below (1-ρ)/w
with probability tending to one. -/
theorem match_leaves : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ (w τ : ℕ → ℝ)
    (d : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ),
    Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c) → (∀ n, 0 ≤ τ n) →
    Tendsto (fun n : ℕ => n*w n*τ n) atTop (𝓝 0) → (∀ n, Fits (w n) (τ n) (d n)) →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ K : ∀ n, (Fin n → ℝ) → Numbers (w n),
      (∀ n k, MeasurableSet {X | K n X = k}) →
      Tendsto (fun n => (∫ X, listLoss lin (d n) (K n X) X ∂sampleLaw lin n) /
        ∫ X, hindsight lin (d n) X ∂sampleLaw lin n) atTop (𝓝 1) →
      Tendsto (fun n => (sampleLaw lin n).real {X | 1-ρ ≤ K n X*w n}) atTop (𝓝 0) := by
  obtain ⟨c₀, hc₀, G⟩ := hindsight_leaves
  have h : FactorFour.Density lin := linear_density.1
  have hne : ∃ x ∈ Icc (0:ℝ) 1, lin x ≠ 1 := linear_density.2
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  refine ⟨c₀, hc₀, fun c hc hcc w τ d hw hτ hτ0 hd => ?_⟩
  obtain ⟨hhalf, ρ, hρ, hT⟩ := G c hc hcc w τ d hw hτ hτ0 hd
  refine ⟨ρ, hρ, fun K hK hr => Metric.tendsto_atTop'.mpr fun η hη => ?_⟩
  refine eventually_atTop.mp ?_ |>.imp fun N hN n hn => hN n hn.le
  filter_upwards [hhalf, hT.eventually (gt_mem_nhds (half_pos hη)),
    hr.eventually (gt_mem_nhds (show 1 < 1+η/8 by linarith)), width_window hc hw₀ hw]
    with n h1 h2 h3 h4
  obtain ⟨n2, hpos, hle, hone, -⟩ := h4
  obtain ⟨R, Z, H'⟩ := hctl n n2 (w n) hpos hle hone
  have := sampleLaw_prob h.h1 n
  have hs0 : 0 < n*w n := zero_lt_one.trans_le hone
  obtain ⟨i1, i2⟩ := H'.choice_int h.h1 hpos hC ha (hd n) (hK n) (hτ n)
  have hH : 0 < ∫ X, hindsight lin (d n) X ∂sampleLaw lin n :=
    (mul_pos ha (pow_pos hpos 2)).trans_le
      (H'.hindsight_ge h.h1 hpos hC ha (hd n) (hK n) (hτ n)).1
  rw [div_lt_iff₀ hH] at h3
  let Y : (Fin n → ℝ) → ℝ := fun X =>
    n*w n*(listLoss lin (d n) (K n X) X - hindsight lin (d n) X)
  have hY : ∀ X, 0 ≤ Y X := fun X => mul_nonneg hs0.le (sub_nonneg.mpr (hindsight_le X _))
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all (sampleLaw lin n) hY)
    ((i1.sub i2).const_mul _) (1/4)
  have e : ∫ X, Y X ∂sampleLaw lin n = n*w n*(∫ X, listLoss lin (d n) (K n X) X ∂sampleLaw lin n)
      - n*w n*∫ X, hindsight lin (d n) X ∂sampleLaw lin n := by
    simp only [Y]
    rw [integral_const_mul, integral_sub i1 i2, mul_sub]
  have h5 := mul_le_mul_of_nonneg_left h3.le hs0.le
  have h6 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ η/8 by positivity)
  have hsub : {X | 1-ρ ≤ K n X*w n} ⊆ topGood lin (d n) ρ ∪ {X | 1/4 ≤ Y X} := by
    intro X hX
    by_cases hq : 1/4 ≤ Y X
    · exact .inr hq
    · refine .inl ⟨K n X, hX, ?_⟩
      have := not_le.mp hq
      simp only [Y, mul_sub] at this
      linarith
  have h7 := (measureReal_mono (μ := sampleLaw lin n) hsub).trans (measureReal_union_le _ _)
  have h8 : 1/4*(sampleLaw lin n).real {X | 1/4 ≤ Y X} ≤ ∫ X, Y X ∂sampleLaw lin n := hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- **The perfect correction does not take the largest number of bins**, for some widths
w = c (n+1)^(-1/3). All hypotheses hold together, for f = 1/2 + x. -/
theorem perfect_leaves : ∃ (c ρ : ℝ) (d : ∀ n : ℕ, ∀ k : Numbers (c*cubeWidth n),
      (Fin n → ℝ) → Fin (k + 1) → ℝ) (K : ∀ n, (Fin n → ℝ) → Numbers (c*cubeWidth n)),
    0 < c ∧ 0 < ρ ∧ (∀ n, Fits (c*cubeWidth n) (1/((n:ℝ)+1)) (d n)) ∧
    (∀ n, PerfectChoice (fun x => 1/2 + x) (d n) (K n)) ∧
    Tendsto (fun n => (sampleLaw (fun x => 1/2 + x) n).real {X | 1-ρ ≤ K n X*(c*cubeWidth n)})
      atTop (𝓝 0) := by
  obtain ⟨c₀, hc₀, G⟩ := match_leaves
  let c := min c₀ 1
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := min_le_right _ _
  have hpos (n) : 0 < c*cubeWidth n := mul_pos hc (cubeWidth_pos n)
  have hle (n) : c*cubeWidth n ≤ 1 :=
    (mul_le_mul hc1 (cubeWidth_le n) (cubeWidth_pos n).le zero_le_one).trans_eq (one_mul 1)
  choose d K hd hK using fun n => exists_perfect (fun x => 1/2 + x) n (hpos n) (hle n)
    (τ := 1/((n:ℝ)+1)) (by positivity)
  have hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*(c*cubeWidth n)) atTop (𝓝 c) := by
    have := cubeWidth_lim.const_mul c
    rw [mul_one] at this
    exact this.congr fun n => by ring
  have hτ0 : Tendsto (fun n : ℕ => n*(c*cubeWidth n)*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    have := cubeWidth_tol.const_mul c
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  have hτ (n : ℕ) : 0 ≤ 1/((n:ℝ)+1) := by positivity
  obtain ⟨ρ, hρ, L⟩ := G c hc (min_le_left _ _) _ _ d hw hτ hτ0 hd
  have hw0 : Tendsto (fun n => c*cubeWidth n) atTop (𝓝 0) := by
    have h1 : Tendsto cubeWidth atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using h1.const_mul c
  exact ⟨c, ρ, d, K, hc, hρ, hd, hK, L K (fun n => (hK n).meas) (perfect_matches linear_density.1
    linear_density.2 hpos hw0 (half_pos hc)
    ((hw.eventually (lt_mem_nhds (half_lt_self hc))).mono fun n hn => hn.le) hτ hτ0 hd hK)⟩

end OracleCount.CountCurve
