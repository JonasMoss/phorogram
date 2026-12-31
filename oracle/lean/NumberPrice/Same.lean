import NumberPrice.Priced

/-! # Number and price give the same loss in the limit -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

variable {f : ℝ → ℝ}

/-- Below and above the slope μ the score plus price is larger by a fixed amount. -/
theorem price_gap {θ F : ℝ → ℝ} {p μ r : ℝ} (h : HasDerivAt (fun s => curve θ F s 0) μ p) (hr : 0 < r) :
    ∃ t > 0, ∀ z, r < |z-μ| → ∃ s, |s| ≤ |p| + 1 ∧
      curve θ F p 0 + r*t/2 ≤ curve θ F s 0 - s*z + p*z := by
  have h1 := (hasDerivAt_iff_isLittleO.mp h).def (half_pos hr)
  obtain ⟨u, hu, hb⟩ := Metric.eventually_nhds_iff.mp h1
  let t := min (u/2) 1
  have ht : 0 < t := by positivity
  have t1 : t < u := (min_le_left _ _).trans_lt (half_lt_self hu)
  have t2 : t ≤ 1 := min_le_right _ _
  have near : ∀ v, |v| = t → |curve θ F (p+v) 0 - curve θ F p 0 - v*μ| ≤ r/2*t := fun v hv => by
    have := hb (y := p+v) (by rw [Real.dist_eq, add_sub_cancel_left, hv]; exact t1)
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, smul_eq_mul, hv] using this
  have size : ∀ v, |v| = t → |p+v| ≤ |p| + 1 := fun v hv => (abs_add_le _ _).trans (by rw [hv]; linarith)
  refine ⟨t, ht, fun z hz => ?_⟩
  rcases lt_abs.mp hz with hz | hz
  · refine ⟨p + -t, size _ (by rw [abs_neg, abs_of_pos ht]), ?_⟩
    have := (abs_le.mp (near (-t) (by rw [abs_neg, abs_of_pos ht]))).1
    have := mul_lt_mul_of_pos_left hz ht
    linarith
  · refine ⟨p + t, size _ (abs_of_pos ht), ?_⟩
    have := (abs_le.mp (near t (abs_of_pos ht))).1
    have := mul_lt_mul_of_pos_left hz ht
    linarith

/-- **The number of bins of the best fit at price p** is close to μ/w, for μ the slope of the curve. -/
theorem priced_count (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {c : ℝ} (hc : 0 < c)
    {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {p μ : ℝ}
    (hμ : HasDerivAt (fun s => curve (sl f c) (ext f) s 0) μ p) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ κ > 0, ∀ᶠ n : ℕ in atTop, ∀ (τ : ℝ) (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ),
      Fits (w n) τ d → 0 ≤ τ → n*w n*τ ≤ κ → ∀ K, PricedChoice p d K →
      (sampleLaw f n).real {X | r < |(K X)*w n - μ|} ≤ ε := by
  obtain ⟨m, M, Θ, P⟩ := exists_profile h c
  have hp := slope_price P hμ
  have μ0 := slope_pos h hne hc hp
  have μ1 := slope_le_one P hμ
  obtain ⟨t, ht, hgap⟩ := price_gap hμ hr
  obtain ⟨A, V, -, -, few, -⟩ := priced_bounds h hne hc hw p
  obtain ⟨δ', hδ', -, few⟩ := few (ε/2) (half_pos hε)
  let δ := min δ' (min (μ/2) (1/2))
  have hδ : 0 < δ := by positivity
  have d1 : δ ≤ δ' := min_le_left _ _
  have d2 : δ ≤ μ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η, hη, p₀, hp₀, hread⟩ := reads_price h (by rw [abs_of_pos μ0]; exact μ1) hp (r*t/32) (by positivity)
  let e := min (min η (ε/2)) (r*t/64)
  have he : 0 < e := by positivity
  have e1 : e ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : e ≤ ε/2 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : e ≤ r*t/64 := min_le_right _ _
  obtain ⟨D, S, κ, ρ, hκ, hρ, k1, k2, k3, H⟩ := values h hne hc hw hδ d3 he
    (show 0 ≤ max p₀ (|p|+1) by positivity)
  obtain ⟨-, v2⟩ := hread D S e e1 (k1.mono (le_max_left _ _)) k2 k3
  let ρ' := min (min ρ r) (min (μ/2) (r*t/(16*(|p|+1))))
  have hρ' : 0 < ρ' := by positivity
  refine ⟨min κ 1, by positivity, ?_⟩
  filter_upwards [H, few, width_window hc (show 0 < min ρ' μ by positivity) hw]
    with n hn hfew hwin τ d hd hτ0 hτ K hK
  obtain ⟨n2, hpos, hle, hone, -⟩ := hwin
  obtain ⟨w1, w2⟩ := le_min_iff.mp hle
  have Q := hfew τ d hd hτ0 (hτ.trans (min_le_right _ _)) K hK
  have hP := hn τ d hd hτ0 (hτ.trans (min_le_left _ _)) (fun l => if |l*w n - μ| ≤ ρ' then μ else l*w n)
    fun l => by
      split_ifs with h1
      · rw [abs_sub_comm]; exact h1.trans ((min_le_left _ _).trans (min_le_left _ _))
      · rw [sub_self, abs_zero]; exact hρ.le
  generalize w n = w at *
  obtain ⟨j, j1, j2⟩ := number_near hpos w2 μ1
  have r1 : ρ' ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have r2 : ρ' ≤ μ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : ρ' ≤ r*t/(16*(|p|+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have j3 : |j*w - μ| ≤ ρ' := by rw [abs_le]; constructor <;> linarith
  have := sampleLaw_prob h.h1 n
  refine (measureReal_mono (s₂ := _ ∪ _) fun X hX => ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add Q hP).trans (by linarith)))
  by_cases hs : (K X)*w < δ'
  · exact .inl hs
  refine .inr ?_
  by_contra hno
  have good : ∀ k : Numbers w, δ ≤ k*w →
      |n*w*listLoss f d k X - D (if |k*w - μ| ≤ ρ' then μ else k*w)| ≤ e ∧
      |cgap f d k X - (D (if |k*w - μ| ≤ ρ' then μ else k*w) -
        S (if |k*w - μ| ≤ ρ' then μ else k*w))| ≤ e := fun k hk => by
    constructor <;> (by_contra hlt; exact hno ⟨k, hk, by first | exact .inl (not_le.mp hlt) | exact .inr (not_le.mp hlt)⟩)
  have hX : r < |(K X)*w - μ| := hX
  obtain ⟨a1, a2⟩ := good (K X) (d1.trans (not_lt.mp hs))
  obtain ⟨b1, b2⟩ := good j (by linarith)
  rw [ite_eq_right (not_le.mpr (r1.trans_lt hX))] at a1 a2
  rw [ite_eq_left j3] at b1 b2
  have sc := hK.scaled (f := f) (by omega) hpos X j
  have hz : |(K X)*w| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact (K X).2.2
  obtain ⟨s, s1, s2⟩ := hgap _ hX
  obtain ⟨J, -, hT⟩ := k1
  obtain ⟨p', q, q0, q1, -, -, -, hT, -⟩ := hT _ hz
  have s3 := hT s (s1.trans (le_max_right _ _))
  have s4 : e*q ≤ e := by nlinarith
  have s5 : p*(j*w) ≤ p*μ + r*t/16 := by
    have x1 : p*(j*w) - p*μ ≤ |p| * ρ' := by
      rw [← mul_sub]
      exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have x2 : |p| * ρ' ≤ (|p|+1)*(r*t/(16*(|p|+1))) := by gcongr; linarith
    have x3 : (|p|+1)*(r*t/(16*(|p|+1))) = r*t/16 := by field_simp
    linarith
  rw [abs_le] at a1 a2 b1 b2 v2
  have := mul_pos hr ht
  linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2, v2.1, v2.2]

/-- **The mean loss of the best fit at price p** has the limit `lossAt p`. -/
theorem priced_loss (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {c : ℝ} (hc : 0 < c)
    {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {p μ : ℝ}
    (hμ : HasDerivAt (fun s => curve (sl f c) (ext f) s 0) μ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ᶠ n : ℕ in atTop, ∀ (τ : ℝ) (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ),
      Fits (w n) τ d → 0 ≤ τ → n*w n*τ ≤ κ → ∀ K, PricedChoice p d K →
      |n*w n*∫ X, listLoss f d (K X) X ∂sampleLaw f n - lossAt (sl f c) (ext f) p| ≤ ε := by
  obtain ⟨m, M, Θ, P⟩ := exists_profile h c
  have hp := slope_price P hμ
  have μ0 := slope_pos h hne hc hp
  have μ1 := slope_le_one P hμ
  obtain ⟨A, V, hA, hV, -, env⟩ := priced_bounds h hne hc hw p
  obtain ⟨η, hη, p₀, hp₀, hread⟩ := reads_price h (by rw [abs_of_pos μ0]; exact μ1) hp (ε/16) (by positivity)
  set v := lossAt (sl f c) (ext f) p
  let s := ε/(4*V)
  have hs : 0 < s := by positivity
  have sV : s*V = ε/4 := by simp only [s]; field_simp
  let N := A^2/(4*s) + |v|
  have hN : 0 < N := by positivity
  let e := min (min η (ε/16)) (ε/(8*N))
  have he : 0 < e := by positivity
  have e1 : e ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : e ≤ ε/16 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : N*(2*e) ≤ ε/4 := by
    calc N*(2*e) ≤ N*(2*(ε/(8*N))) := by gcongr; exact min_le_right _ _
      _ = ε/4 := by field_simp; norm_num
  obtain ⟨D, S, κ, ρ, hκ, hρ, k1, k2, k3, H⟩ := values h hne hc hw (δ := μ/2) (by positivity) (by linarith) he hp₀
  obtain ⟨v1, -⟩ := hread D S e e1 k1 k2 k3
  obtain ⟨κ', hκ', G⟩ := priced_count h hne hc hw hμ (show 0 < min ρ (μ/2) by positivity) he
  refine ⟨min (min κ κ') 1, by positivity, ?_⟩
  filter_upwards [H, G, env (ε/4) (by positivity), width_window hc one_pos hw]
    with n hn hG henv hwin τ d hd hτ0 hτ K hK
  obtain ⟨n2, hpos, -, hone, -⟩ := hwin
  obtain ⟨t1, t3⟩ := le_min_iff.mp hτ
  obtain ⟨t1, t2⟩ := le_min_iff.mp t1
  have Q := hG τ d hd hτ0 t2 K hK
  obtain ⟨E, B, -, i2, vE, iB, vB, henv⟩ := henv
  obtain ⟨iL, pt⟩ := henv τ d hd hτ0 t3 K hK
  have hP := hn τ d hd hτ0 t1 (fun l => if |l*w n - μ| ≤ ρ then μ else l*w n) fun l => by
    split_ifs with h1
    · rwa [abs_sub_comm]
    · rw [sub_self, abs_zero]; exact hρ.le
  generalize w n = w at *
  have := sampleLaw_prob h.h1 n
  have hs0 : 0 < n*w := zero_lt_one.trans_le hone
  have hm := choice_meas hK.meas h.h1 hpos hd (f := f)
  have main := mean_near (Y := fun X => n*w*listLoss f d (K X) X) (E := E) (B := B) (A := A) (b := ε/4)
    (V := V) (v := v) (ε := ε/8) (s := s) (η := 2*e) (U := {X | e < |n*w*listLoss f d (K X) X - D μ|}) hs
    (iL.const_mul _) i2 iB ?_ vE vB
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hm.const_mul _).sub_const _)))
    ?_ (fun X hX => ?_) (by positivity)
  · rw [integral_const_mul] at main
    change _ ≤ ε/8 + s*V + ε/4 + N*(2*e) at main
    linarith
  · filter_upwards [pt] with X hX
    have x0 : 0 ≤ n*w*listLoss f d (K X) X := mul_nonneg hs0.le (histLoss_nonneg _ _ _)
    rwa [abs_of_nonneg x0]
  · refine (measureReal_mono (s₂ := _ ∪ _) fun X hX => ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add Q hP).trans (by linarith)))
    by_cases hf : min ρ (μ/2) < |(K X)*w - μ|
    · exact .inl hf
    · have hf := not_lt.mp hf
      refine .inr ⟨K X, ?_, .inl ?_⟩
      · have := (abs_le.mp (hf.trans (min_le_right _ _))).1; linarith
      · rw [ite_eq_left (hf.trans (min_le_left _ _))]; exact hX
  · have x1 := abs_le.mp (not_lt.mp (Set.notMem_ofPred_iff.mp hX))
    have x2 := abs_le.mp v1
    rw [abs_le]; constructor <;> linarith [x1.1, x1.2, x2.1, x2.2]

end OracleCount.CountCurve
