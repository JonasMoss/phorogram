import NumberPrice.Even
import CountCurve.JointRow
import CountCurve.WideRegime

/-! # Hindsight

The least loss over all numbers of bins tends to the least limiting loss over all prices. With equal bins
added to the list it tends to the smaller of that and the least loss of equal bins. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

variable {f : ℝ → ℝ}

/-- The least limiting loss of fits, over all prices of both signs. -/
def leastFit (f : ℝ → ℝ) (c : ℝ) : ℝ := ⨅ p : ℝ, lossAt (sl f c) (ext f) p

/-- The least limiting loss of equal bins. -/
def leastEven (f : ℝ → ℝ) (c : ℝ) : ℝ := ⨅ z : Ioc (0:ℝ) 1, evenCurve f c z

/-- Every price is a price for some number of bins. -/
theorem price_exists (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {c : ℝ} (hc : 0 < c)
    (p : ℝ) : ∃ z, 0 < z ∧ z ≤ 1 ∧ IsPrice (sl f c) (ext f) z p := by
  obtain ⟨m, M, Θ, P⟩ := exists_profile h c
  have done : ∀ q : ℝ, q ≠ 0 → ∃ z, 0 < z ∧ z ≤ 1 ∧ IsPrice (sl f c) (ext f) z q := fun q hq =>
    ⟨_, slope_pos h hne hc (slope_price P (price_slope P hq)), slope_le_one P (price_slope P hq),
      slope_price P (price_slope P hq)⟩
  rcases ne_or_eq p 0 with hp | hp
  · exact done p hp
  subst hp
  choose z z0 z1 hz using fun m : ℕ => done (1/((m:ℝ)+1)) (by positivity)
  obtain ⟨y, hy, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := z)
    (fun m => (⟨(z0 m).le, z1 m⟩ : z m ∈ Icc (0:ℝ) 1))
  have t1 : Tendsto (fun m : ℕ => 1/((φ m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hP : IsPrice (sl f c) (ext f) y 0 := fun s => by
    have t2 : Tendsto (fun m : ℕ => curve (sl f c) (ext f) 0 0 + 1/((φ m:ℝ)+1) -
        1/((φ m:ℝ)+1)*z (φ m)) atTop (𝓝 (curve (sl f c) (ext f) 0 0 + 0 - 0*y)) :=
      (t1.const_add _).sub (t1.mul hlim)
    have t3 : Tendsto (fun m : ℕ => curve (sl f c) (ext f) s 0 - s*z (φ m)) atTop
        (𝓝 (curve (sl f c) (ext f) s 0 - s*y)) := (hlim.const_mul s).const_sub _
    have := le_of_tendsto_of_tendsto' t3 t2 fun m => by
      have a1 := hz (φ m) s
      have a2 := P.curve_price (q := 0) (1/((φ m:ℝ)+1)) 0 (by norm_num)
      rw [sub_zero, abs_of_pos (by positivity)] at a2
      linarith
    linarith
  exact ⟨y, slope_pos h hne hc hP, hy.2, hP⟩

theorem lossAt_pos (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {c : ℝ} (hc : 0 < c)
    (p : ℝ) : 0 < lossAt (sl f c) (ext f) p := by
  obtain ⟨z, z0, z1, hz⟩ := price_exists h hne hc p
  obtain ⟨a, ha, H⟩ := loss_low h hne hc
  have := ha.trans_le (H z z0 z1 _ _ (reads_price h (by rwa [abs_of_pos z0]) hz))
  exact pos_of_mul_pos_right this (sq_nonneg z)

/-- D is nowhere much smaller than the loss at some price. -/
theorem touch_low {θ F D S : ℝ → ℝ} {m M Θ p₀ e z : ℝ} (P : Profile θ F m M Θ) (H : Touch θ F D S p₀ e)
    (hz : |z| ≤ 1) : ∃ s, lossAt θ F s ≤ D z + 2*e := by
  obtain ⟨J, hJ, H⟩ := H
  obtain ⟨p, q, q0, q1, -, hD, -, -, a2, -, a4⟩ := H z hz
  refine ⟨p, ?_⟩
  have hq : |q| ≤ 1/2 := by rw [abs_of_pos q0]; linarith
  have b1 := lossAt_chord P p q0 (by linarith)
  have b2 := P.curve_le_at p hq hJ
  have hD' : D z*q = curveAt θ F p q J - curveAt θ F p 0 J := by rw [hD]; field_simp
  refine le_of_mul_le_mul_left (a := q) ?_ q0
  linarith

/-- The least of finitely many losses, one of which is under the envelope E, if it is near v outside a
small set. -/
theorem least_near {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Finite ι]
    {ℓ : ι → Ω → ℝ} (hm : ∀ i, Measurable (ℓ i)) (h0 : ∀ i x, 0 ≤ ℓ i x) (i₀ : ι) {E : Ω → ℝ} {A V v ε : ℝ}
    (hV : 0 < V) (hε : 0 < ε) (iE : Integrable E μ) (i2 : Integrable (fun x => E x^2) μ)
    (vE : ∫ x, E x^2 ∂μ ≤ V) (hE : ∀ᵐ x ∂μ, ℓ i₀ x ≤ A*E x) {U : Set Ω}
    (hU : μ.real U ≤ ε/4/(A^2/(4*(ε/(4*V))) + |v| + 1))
    (lo : ∀ x ∉ U, ∀ i, v - ε/4 ≤ ℓ i x) (up : ∀ x ∉ U, ∃ i, ℓ i x ≤ v + ε/4) :
    |∫ x, ⨅ i, ℓ i x ∂μ - v| ≤ ε := by
  have : Nonempty ι := ⟨i₀⟩
  have mY : Measurable fun x => ⨅ i, ℓ i x := Measurable.iInf hm
  have b0 (x) : BddBelow (range fun i => ℓ i x) := (finite_range _).bddBelow
  have y0 (x) : 0 ≤ ⨅ i, ℓ i x := le_ciInf fun i => h0 i x
  have y1 : ∀ᵐ x ∂μ, |⨅ i, ℓ i x| ≤ A*E x := by
    filter_upwards [hE] with x hx
    rw [abs_of_nonneg (y0 x)]; exact (ciInf_le (b0 x) i₀).trans hx
  have hs : 0 < ε/(4*V) := by positivity
  have main := mean_near (Y := fun x => ⨅ i, ℓ i x) (E := E) (B := fun _ => 0) (A := A) (b := 0) (V := V)
    (v := v) (ε := ε/4) (s := ε/(4*V)) (U := {x | ε/4 < |(⨅ i, ℓ i x) - v|}) hs
    ((iE.const_mul A).mono' mY.aestronglyMeasurable y1) i2 (integrable_const _)
    (by simpa using y1) vE (by simp)
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp (mY.sub_const _)))
    ((measureReal_mono fun x hx => ?_).trans hU) (fun x hx => not_lt.mp (notMem_ofPred_iff.mp hx))
    (by positivity)
  · have e1 : ε/(4*V)*V = ε/4 := by field_simp
    have e2 : (A^2/(4*(ε/(4*V))) + |v|)*(ε/4/(A^2/(4*(ε/(4*V))) + |v| + 1)) ≤ ε/4 := by
      have : 0 ≤ A^2/(4*(ε/(4*V))) + |v| := by positivity
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · by_contra hxU
    refine absurd (show ε/4 < |(⨅ i, ℓ i x) - v| from hx) (not_lt.mpr ?_)
    obtain ⟨i, hi⟩ := up x hxU
    have l1 : v - ε/4 ≤ ⨅ i, ℓ i x := le_ciInf (lo x hxU)
    have l2 := (ciInf_le (b0 x) i).trans hi
    rw [abs_le]; constructor <;> linarith

/-- **Hindsight over the numbers of bins is hindsight over the prices**, in the limit. With equal bins added
the limit is the smaller of the two least losses. -/
theorem least_limit (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {c : ℝ} (hc : 0 < c)
    {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ᶠ n : ℕ in atTop, ∀ (τ : ℝ) (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ),
      Fits (w n) τ d → 0 ≤ τ → n*w n*τ ≤ κ →
      |n*w n*meanHindsight f d - leastFit f c| ≤ ε ∧
      |n*w n*∫ X, hindsight f (joint d) X ∂sampleLaw f n - min (leastFit f c) (leastEven f c)| ≤ ε := by
  obtain ⟨m, M, Θ, P⟩ := exists_profile h c
  set F := leastFit f c with hF
  set G := leastEven f c with hG
  have bF : BddBelow (range fun p : ℝ => lossAt (sl f c) (ext f) p) :=
    ⟨0, forall_mem_range.mpr fun p => (lossAt_pos h hne hc p).le⟩
  have bG : BddBelow (range fun z : Ioc (0:ℝ) 1 => evenCurve f c z) :=
    ⟨0, forall_mem_range.mpr fun z => evenCurve_nonneg f hc z.2.1⟩
  have F0 : 0 ≤ F := Real.iInf_nonneg fun p => (lossAt_pos h hne hc p).le
  have G0 : 0 ≤ G := Real.iInf_nonneg fun z => evenCurve_nonneg f hc z.2.1
  -- a best price and a best number of equal bins, up to ε/16
  have : Nonempty (Ioc (0:ℝ) 1) := ⟨⟨1, by simp⟩⟩
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt (show ⨅ p : ℝ, lossAt (sl f c) (ext f) p < F + ε/16 by
    change F < _; linarith)
  obtain ⟨z, z0, z1, hz⟩ := price_exists h hne hc p
  obtain ⟨⟨y, y0, y1⟩, hy⟩ := exists_lt_of_ciInf_lt (show ⨅ z : Ioc (0:ℝ) 1, evenCurve f c z < G + ε/16 by
    change G < _; linarith)
  dsimp only at hy
  obtain ⟨r, hr, hyr⟩ := Metric.continuousAt_iff.mp (evenCurve_cont f c y0) (ε/16) (by positivity)
  obtain ⟨A, a₁, V, hA, -, hV, Hb⟩ := bounds h hne hc hw (δ := 1/2) (by norm_num)
  obtain ⟨a, ha, Hlow⟩ := cuts_low h hne hc hw
  let δ := min (min (z/2) (y/2)) √(a/(F+G+1))
  have hδ : 0 < δ := by positivity
  have d1 : δ ≤ z/2 := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ y/2 := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ^2*(F+G+1) ≤ a := by
    rw [← le_div_iff₀ (by positivity)]
    exact (pow_le_pow_left₀ hδ.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
  obtain ⟨η, hη, p₀, hp₀, hread⟩ := reads_price h (by rwa [abs_of_pos z0]) hz (ε/16) (by positivity)
  let N := fun v : ℝ => A^2/(4*(ε/(4*V))) + |v| + 1
  have hN : ∀ v, 0 < N v := fun v => by positivity
  let e := min (min η (ε/16)) (min (ε/4/N F) (ε/4/N (min F G))/2)
  have he : 0 < e := lt_min (by positivity) (half_pos (lt_min (div_pos (by positivity) (hN _))
    (div_pos (by positivity) (hN _))))
  have e1 : e ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : e ≤ ε/16 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : 2*e ≤ min (ε/4/N F) (ε/4/N (min F G)) := by
    linarith [min_le_right (min η (ε/16)) (min (ε/4/N F) (ε/4/N (min F G))/2)]
  obtain ⟨D, S, κ, ρ, hκ, hρ, k1, k2, k3, H⟩ := values h hne hc hw hδ (by linarith) he hp₀
  obtain ⟨v1, -⟩ := hread D S e e1 k1 k2 k3
  have v1 := abs_le.mp v1
  refine ⟨min κ 1, by positivity, ?_⟩
  filter_upwards [H, Hb, Hlow, even_values h hc hw hδ he, width_window hc
    (show 0 < min (min (min ρ (z/2)) (min r (y/2))) (1/2) by positivity) hw]
    with n hn hb hlow heven hwin τ d hd hτ0 hτ
  obtain ⟨n2, hpos, hle, hone, -⟩ := hwin
  obtain ⟨hle, w5⟩ := le_min_iff.mp hle
  obtain ⟨hle, hle'⟩ := le_min_iff.mp hle
  obtain ⟨w1, w2⟩ := le_min_iff.mp hle
  obtain ⟨w3, w4⟩ := le_min_iff.mp hle'
  obtain ⟨E, -, iE, i2, vE, hb⟩ := hb
  obtain ⟨-, -, -, hb⟩ := hb τ d hd hτ0 (hτ.trans (min_le_right _ _))
  have hP := hn τ d hd hτ0 (hτ.trans (min_le_left _ _)) (fun l => if |l*w n - z| ≤ ρ then z else l*w n)
    fun l => by
      split_ifs with h1
      · rwa [abs_sub_comm]
      · rw [sub_self, abs_zero]; exact hρ.le
  generalize w n = w at *
  have := sampleLaw_prob h.h1 n
  have := numbers_finite hpos
  have hs0 : 0 < n*w := zero_lt_one.trans_le hone
  obtain ⟨j, j1, j2⟩ := number_near hpos (show w ≤ 1 by linarith) le_rfl
  obtain ⟨kz, kz1, kz2⟩ := number_near hpos (show w ≤ z by linarith) z1
  obtain ⟨ky, ky1, ky2⟩ := number_near hpos (show w ≤ y by linarith) y1
  let U₁ : Set (Fin n → ℝ) := {X | ∃ k : Numbers w, δ ≤ k*w ∧
    (e < |n*w*listLoss f d k X - D (if |k*w - z| ≤ ρ then z else k*w)| ∨
      e < |cgap f d k X - (D (if |k*w - z| ≤ ρ then z else k*w) -
        S (if |k*w - z| ≤ ρ then z else k*w))|)}
  let U₂ : Set (Fin n → ℝ) := {X | ∃ k : Numbers w, δ ≤ k*w ∧
    e < |n*w*histLoss f X (cutBins (evenCuts k)) - evenCurve f c (k*w)|}
  have hU : (sampleLaw f n).real (U₁ ∪ U₂) ≤ 2*e :=
    (measureReal_union_le _ _).trans ((add_le_add hP heven).trans (by linarith))
  -- few bins
  have few : ∀ (k : Numbers w) (q : Fin (k+1) → ℝ) (X : Fin n → ℝ), BinNumber.Cuts q → ¬ δ ≤ k*w →
      F + G + 1 ≤ n*w*histLoss f X (cutBins q) := fun k q X hq hk => by
    have h1 := hlow k q X k.2.1 hq
    have h2 : ((k:ℕ)*w)^2 ≤ δ^2 := pow_le_pow_left₀ (by positivity) (not_le.mp hk).le 2
    have h3 : 0 ≤ n*w*histLoss f X (cutBins q) := mul_nonneg hs0.le (histLoss_nonneg _ _ _)
    refine le_of_mul_le_mul_left (a := δ^2) ?_ (by positivity)
    exact d3.trans (h1.trans (mul_le_mul_of_nonneg_right h2 h3))
  have lowF : ∀ X ∉ U₁, ∀ k : Numbers w, F - ε/4 ≤ n*w*listLoss f d k X := fun X hX k => by
    by_cases hk : δ ≤ k*w
    · have x1 : |n*w*listLoss f d k X - D (if |k*w - z| ≤ ρ then z else k*w)| ≤ e := by
        by_contra hlt; exact hX ⟨k, hk, .inl (not_le.mp hlt)⟩
      obtain ⟨s, hs⟩ := touch_low P k1 (z := if |k*w - z| ≤ ρ then z else k*w) (by
        split_ifs
        · rwa [abs_of_pos z0]
        · rw [abs_of_nonneg (by positivity)]; exact k.2.2)
      have x2 : F ≤ lossAt (sl f c) (ext f) s := ciInf_le bF s
      linarith [(abs_le.mp x1).1]
    · have := few k (d k X) X ((hd.near k X).wide.cuts hpos) hk
      change F - ε/4 ≤ n*w*histLoss f X (cutBins (d k X))
      linarith
  have upF : ∀ X ∉ U₁, n*w*listLoss f d kz X ≤ F + ε/4 := fun X hX => by
    have x1 : |n*w*listLoss f d kz X - D (if |kz*w - z| ≤ ρ then z else kz*w)| ≤ e := by
      by_contra hlt; exact hX ⟨kz, by linarith, .inl (not_le.mp hlt)⟩
    rw [ite_eq_left (by rw [abs_le]; constructor <;> linarith)] at x1
    linarith [(abs_le.mp x1).2]
  have lowG : ∀ X ∉ U₂, ∀ k : Numbers w, G - ε/4 ≤ n*w*histLoss f X (cutBins (evenCuts k)) :=
    fun X hX k => by
      by_cases hk : δ ≤ k*w
      · have x1 : |n*w*histLoss f X (cutBins (evenCuts k)) - evenCurve f c (k*w)| ≤ e := by
          by_contra hlt; exact hX ⟨k, hk, not_le.mp hlt⟩
        have x2 : G ≤ evenCurve f c (k*w) := ciInf_le bG ⟨k*w, hδ.trans_le hk, k.2.2⟩
        linarith [(abs_le.mp x1).1]
      · have := few k (evenCuts k) X (evenCuts_cuts k.2.1) hk
        linarith
  have upG : ∀ X ∉ U₂, n*w*histLoss f X (cutBins (evenCuts ky)) ≤ G + ε/4 := fun X hX => by
    have x1 : |n*w*histLoss f X (cutBins (evenCuts ky)) - evenCurve f c (ky*w)| ≤ e := by
      by_contra hlt; exact hX ⟨ky, by linarith, not_le.mp hlt⟩
    have x2 := hyr (x := ky*w) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at x2
    linarith [(abs_le.mp x1).2, (abs_lt.mp x2).2]
  have env : ∀ᵐ X ∂sampleLaw f n, n*w*listLoss f d j X ≤ A*E X := by
    filter_upwards [hb] with X hX; exact hX.1 j (by linarith)
  have scale : ∀ {ι : Type} (g : ι → ℝ), n*w*(⨅ i, g i) = ⨅ i, n*w*g i := fun g =>
    Real.mul_iInf_of_nonneg hs0.le _
  constructor
  · have main := least_near (μ := sampleLaw f n) (ℓ := fun (k : Numbers w) X => n*w*listLoss f d k X)
      (fun k => (hd.loss_meas hpos h.h1 k).const_mul _)
      (fun k X => mul_nonneg hs0.le (histLoss_nonneg _ _ _)) j (v := F) hV hε iE i2 vE env
      (hU.trans (e3.trans (min_le_left _ _)))
      (fun X hX => lowF X fun hx => hX (.inl hx)) (fun X hX => ⟨kz, upF X fun hx => hX (.inl hx)⟩)
    simp_rw [← scale] at main
    rw [integral_const_mul] at main
    exact main
  · have main := least_near (μ := sampleLaw f n)
      (ℓ := fun (i : Numbers w ⊕ Numbers w) X => n*w*listLoss f (joint d) i X)
      (fun i => (joint_meas h.h1 hpos hd i).const_mul _)
      (fun i X => mul_nonneg hs0.le (histLoss_nonneg _ _ _)) (.inl j) (v := min F G) hV hε iE i2 vE env
      (hU.trans (e3.trans (min_le_right _ _))) (fun X hX i => ?_) (fun X hX => ?_)
    · simp_rw [← scale] at main
      rw [integral_const_mul] at main
      exact main
    · rcases i with k | k
      · have := lowF X (fun hx => hX (.inl hx)) k
        change _ ≤ n*w*listLoss f d k X
        linarith [min_le_left F G]
      · have := lowG X (fun hx => hX (.inr hx)) k
        change _ ≤ n*w*histLoss f X (cutBins (evenCuts k))
        linarith [min_le_right F G]
    · rcases le_total F G with hFG | hFG
      · rw [min_eq_left hFG]
        exact ⟨.inl kz, upF X fun hx => hX (.inl hx)⟩
      · rw [min_eq_right hFG]
        exact ⟨.inr ky, upG X fun hx => hX (.inr hx)⟩

end OracleCount.CountCurve
