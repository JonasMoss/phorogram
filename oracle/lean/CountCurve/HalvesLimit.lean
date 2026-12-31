import CountCurve.HalvesRow
import CountCurve.HalfNoise

/-! # The regret of the choice by two halves -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

section row
variable {f : ℝ → ℝ} {n b : ℕ} {w v τ σ C a Λ l₀ : ℝ} {R Z : (Fin n → ℝ) → ℝ}
  {R' Z' : (Fin b → ℝ) → ℝ} {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ}
  {d : ∀ k : Numbers v, (Fin b → ℝ) → Fin (k + 1) → ℝ} {m : Numbers w → Numbers v}
  {s : Fin b ⊕ Fin b → Fin n} {K : (Fin n → ℝ) → Numbers w}

/-- The samples of size b on which some fit has a mean over the other half that is off by t. -/
def crossBad (f : ℝ → ℝ) (d : ∀ k : Numbers v, (Fin b → ℝ) → Fin (k + 1) → ℝ) (δ t : ℝ) :
    Set ((Fin b → ℝ) × (Fin b → ℝ)) := {p | ∃ k : Numbers v, δ ≤ k*v ∧
      t ≤ b*v*|crossErr f p.1 p.2 (d k p.1) - center f p.2|}

theorem halves_regret (H : Control f n w C a R Z) (H' : Control f b v C a R' Z') (h : H1Density f)
    (hC : 0 < C) (ha : 0 < a) (hw : Scale n w τ Λ) (hv : Scale b v σ Λ) (hs : Function.Injective s)
    (hc : Fits w τ c) (hd : Fits v σ d) (hm : ∀ k, |m k*v - k*w| ≤ v)
    (hK : HalvesChoice c d s m K) (hl : 0 < l₀) (hlow : l₀ ≤ n*w*w^2) {B : ℝ} (hB : 0 < B)
    (hBX : ∀ᵐ X ∂sampleLaw f n, n*w*listLoss f c (K X) X ≤ B*envs w v Z Z' s X)
    {G : ℝ → ℝ} {δ t q : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hq : 0 < q) (hvδ : v ≤ δ/2)
    (full : (sampleLaw f n).real (unsettled f c (fun k => G (m k*v)) δ t) ≤ t)
    (half : (sampleLaw f b).real (unsettled f d (fun j => G (j*v)) (δ/2) t) ≤ t)
    (cross : ((sampleLaw f b).prod (sampleLaw f b)).real (crossBad f d (δ/2) t) ≤ t) :
    n*w*(∫ X, listLoss f c (K X) X ∂sampleLaw f n - ∫ X, hindsight f c X ∂sampleLaw f n) ≤
      6*t + B*(q*(9*(2*C+2)) + (5*t + B*(9*(2*C+2))/(a*l₀/δ^2))/q) := by
  have := sampleLaw_prob h n
  have := sampleLaw_prob h b
  have hw0 := hw.pos
  have hv0 := hv.pos
  have := numbers_finite hw0
  have hs0 : 0 < n*w := zero_lt_one.trans_le hw.one
  have hs1 : 0 < b*v := zero_lt_one.trans_le hv.one
  obtain ⟨m0, m1, m2, m3, m4⟩ := envs_moments H H' h hC hw hv hs
  obtain ⟨i1, i2⟩ := H.choice_int h hw0 hC ha hc hK.meas hw.tol
  have P := parts_law (n := n) h hs
  have P₁ : MeasurePreserving (part₁ s) (sampleLaw f n) (sampleLaw f b) :=
    measurePreserving_fst.comp P
  have P₂ : MeasurePreserving (part₂ s) (sampleLaw f n) (sampleLaw f b) :=
    measurePreserving_snd.comp P
  have P' : MeasurePreserving (fun X => (part₂ s X, part₁ s X)) (sampleLaw f n)
      ((sampleLaw f b).prod (sampleLaw f b)) := Measure.measurePreserving_swap.comp P
  let U := unsettled f c (fun k => G (m k*v)) δ t ∪
    (part₁ s ⁻¹' unsettled f d (fun j => G (j*v)) (δ/2) t ∪
    (part₂ s ⁻¹' unsettled f d (fun j => G (j*v)) (δ/2) t ∪
    ((fun X => (part₁ s X, part₂ s X)) ⁻¹' crossBad f d (δ/2) t ∪
      (fun X => (part₂ s X, part₁ s X)) ⁻¹' crossBad f d (δ/2) t)))
  have hU : (sampleLaw f n).real U ≤ 5*t := by
    have u1 := (pull_le P₁ _).trans half
    have u2 := (pull_le P₂ _).trans half
    have u3 := (pull_le P _).trans cross
    have u4 := (pull_le P' _).trans cross
    refine (measureReal_union_le _ _).trans ?_
    refine (add_le_add full ((measureReal_union_le _ _).trans (add_le_add u1
      ((measureReal_union_le _ _).trans (add_le_add u2 ((measureReal_union_le _ _).trans
        (add_le_add u3 u4))))))).trans_eq (by ring)
  refine list_regret (L := fun k => listLoss f c k) (z := fun k : Numbers w => k*w) (δ := δ)
    (g := fun k X => gapOf f X (cutBins (c k X)) -
      b*v/(n*w)*splitGap (d (m k)) (part₁ s X) (part₂ s X)) (U := U) (Y := envs w v Z Z' s)
    (t := 6*t) (A := a*l₀/δ^2) hs0 (by positivity) (by positivity) hB hq
    (fun k X => histLoss_nonneg _ _ _) i1 i2 (fun X o => ?_) (fun X => ?_) m0 m1 m2 m3 m4 hBX ?_ hU
    fun X hX k j hk hj => ?_
  · have := hK.best X o
    unfold gapOf listLoss; linarith
  · unfold envs
    linarith [env_ge H hw X, env_ge H' hv (part₁ s X), env_ge H' hv (part₂ s X)]
  · filter_upwards [H.all] with X h2 k hk
    have hk0 : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
    have h3 := (h2 k (c k X) τ k.2.1 k.2.2 (hc.near k X)).2.1
    have h4 : w^2/δ^2 ≤ 1/((k:ℕ):ℝ)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc _ = ((k:ℕ)*w)^2 := by ring
        _ ≤ δ^2 := pow_le_pow_left₀ (by positivity) hk.le 2
    calc a*l₀/δ^2 ≤ a*(n*w*w^2)/δ^2 := by gcongr
      _ = n*w*a*(w^2/δ^2) := by ring
      _ ≤ n*w*a*(1/((k:ℕ):ℝ)^2) := by gcongr
      _ = n*w*(a/((k:ℕ):ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hs0.le
  · obtain ⟨x1, x2⟩ := not_or.mp hX
    obtain ⟨x2, x3⟩ := not_or.mp x2
    obtain ⟨x3, x4⟩ := not_or.mp x3
    obtain ⟨x4, x5⟩ := not_or.mp x4
    have low : ∀ k : Numbers w, δ ≤ k*w → δ/2 ≤ m k*v := fun k hk => by
      linarith [(abs_le.mp (hm k)).1]
    have y1 : |n*w*(gapOf f X (cutBins (c k X)) - gapOf f X (cutBins (c j X))) -
        (G (m k*v) - G (m j*v))| ≤ t := by
      by_contra hlt; exact x1 ⟨k, j, hk, hj, not_le.mp hlt⟩
    have y : ∀ V, V ∉ unsettled f d (fun j => G (j*v)) (δ/2) t →
        |b*v*(gapOf f V (cutBins (d (m k) V)) - gapOf f V (cutBins (d (m j) V))) -
          (G (m k*v) - G (m j*v))| ≤ t := fun V hV => by
      by_contra hlt; exact hV ⟨m k, m j, low k hk, low j hj, not_le.mp hlt⟩
    have z : ∀ V W, (V, W) ∉ crossBad f d (δ/2) t → ∀ k : Numbers w, δ ≤ k*w →
        |b*v*(crossErr f V W (d (m k) V) - center f W)| ≤ t := fun V W hV k hk => by
      rw [abs_mul, abs_of_pos hs1]
      by_contra hlt; exact hV ⟨m k, low k hk, (not_le.mp hlt).le⟩
    have cut : ∀ i V, BinNumber.Cuts (d i V) := fun i V => (hd.near i V).wide.cuts hv0
    have y2 := y _ x2
    have y3 := y _ x3
    have z1 := z _ _ x4 k hk
    have z2 := z _ _ x4 j hj
    have z3 := z _ _ x5 k hk
    have z4 := z _ _ x5 j hj
    rw [splitGap_eq h (cut _ _) (cut _ _), splitGap_eq h (cut _ _) (cut _ _)]
    generalize part₁ s X = V at *
    generalize part₂ s X = W at *
    have e : ∀ x y : ℝ, n*w*(x - b*v/(n*w)*y) = n*w*x - b*v*y := fun x y => by
      have := hs0.ne'
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ this]
    rw [mul_sub, e, e]
    rw [abs_le] at y1 y2 y3 z1 z2 z3 z4 ⊢
    constructor <;> linarith [y1.1, y1.2, y2.1, y2.2, y3.1, y3.2, z1.1, z1.2, z2.1, z2.2, z3.1,
      z3.2, z4.1, z4.2]
end row

/-- Widths given along a subsequence of the sample sizes extend to all sample sizes. -/
theorem fill_widths {y : ℕ → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ) {a : ℝ}
    (hlim : Tendsto (fun i => (φ i:ℝ)^(1/3:ℝ) * y i) atTop (𝓝 a)) :
    ∃ v : ℕ → ℝ, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * v n) atTop (𝓝 a) ∧ ∀ i, v (φ i) = y i := by
  classical
  let v : ℕ → ℝ := fun n => if h : ∃ i, φ i = n then y h.choose else a * (n:ℝ)^(-(1/3):ℝ)
  have e : ∀ i, v (φ i) = y i := fun i => by
    have hx : ∃ j, φ j = φ i := ⟨i, rfl⟩
    simp only [v, dite_eq_left hx]
    rw [hφ.injective hx.choose_spec]
  refine ⟨v, Metric.tendsto_atTop.mpr fun ε hε => ?_, e⟩
  obtain ⟨I, hI⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨max (φ I) 1, fun n hn => ?_⟩
  by_cases hr : ∃ i, φ i = n
  · obtain ⟨i, rfl⟩ := hr
    rw [e]
    exact hI i (hφ.le_iff_le.mp ((le_max_left _ _).trans hn))
  · have p : (0:ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
    have e : (n:ℝ)^(1/3:ℝ) * v n = a := by
      simp only [v, dite_eq_right hr]
      rw [mul_left_comm, ← Real.rpow_add p]; norm_num
    rw [e, dist_self]; exact hε

/-- The rows of a sequence with n^(1/3) w → r. -/
theorem rows_along {N : ℕ → ℕ} (hN : StrictMono N) {w τ : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hw : Tendsto (fun i => (N i:ℝ)^(1/3:ℝ) * w i) atTop (𝓝 r)) (hτ : ∀ i, 0 ≤ τ i)
    (hτ0 : Tendsto (fun i => N i * w i * τ i) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, w i ≤ ε ∧ 2 ≤ N i ∧ r^3/2 ≤ N i*w i*w i^2 ∧
      Scale (N i) (w i) (τ i) (r^3+1) := by
  obtain ⟨W, hW, eW⟩ := fill_widths hN hw
  have tN := hN.tendsto_atTop
  have hr3 : 0 < r^3 := by positivity
  filter_upwards [tN.eventually (width_window hr (show 0 < min ε (1/2) by positivity) hW),
    ((cube_limit hW).comp tN).eventually
    (Icc_mem_nhds (show r^3/2 < r^3 from half_lt_self hr3) (lt_add_one _)),
    hτ0.eventually (gt_mem_nhds zero_lt_one)] with i h1 h2 h3
  simp only [Function.comp, eW] at h1 h2
  have e : (N i:ℝ)*w i^3 = N i*w i*w i^2 := by ring
  rw [e] at h2
  obtain ⟨h4, h5⟩ := le_min_iff.mp h1.2.2.1
  exact ⟨h4, h1.1, h2.1, h1.2.1, h5, h1.2.2.2.1, hτ i, h3.le, h2.2⟩

/-- Small numbers that make the bound for the regret small. -/
theorem small_total {B M A η p u : ℝ} (hB : 0 < B) (hM : 0 < M) (hA : 0 < A) (hη : 0 < η)
    (hp : 0 < p) (hu : 0 < u) : ∃ q δ t : ℝ, 0 < q ∧ 0 < δ ∧ 0 < t ∧
      p*t + B*(q*M + (u*t + B*M/(A/δ^2))/q) ≤ 3*η := by
  let q := η/(B*M)
  have hq : 0 < q := by positivity
  let δ := min 1 (η*q*A/(B*(B*M)))
  have hδ : 0 < δ := by positivity
  let t := η/(p + u*B/q)
  have ht : 0 < t := by positivity
  refine ⟨q, δ, t, hq, hδ, ht, ?_⟩
  have u1 : B*(q*M) = η := by simp only [q]; field_simp
  have u2 : p*t + B*(u*t/q) = η := by simp only [t]; field_simp
  have u3 : B*(B*M/(A/δ^2)/q) ≤ η := by
    have d1 : δ ≤ 1 := min_le_left _ _
    have d2 : δ ≤ η*q*A/(B*(B*M)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at d2
    have d3 : δ^2 ≤ δ := by nlinarith
    have e2 : B*(B*M/(A/δ^2)/q) = δ^2*(B*(B*M))/(q*A) := by field_simp
    rw [e2, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right d3 (show 0 ≤ B*(B*M) by positivity)
    linarith
  have e3 : p*t + B*(q*M + (u*t + B*M/(A/δ^2))/q) =
      B*(q*M) + (p*t + B*(u*t/q)) + B*(B*M/(A/δ^2)/q) := by ring
  rw [e3]; linarith

/-- From the scaled regret to the ratio. -/
theorem ratio_lt {s E H b a l₀ w : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 1 < b) (hl : 0 < l₀)
    (hlow : l₀ ≤ s*w^2) (hH : a*w^2 ≤ H) (h : s*(E - H) ≤ (b-1)/2*(a*l₀)) : E/H < b := by
  have h6 : a*l₀ ≤ s*H := by
    calc _ ≤ a*(s*w^2) := by gcongr
      _ = s*(a*w^2) := by ring
      _ ≤ _ := by gcongr
  have hpos : 0 < H := by
    have : 0 < s*H := lt_of_lt_of_le (by positivity) h6
    exact (pos_iff_pos_of_mul_pos this).mp hs
  rw [div_lt_iff₀ hpos]
  have h7 : s*(E - H) ≤ s*((b-1)/2*H) := by
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ (b-1)/2 by linarith)
    linarith
  have h8 := le_of_mul_le_mul_left h7 hs
  nlinarith [mul_pos (sub_pos.mpr hb) hpos]

end OracleCount.CountCurve
