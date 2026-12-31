module

public import TautString.NearProb
public import TautString.Hist
public import TautString.Point

/-! # The slope of the string at a point is a slope of a majorant

Section 5 of the note, steps 1 to 4. Let f be monotone near x with f'(x) ≠ 0. For large K and n,
outside an event of small probability, every string of the sample is concave within K n^{-1/3} of x
and touches the lower wall at both ends of its piece around x (`string_above`), or it is convex there
and touches the upper wall if f is nondecreasing (`string_below`). `string_fits` is the hypothesis of
`slope_tendsto`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f F : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {x d h δ κ θ p q η : ℝ} {ε lo hi : ℕ → ℝ}

/-! ### Curvature -/

/-- **Inequality (4)**, with the constant θ/4 of the note. -/
theorem bend_of (hθ : 0 < θ) (hc : ContinuousOn f (Icc (x-3*δ) (x+3*δ)))
    (hF : ∀ y z, x - 3*δ ≤ y → y ≤ z → z ≤ x + 3*δ → F z - F y = ∫ s in y..z, f s)
    (ha : AntitoneOn f (Icc (x-3*δ) (x+3*δ)))
    (hd : ∀ s ∈ Icc (x-3*δ) (x+3*δ), |f s - f x + θ*(s-x)| ≤ θ/100*|s-x|) :
    Bend F x δ (θ/4) := by
  have hint {y z : ℝ} (h1 : x - 3*δ ≤ y) (h2 : y ≤ z) (h3 : z ≤ x + 3*δ) :
      IntervalIntegrable f volume y z :=
    (hc.mono (by rw [uIcc_of_le h2]; exact Icc_subset_Icc h1 h3)).intervalIntegrable
  refine ⟨fun y c z h1 h2 h3 h4 => ?_, fun y c z h1 h2 h3 h4 h5 => ?_⟩
  · have a1 : f c * (c-y) ≤ F c - F y := by
      rw [hF y c h1 h2.le (by linarith)]
      have := intervalIntegral.integral_mono_on (μ := volume) h2.le intervalIntegrable_const
        (hint h1 h2.le (by linarith)) (f := fun _ => f c) fun s hs =>
          ha ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith, by linarith⟩ hs.2
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
    have a2 : F z - F c ≤ f c * (z-c) := by
      rw [hF c z (by linarith) h3.le h4]
      have := intervalIntegral.integral_mono_on (μ := volume) h3.le
        (hint (by linarith) h3.le h4) intervalIntegrable_const (g := fun _ => f c) fun s hs =>
          ha ⟨by linarith, by linarith⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs.1
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
    have b1 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 h3.le)
    have b2 := mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 h2.le)
    unfold curv
    linarith
  · set μ := max (c-y) (z-c) with hμ
    have m1 : c - y ≤ μ := le_max_left _ _
    have m2 : z - c ≤ μ := le_max_right _ _
    have m3 : μ ≤ z - y := max_le (by linarith) (by linarith)
    obtain ⟨g1, g2⟩ := abs_le.1 h5
    have line (a b C : ℝ) : ∫ s in a..b, (f x - θ*(s-x) + C) =
        (b-a)*(f x + C - θ*((a+b)/2-x)) := by
      have : (fun s => f x - θ*(s-x) + C) = fun s => (f x + θ*x + C) - θ*s := by ext s; ring
      rw [this, intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun s => θ*s).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
        smul_eq_mul]
      ring
    have hlin (a b C : ℝ) : IntervalIntegrable (fun s => f x - θ*(s-x) + C) volume a b :=
      (by fun_prop : Continuous fun s => f x - θ*(s-x) + C).intervalIntegrable _ _
    have hnear {s : ℝ} (h6 : y ≤ s) (h7 : s ≤ z) : |f s - f x + θ*(s-x)| ≤ θ/100*(2*μ) := by
      refine (hd s ⟨by linarith, by linarith⟩).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have a1 : (c-y)*(f x + -(θ/100*(2*μ)) - θ*((y+c)/2-x)) ≤ F c - F y := by
      rw [hF y c h1 h2.le (by linarith), ← line]
      exact intervalIntegral.integral_mono_on h2.le (hlin _ _ _) (hint h1 h2.le (by linarith))
        fun s hs => by linarith [(abs_le.1 (hnear hs.1 (by linarith [hs.2]))).1]
    have a2 : F z - F c ≤ (z-c)*(f x + θ/100*(2*μ) - θ*((c+z)/2-x)) := by
      rw [hF c z (by linarith) h3.le h4, ← line]
      exact intervalIntegral.integral_mono_on h3.le (hint (by linarith) h3.le h4) (hlin _ _ _)
        fun s hs => by linarith [(abs_le.1 (hnear (by linarith [hs.1]) hs.2)).2]
    have b1 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 h3.le)
    have b2 := mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 h2.le)
    have hab : 0 ≤ θ*((c-y)*(z-c)) :=
      mul_nonneg hθ.le (mul_nonneg (by linarith) (by linarith))
    have b3 := mul_le_mul_of_nonneg_left m3 hab
    have b4 := mul_nonneg hab (by linarith : 0 ≤ z - y)
    unfold curv
    linarith

/-- The density is positive at every interior point where its derivative is not zero. -/
theorem pos_of_deriv (hf : H1Density f) (hx : x ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt f d x)
    (hd0 : d ≠ 0) : 0 < f x := by
  by_contra! h0
  refine hd0 (IsLocalMin.hasDerivAt_eq_zero ?_ hd)
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
  exact h0.trans (hf.nonneg s (Ioo_subset_Icc_self hs))

/-- A window around x where f is monotone and close to its tangent. -/
theorem exists_window_near (hp : 0 ≤ p) (hq : q ≤ 1) (hx : x ∈ Ioo p q) (hθ : 0 < θ)
    (hd : HasDerivAt f (-θ) x) : ∃ δ > 0, 0 < x - 3*δ ∧ x + 3*δ < 1 ∧
      Icc (x-3*δ) (x+3*δ) ⊆ Icc p q ∧
      ∀ s ∈ Icc (x-3*δ) (x+3*δ), |f s - f x + θ*(s-x)| ≤ θ/100*|s-x| := by
  have h1 := (hasDerivAt_iff_isLittleO.1 hd).bound (show 0 < θ/100 by positivity)
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 (h1.and (Ioo_mem_nhds hx.1 hx.2))
  refine ⟨r/6, by positivity, ?_⟩
  have h3 {s : ℝ} (hs : s ∈ Icc (x-3*(r/6)) (x+3*(r/6))) := h2 (y := s) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have h4 := (h3 (s := x-3*(r/6)) ⟨le_rfl, by linarith⟩).2
  have h5 := (h3 (s := x+3*(r/6)) ⟨by linarith, le_rfl⟩).2
  refine ⟨by linarith [h4.1], by linarith [h5.2], Icc_subset_Icc h4.1.le h5.2.le, fun s hs => ?_⟩
  have h6 := (h3 hs).1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at h6
  convert h6 using 2; ring

/-! ### The string -/

/-- For a sample without an observation at x, the point x is inside a piece of the string. -/
theorem IsString.inside {B : Bins} {v : ℝ × ℝ → ℝ} {r : ℝ} (hs : IsString X r B v)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n) (hr : 0 ≤ r) (hx : x ∈ Ioo (0:ℝ) 1)
    (hne : ∀ i, X i ≠ x) : ∃ m t w i, Taut (upCdf X) (loCdf X) (path B v) r m t w ∧ i < m ∧
      x ∈ Ioo (t i) (t (i+1)) ∧ stepFn B v x = w i := by
  obtain ⟨m, t, T, hB, -⟩ := hs.taut hX hn hr
  obtain ⟨i, hi, h1, h2⟩ := T.exists_bin (Ioo_subset_Icc_self hx)
  have hknot (j : ℕ) (hj : j + 1 < m) : t (j+1) ≠ x := fun h3 => by
    obtain ⟨k, hk⟩ := hs.vertex (hB j (by omega)) (hB (j+1) hj) rfl
    exact hne k (hk.trans h3)
  have h1' : t i < x := lt_of_le_of_ne h1 fun h3 => by
    rcases Nat.eq_zero_or_pos i with rfl | h4
    · rw [T.zero] at h3; exact hx.1.ne h3
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h4.ne'
      exact hknot j hi h3
  have h2' : x < t (i+1) := lt_of_le_of_ne h2 fun h3 => by
    rcases (show i + 1 ≤ m from hi).eq_or_lt with h4 | h4
    · rw [h4, T.one] at h3; exact hx.2.ne h3
    · exact hknot i h4 h3.symm
  exact ⟨m, t, _, i, T, hi, ⟨h1', h2'⟩, stepFn_eq hs.part v (hB i hi) ⟨h1, h2'⟩⟩

theorem below_of_neg {L S : ℝ → ℝ} {r v : ℝ}
    (H : Above (fun z => -L z) r x h (-v) fun z => -S z) : Below L r x h v S := by
  obtain ⟨hS, hU, a, ha, b, hb, hl, ea, eb⟩ := H
  refine ⟨neg_concaveOn_iff.1 hS, fun z hz => ?_, a, ha, b, hb, fun z hz => ?_, ?_, ?_⟩
  · linarith [hU z hz]
  · linarith [hl z hz]
  · linarith [ea]
  · linarith [eb]

/-- The increments of `prim f` are integrals of f. -/
theorem prim_diff (hf : H1Density f) {y z : ℝ} (h1 : 0 ≤ y) (h2 : y ≤ z) (h3 : z ≤ 1) :
    prim f z - prim f y = ∫ s in y..z, f s := by
  have hint : IntervalIntegrable f volume 0 1 :=
    (hf.ac.continuousOn.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  refine intervalIntegral.integral_interval_sub_left (hint.mono_set ?_) (hint.mono_set ?_) <;>
    rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one] <;>
    exact Icc_subset_Icc le_rfl (by linarith)

theorem h1_contOn (hf : H1Density f) : ContinuousOn f (Icc 0 1) :=
  hf.ac.continuousOn.mono (by rw [uIcc_of_le zero_le_one])

/-- Radii of the order n^{-1/2} tend to zero. -/
theorem Radius.eventually_le (hε : Radius ε) {c : ℝ} (hc : 0 < c) : ∀ᶠ n in atTop, ε n ≤ c := by
  obtain ⟨a, ha⟩ := hε.small
  have h : Tendsto (fun n : ℕ => a*(n:ℝ)^(-(1/2):ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul a
  filter_upwards [ha, h.eventually_le_const hc] with n h1 h2 using h1.trans h2

/-- A sample that is quiet for a radius is quiet for every larger one. -/
theorem Quiet.mono {E : ℝ → ℝ → ℝ} {r r' : ℝ} (Q : Quiet E r x h δ κ) (hr : r ≤ r') :
    Quiet E r' x h δ κ :=
  ⟨fun y z β a1 a2 a3 a4 a5 a6 => (Q.scale y z β a1 a2 a3 a4 a5 a6).trans_le (by linarith), Q.far,
    fun y hy z hz => (Q.mid y hy z hz).trans_le hr⟩

/-- **Steps 1 to 4, f nonincreasing near x.** Outside a measurable event of probability at most η,
near x every string of the sample with a radius between lo and hi is concave and above the lower wall, and it touches this wall at
both ends of its piece around x. -/
theorem string_above (hf : H1Density f) (hl : Radius lo) (hr : Radius hi) (hp : 0 ≤ p) (hq : q ≤ 1)
    (hx : x ∈ Ioo p q) (hJ : AntitoneOn f (Icc p q)) (hθ : 0 < θ) (hd : HasDerivAt f (-θ) x)
    (hη : 0 < η) : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ᶠ n : ℕ in atTop, ∃ A : Set (Fin n → ℝ),
      MeasurableSet A ∧ (sampleLaw f n).real A ≤ η ∧ ∀ X ∉ A,
        ∀ r ∈ Icc (lo n) (hi n), ∀ B v, IsString X r B v → Above (upCdf X) r x (K*(n:ℝ)^(-(1/3):ℝ)) (stepFn B v x) (path B v) := by
  obtain ⟨δ, hδ, h0, h1, hsub, hlin⟩ := exists_window_near hp hq hx hθ hd
  have hB : Bend (prim f) x δ (θ/4) := bend_of hθ
    ((h1_contOn hf).mono (Icc_subset_Icc h0.le h1.le))
    (fun y z a1 a2 a3 => prim_diff hf (by linarith) a2 (by linarith)) (hJ.mono hsub) hlin
  obtain ⟨K₀, hK₀, h⟩ := quiet_event hf hl hδ h0 h1 (show 0 < θ/4 by positivity) hη
  refine ⟨K₀, hK₀, fun K hK => ((h K hK).and (hr.eventually_le
    (show 0 < θ/4*δ^2/20 by positivity))).mono fun n ⟨⟨hn, hε0, hh, hhδ, _, A, hA, hAη, hq⟩, hsm⟩ =>
    ⟨A, hA, hAη, fun X hX r hr' B v hs => ?_⟩⟩
  have hr0 : 0 < r := hε0.trans_le hr'.1
  have hεδ : 20*r ≤ θ/4*δ^2 := by linarith [hr'.2]
  obtain ⟨Q, hX1, hne⟩ := hq X hX
  obtain ⟨m, t, w, i, T, hi, hxi, hw⟩ := hs.inside hX1 (by omega) hr0.le
    ⟨by linarith, by linarith⟩ hne
  rw [hw]
  exact above_of_quiet T (errors_sample f X) hB (Q.mono hr'.1) hr0 (by positivity) hh hhδ hεδ h0 h1 hi hxi

/-- **Steps 1 to 4, f nondecreasing near x.** The same with convex strings and the upper wall. -/
theorem string_below (hf : H1Density f) (hl : Radius lo) (hr : Radius hi) (hp : 0 ≤ p) (hq : q ≤ 1)
    (hx : x ∈ Ioo p q) (hJ : MonotoneOn f (Icc p q)) (hθ : 0 < θ) (hd : HasDerivAt f θ x)
    (hη : 0 < η) : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ᶠ n : ℕ in atTop, ∃ A : Set (Fin n → ℝ),
      MeasurableSet A ∧ (sampleLaw f n).real A ≤ η ∧ ∀ X ∉ A,
        ∀ r ∈ Icc (lo n) (hi n), ∀ B v, IsString X r B v → Below (loCdf X) r x (K*(n:ℝ)^(-(1/3):ℝ)) (stepFn B v x) (path B v) := by
  obtain ⟨δ, hδ, h0, h1, hsub, hlin⟩ := exists_window_near (f := fun s => -f s) hp hq hx hθ hd.neg
  have hB : Bend (fun z => -prim f z) x δ (θ/4) := bend_of (f := fun s => -f s) hθ
    ((h1_contOn hf).mono (Icc_subset_Icc h0.le h1.le)).neg
    (fun y z a1 a2 a3 => by
      rw [intervalIntegral.integral_neg, ← prim_diff hf (by linarith) a2 (by linarith)]; ring)
    (hJ.mono hsub).neg hlin
  obtain ⟨K₀, hK₀, h⟩ := quiet_event hf hl hδ h0 h1 (show 0 < θ/4 by positivity) hη
  refine ⟨K₀, hK₀, fun K hK => ((h K hK).and (hr.eventually_le
    (show 0 < θ/4*δ^2/20 by positivity))).mono fun n ⟨⟨hn, hε0, hh, hhδ, _, A, hA, hAη, hq⟩, hsm⟩ =>
    ⟨A, hA, hAη, fun X hX r hr' B v hs => ?_⟩⟩
  have hr0 : 0 < r := hε0.trans_le hr'.1
  have hεδ : 20*r ≤ θ/4*δ^2 := by linarith [hr'.2]
  obtain ⟨Q, hX1, hne⟩ := hq X hX
  obtain ⟨m, t, w, i, T, hi, hxi, hw⟩ := hs.inside hX1 (by omega) hr0.le
    ⟨by linarith, by linarith⟩ hne
  rw [hw]
  exact below_of_neg (above_of_quiet T.neg (errors_sample f X).neg hB (Q.mono hr'.1) hr0 (by positivity) hh hhδ
    hεδ h0 h1 hi hxi)

/-- **The hypothesis of `slope_tendsto`**, for all strings of the sample at once. -/
theorem string_fits (hf : H1Density f) (hl : Radius lo) (hr : Radius hi) (hp : 0 ≤ p) (hq : q ≤ 1)
    (hx : x ∈ Ioo p q) (hJ : MonotoneOn f (Icc p q) ∨ AntitoneOn f (Icc p q))
    (hd : HasDerivAt f d x) (hd0 : d ≠ 0) (hη : 0 < η) : ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ᶠ n : ℕ in atTop,
      (sampleLaw f n).real {X | ¬ ∀ r ∈ Icc (lo n) (hi n), ∀ B v, IsString X r B v →
        Fits X r x (K/cube n) d (stepFn B v x)} ≤ η := by
  have := hf.prob
  have hc (K : ℝ) (n : ℕ) : K/cube n = K*(n:ℝ)^(-(1/3):ℝ) := by
    rw [cube, Real.rpow_neg n.cast_nonneg, div_eq_mul_inv]
  have hxq : x ∈ Icc p q := Ioo_subset_Icc_self hx
  have hN : Icc p q ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hac : AccPt x (𝓟 (Icc p q)) := (uniqueDiffOn_Icc (hx.1.trans hx.2) x hxq).accPt
  simp only [hc]
  rcases hd0.lt_or_gt with h1 | h1
  · have hJ' : AntitoneOn f (Icc p q) := hJ.resolve_left fun h2 => by
      have := hd.hasDerivWithinAt.nonneg_of_monotoneOn hac h2
      linarith
    obtain ⟨K₀, -, h⟩ := string_above hf hl hr hp hq hx hJ' (neg_pos.2 h1) (by rwa [neg_neg]) hη
    refine ⟨K₀, fun K hK => (h K hK).mono fun n ⟨A, hA, hAη, h2⟩ =>
      (measureReal_mono fun X hX => ?_).trans hAη⟩
    by_contra h3
    exact hX fun r hr' B v hs => ⟨_, .inl ⟨h1, h2 X h3 r hr' B v hs⟩⟩
  · have hJ' : MonotoneOn f (Icc p q) := hJ.resolve_right fun h2 => by
      have := hd.hasDerivWithinAt.nonpos_of_antitoneOn hac h2
      linarith
    obtain ⟨K₀, -, h⟩ := string_below hf hl hr hp hq hx hJ' h1 hd hη
    refine ⟨K₀, fun K hK => (h K hK).mono fun n ⟨A, hA, hAη, h2⟩ =>
      (measureReal_mono fun X hX => ?_).trans hAη⟩
    by_contra h3
    exact hX fun r hr' B v hs => ⟨_, .inr ⟨h1, h2 X h3 r hr' B v hs⟩⟩

end OracleCount.TautString
