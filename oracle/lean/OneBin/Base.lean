import OneBin.Descent
import RandomCuts.Starting

/-! # Windows whose length is of order n^(-1/3)

For such windows the mean loss is close to the local model at almost every point (`point_limit`). Here
this is made uniform: outside an open set Z of small measure, all windows of length between A₀ and A₁
in units of n^(-1/3) have the right mean loss, once n is large. A window that fails lies in Z. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts.OneBin
open SharpRisk GeneralPilot

variable {f g : ℝ → ℝ} {n M : ℕ} {x L : ℝ}

/-- The limit of the mean loss per length. -/
def rate (f g : ℝ → ℝ) (x : ℝ) : ℝ := (f x*|g x|)^(2/3:ℝ)

/-- The scale n^(1/3). -/
def scale (n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)

theorem scale_pos (hn : 0 < n) : 0 < scale n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
theorem scale_cube (n : ℕ) : scale n^3 = n := by
  rw [scale, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
theorem scale_atTop : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- The predicted loss of a window, times n. -/
def target (f g : ℝ → ℝ) (C : ℝ) (n : ℕ) (a w : ℝ) : ℝ := scale n * (C * ∫ x in a..(a+w), rate f g x)

/-- The local model on long intervals, uniformly over the slopes and heights. -/
theorem model_far (hM : 1 ≤ M) {b₀ G H ε : ℝ} (hb : 0 < b₀) (hG : 0 < G) (hH : 0 < H) (hε : 0 < ε) :
    ∃ A₀, 1 ≤ A₀ ∧ ∀ A b v, A₀ ≤ A → 0 < v → v ≤ H → b₀ ≤ |b| → |b| ≤ G →
      |modelCost M (A^3*b^2) v - A*(greedyConst M hM * (v*|b|)^(2/3:ℝ))| ≤ ε*A := by
  set Q := (H*G)^(2/3:ℝ) with hQ
  have Q0 : 0 < Q := by positivity
  obtain ⟨X, hX⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (greedyConst_spec hM).2 (ε/Q) (by positivity))
  set ρ := (b₀^2/H)^(1/3:ℝ) with hρ
  have ρ0 : 0 < ρ := by positivity
  refine ⟨max 1 (X/ρ), le_max_left _ _, fun A b v hA hv hvH h1 h2 => ?_⟩
  have A0 : 0 < A := by linarith [(le_max_left 1 (X/ρ)).trans hA]
  have hb0 : b ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith
  have hr : ρ ≤ rho b v := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    have : b₀^2 ≤ b^2 := by rw [← sq_abs b]; gcongr
    gcongr
  have h3 : X ≤ A*rho b v := by
    have := (div_le_iff₀ ρ0).mp ((le_max_right 1 (X/ρ)).trans hA)
    exact this.trans (mul_le_mul_of_nonneg_left hr A0.le)
  have h4 := hX _ h3
  rw [Real.dist_eq] at h4
  have e := model_eq (M := M) A0 hv hb0
  have e1 : modelCost M (A^3*b^2) v = A*((v*|b|)^(2/3:ℝ) * (meanCost M (A*rho b v)/(A*rho b v))) := by
    rw [← e]; field_simp
  have hq : 0 ≤ (v*|b|)^(2/3:ℝ) := by positivity
  have hq1 : (v*|b|)^(2/3:ℝ) ≤ Q := Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
  rw [e1, show A*((v*|b|)^(2/3:ℝ) * (meanCost M (A*rho b v)/(A*rho b v))) - A*(greedyConst M hM * (v*|b|)^(2/3:ℝ)) =
    A*((v*|b|)^(2/3:ℝ)*(meanCost M (A*rho b v)/(A*rho b v) - greedyConst M hM)) by ring, abs_mul, abs_mul,
    abs_of_pos A0, abs_of_nonneg hq, mul_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ A0.le
  calc _ ≤ Q*(ε/Q) := mul_le_mul hq1 h4.le (abs_nonneg _) Q0.le
    _ = ε := by field_simp

/-- The slope of a primitive over windows that shrink to x. -/
theorem straddle {F : ℝ → ℝ} {c : ℝ} (hF : HasDerivAt F c x) {l w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (hmem : ∀ n, l n ≤ x ∧ x < l n + w n) (hlim : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => (F (l n + w n) - F (l n))/w n) atTop (𝓝 c) := by
  have h := hasDerivAt_iff_isLittleO.mp hF
  have hl : Tendsto l atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => x - w n) (h := fun _ => x) ?_ tendsto_const_nhds
      (fun n => by linarith [(hmem n).2]) fun n => (hmem n).1
    simpa using hlim.const_sub x
  have hr : Tendsto (fun n => l n + w n) atTop (𝓝 x) := by simpa using hl.add hlim
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := hl.eventually (h.def (c := ε/2) (by positivity))
  have h2 := hr.eventually (h.def (c := ε/2) (by positivity))
  filter_upwards [h1, h2] with n h1 h2
  have w0 := hw n
  obtain ⟨m1, m2⟩ := hmem n
  simp only [Real.norm_eq_abs, smul_eq_mul] at h1 h2
  rw [abs_of_nonpos (by linarith : l n - x ≤ 0)] at h1
  rw [abs_of_pos (by linarith : 0 < l n + w n - x)] at h2
  rw [Real.dist_eq, show (F (l n + w n) - F (l n))/w n - c = ((F (l n + w n) - F x - (l n + w n - x)*c) -
    (F (l n) - F x - (l n - x)*c))/w n by field_simp; ring, abs_div, abs_of_pos w0, div_lt_iff₀ w0]
  have := abs_sub (F (l n + w n) - F x - (l n + w n - x)*c) (F (l n) - F x - (l n - x)*c)
  nlinarith

/-- The mean loss of the window is not near the target. -/
def Bad (M : ℕ) (f g : ℝ → ℝ) (C ε A₀ A₁ : ℝ) (n : ℕ) (a w : ℝ) : Prop :=
  Bin a w ∧ A₀ ≤ scale n*w ∧ scale n*w ≤ A₁ ∧ ε*(scale n*w) < |windowRisk M f n a w - target f g C n a w|

/-- At a point where everything is differentiable, no window around the point fails for large n. -/
theorem point_good (hD : Dens f g) {C ε δ A₀ A₁ : ℝ} (hA : 1 ≤ A₀) (hδ : δ < ε) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hd : HasDerivAt f (g x) x) (hq : HasDerivAt (fun y => ∫ u in (0:ℝ)..y, g u^2) (g x^2) x)
    (hj : HasDerivAt (fun y => ∫ u in (0:ℝ)..y, rate f g u) (rate f g x) x)
    (hi : ∀ a b, IntervalIntegrable (rate f g) volume a b)
    (hm : ∀ A, A₀ ≤ A → |modelCost M (A^3*g x^2) (f x) - A*(C*rate f g x)| ≤ δ*A) :
    ∀ᶠ n : ℕ in atTop, ∀ a w, a < x → x < a+w → ¬Bad M f g C ε A₀ A₁ n a w := by
  by_contra hbad
  simp only [not_eventually, not_forall, not_not] at hbad
  obtain ⟨φ, hφ, hb⟩ := extraction_of_frequently_atTop (hbad.and_eventually (eventually_gt_atTop 0))
  have hφ0 (i) := (hb i).2
  choose a w h1 h2 h3 using fun i => (hb i).1
  obtain ⟨A, hAm, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun i => scale (φ i)*w i) (s := Icc A₀ A₁)
    fun i => ⟨(h3 i).2.1, (h3 i).2.2.1⟩
  have hA0 : 0 < A := by linarith [hAm.1]
  have hθ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  classical
  -- extend the bad windows to all n
  let pick (n : ℕ) (h : ∃ i, φ (ψ i) = n) : ℕ := ψ h.choose
  let w' (n : ℕ) : ℝ := if h : ∃ i, φ (ψ i) = n then w (pick n h) else min (A/scale n) 1
  let a' (n : ℕ) : ℝ := if h : ∃ i, φ (ψ i) = n then a (pick n h) else x*(1-min (A/scale n) 1)
  have ex (i : ℕ) : ∃ j, φ (ψ j) = φ (ψ i) := ⟨i, rfl⟩
  have pe (i : ℕ) : pick _ (ex i) = ψ i := congrArg ψ (hθ.injective (ex i).choose_spec)
  have wθ (i) : w' (φ (ψ i)) = w (ψ i) := by simp only [w', dite_eq_left (ex i), pe]
  have aθ (i) : a' (φ (ψ i)) = a (ψ i) := by simp only [a', dite_eq_left (ex i), pe]
  have big : ∀ᶠ n : ℕ in atTop, 0 < n ∧ A ≤ scale n :=
    (eventually_gt_atTop 0).and (scale_atTop.eventually_ge_atTop A)
  have hsc : Tendsto (fun n => scale n * w' n) atTop (𝓝 A) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim η hη
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp big
    refine ⟨max (φ (ψ N₁)) N₂, fun n hn => ?_⟩
    by_cases h : ∃ i, φ (ψ i) = n
    · obtain ⟨i, rfl⟩ := h
      rw [wθ]; exact hN₁ i (hθ.le_iff_le.mp ((le_max_left _ _).trans hn))
    · obtain ⟨h0, h4⟩ := hN₂ n ((le_max_right _ _).trans hn)
      have := scale_pos h0
      simp only [w', dite_eq_right h]
      rw [min_eq_left ((div_le_one this).mpr h4), mul_div_cancel₀ _ this.ne', dist_self]
      exact hη
  have cases (n : ℕ) (hn : 0 < n) : 0 < w' n ∧ 0 ≤ a' n ∧ a' n + w' n ≤ 1 ∧ a' n ≤ x ∧ x < a' n + w' n := by
    by_cases h : ∃ i, φ (ψ i) = n
    · obtain ⟨i, rfl⟩ := h
      rw [wθ, aθ]
      exact ⟨(h3 _).1.2.1, (h3 _).1.1, (h3 _).1.2.2, (h1 _).le, h2 _⟩
    · have := scale_pos hn
      simp only [w', a', dite_eq_right h]
      set y := min (A/scale n) 1
      have y0 : 0 < y := lt_min (by positivity) one_pos
      have y1 : y ≤ 1 := min_le_right _ _
      refine ⟨y0, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  -- the case n = 0 is harmless
  let w'' (n : ℕ) : ℝ := if n = 0 then 1 else w' n
  let a'' (n : ℕ) : ℝ := if n = 0 then 0 else a' n
  have w2 {n : ℕ} (hn : 0 < n) : w'' n = w' n := by simp [w'', hn.ne']
  have a2 {n : ℕ} (hn : 0 < n) : a'' n = a' n := by simp [a'', hn.ne']
  have cases' (n : ℕ) : 0 < w'' n ∧ 0 ≤ a'' n ∧ a'' n + w'' n ≤ 1 ∧ a'' n ≤ x ∧ x < a'' n + w'' n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [w'', a'', hx0, hx1]
    · rw [w2 hn, a2 hn]; exact cases n hn
  have hsc' : Tendsto (fun n => scale n * w'' n) atTop (𝓝 A) :=
    hsc.congr' ((eventually_gt_atTop 0).mono fun n hn => by simp only [w2 hn])
  have hinv : Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp scale_atTop
  have hw0 : Tendsto w'' atTop (𝓝 0) := by
    have := hsc'.mul hinv
    rw [mul_zero] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have := scale_pos hn
    field_simp
  have Z : Zoom a'' w'' x (A^3) := {
    pos := fun n => (cases' n).1
    left := fun n => (cases' n).2.1
    right := fun n => (cases' n).2.2.1
    mem := fun n => (cases' n).2.2.2
    lim := hw0
    cube := (hsc'.pow 3).congr fun n => by rw [mul_pow, scale_cube]
    many := by
      refine (hsc'.pos_mul_atTop hA0 (scale_atTop.atTop_mul_atTop₀ scale_atTop)).congr fun n => ?_
      calc scale n * w'' n * (scale n * scale n) = scale n^3 * w'' n := by ring
        _ = _ := by rw [scale_cube] }
  have l1 := point_limit (M := M) hD Z hd hq
  have l2 : Tendsto (fun n => target f g C n (a'' n) (w'' n)) atTop (𝓝 (A*(C*rate f g x))) := by
    have h := hsc'.mul ((straddle hj Z.pos Z.mem hw0).const_mul C)
    refine h.congr fun n => ?_
    have := (Z.pos n).ne'
    rw [target, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
    field_simp
  have l3 := ((l1.sub l2).abs).comp hθ.tendsto_atTop
  have l4 := (hsc'.const_mul ε).comp hθ.tendsto_atTop
  have h4 := le_of_tendsto_of_tendsto' l4 l3 fun i => by
    have := (h3 (ψ i)).2.2.2.le
    simp only [Function.comp, w2 (hφ0 (ψ i)), a2 (hφ0 (ψ i)), wθ, aθ]
    exact this
  have h5 := hm A hAm.1
  nlinarith

/-- The failing windows lie in an open set of small measure. -/
theorem bad_small {C ε A₀ A₁ δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᵐ x ∂unitVol, ∀ᶠ n : ℕ in atTop, ∀ a w, a < x → x < a+w → ¬Bad M f g C ε A₀ A₁ n a w) :
    ∃ Z, IsOpen Z ∧ volume.real Z ≤ δ ∧ volume Z < ∞ ∧
      ∀ᶠ n : ℕ in atTop, ∀ a w, Bad M f g C ε A₀ A₁ n a w → Ioo a (a+w) ⊆ Z := by
  let Z (N : ℕ) : Set ℝ := ⋃ n, ⋃ (_ : N ≤ n), ⋃ q : ℝ × ℝ, ⋃ (_ : Bad M f g C ε A₀ A₁ n q.1 q.2), Ioo q.1 (q.1+q.2)
  have hop (N) : IsOpen (Z N) := isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_iUnion fun q => isOpen_iUnion fun _ => isOpen_Ioo
  have mem {N : ℕ} {x : ℝ} : x ∈ Z N ↔ ∃ n, N ≤ n ∧ ∃ a w, Bad M f g C ε A₀ A₁ n a w ∧ a < x ∧ x < a+w := by
    simp only [Z, mem_iUnion, mem_Ioo, exists_prop, Prod.exists]
  have sub (N) : Z N ⊆ Ioc 0 1 := fun x hx => by
    obtain ⟨n, -, a, w, hb, h1, h2⟩ := mem.mp hx
    exact ⟨hb.1.1.trans_lt h1, h2.le.trans hb.1.2.2⟩
  have fin (N) : volume (Z N) < ∞ := (measure_mono (sub N)).trans_lt (by simp)
  have anti : Antitone Z := fun N N' hN x hx => by
    obtain ⟨n, h1, h2⟩ := mem.mp hx
    exact mem.mpr ⟨n, hN.trans h1, h2⟩
  have null : volume (⋂ N, Z N) = 0 := by
    have h1 : unitVol (⋂ N, Z N) = 0 := by
      refine measure_mono_null (t := {x | ¬∀ᶠ n : ℕ in atTop, ∀ a w, a < x → x < a+w → ¬Bad M f g C ε A₀ A₁ n a w})
        (fun x hx hgood => ?_) h
      obtain ⟨N, hN⟩ := eventually_atTop.mp hgood
      obtain ⟨n, h1, a, w, hb, h2, h3⟩ := mem.mp (mem_iInter.mp hx N)
      exact hN n h1 a w h2 h3 hb
    rwa [unitVol, Measure.restrict_eq_self _ ((iInter_subset _ 0).trans (sub 0))] at h1
  have lim := tendsto_measure_iInter_atTop (μ := volume) (fun N => (hop N).measurableSet.nullMeasurableSet) anti ⟨0, (fin 0).ne⟩
  rw [null] at lim
  obtain ⟨N, hN⟩ := (lim.eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)).exists
  refine ⟨Z N, hop N, ENNReal.toReal_le_of_le_ofReal hδ.le hN.le, fin N, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn a w hb x hx
  exact mem.mpr ⟨n, hn, a, w, hb, hx.1, hx.2⟩

end OracleCount.RandomCuts.OneBin
