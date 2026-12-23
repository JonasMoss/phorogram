module

public import CountClt.OuterCuts
public import CountClt.Stops
public import CountClt.Transfer
import CountClt.WaveOuter
import H1Counts.Final
import Count.Condition
import Mathlib.Tactic

/-! # The mean count of the Poisson model

Step 3 of the lower bound for the variance, section 7 of `oracle/notes/clt-lean.md`. The input is
the defect at one point: its fourth moment is of order n^{4/3} (`PointDefect`). The mean count of an
interval is the sum of the means of its parts up to C n^{1/3} for each inner point (`mean_split`,
`mean_windows`). And the mean count on [0,1) has the order n^{2/3} in the Poisson model
(`poisson_mean_lower`). This follows from `h1_count_order` for the sample size n: cut at two points,
then each of the three parts is a statistic of the data in a set of probability at most 1/2. The two
points can avoid a given finite set (`exists_quarters`), and only the defects at these two points
have to be small (`mean_lower_cuts`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n : ℕ} {b C q₁ q₂ x y z : ℝ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- The defect at one point y has a fourth moment of order n^{4/3}, if y is not close to x or z. -/
def PointDefect (f : ℝ → ℝ) (b C : ℝ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ x y z, 0 ≤ x → z ≤ 1 →
  b ≤ (n:ℝ)^(1/3:ℝ)*(y-x) → b ≤ (n:ℝ)^(1/3:ℝ)*(z-y) → ∀ win, IsWin win →
    Integrable (fun w => |win f n x z w - win f n x y w - win f n y z w|^4)
      (poissonSample (densLaw f) n) ∧
    ∫ w, |win f n x z w - win f n x y w - win f n y z w|^4 ∂poissonSample (densLaw f) n ≤
      C*((n:ℝ)^(1/3:ℝ))^4

/-- The mean count of [u,v). -/
def segMean (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (n : ℕ) (u v : ℝ) : ℝ :=
  ∫ w, seg win f n u v w ∂poissonSample (densLaw f) n

/-- **The mean splits at a point.** -/
theorem mean_split (h : H1Density f) (hf : Continuous f) (hb : 0 < b) (hD : PointDefect f b C) :
    ∀ᶠ n : ℕ in atTop, ∀ x y z, 0 ≤ x → z ≤ 1 → (x = y ∨ b ≤ (n:ℝ)^(1/3:ℝ)*(y-x)) →
      (y = z ∨ b ≤ (n:ℝ)^(1/3:ℝ)*(z-y)) → ∀ win, IsWin win →
      |segMean win f n x z - segMean win f n x y - segMean win f n y z| ≤
        (1+|C|)*(n:ℝ)^(1/3:ℝ) := by
  have := h.prob
  filter_upwards [hD, eventually_gt_atTop 0] with n hD hn x y z hx hz hxy hyz win hw
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hr : 0 ≤ (1+|C|)*(n:ℝ)^(1/3:ℝ) := by positivity
  have e0 (u : ℝ) : segMean win f n u u = 0 := by
    unfold segMean; simp only [seg_self le_rfl, integral_zero]
  rcases hxy with rfl | hxy
  · rw [e0]; simpa using hr
  rcases hyz with rfl | hyz
  · rw [e0]; simpa using hr
  obtain ⟨h1, h2⟩ := hD x y z hx hz hxy hyz win hw
  set T := (n:ℝ)^(1/3:ℝ)
  have pos {u v : ℝ} (h : b ≤ T*(v-u)) : u < v := by
    by_contra h5
    have := mul_nonpos_of_nonneg_of_nonpos hT.le (by linarith : v - u ≤ 0)
    linarith
  have h3 := pos hxy
  have h4 := pos hyz
  let D (w : Batch) : ℝ := seg win f n x z w - seg win f n x y w - seg win f n y z w
  have i1 := seg_int hw hf hn x z (densLaw f) n
  have i2 := seg_int hw hf hn x y (densLaw f) n
  have i3 := seg_int hw hf hn y z (densLaw f) n
  have iD : Integrable D (poissonSample (densLaw f) n) := (i1.sub i2).sub i3
  have eD : segMean win f n x z - segMean win f n x y - segMean win f n y z =
      ∫ w, D w ∂poissonSample (densLaw f) n := by
    have e1 : ∫ w, D w ∂poissonSample (densLaw f) n =
        (∫ w, (seg win f n x z w - seg win f n x y w) ∂poissonSample (densLaw f) n) -
          ∫ w, seg win f n y z w ∂poissonSample (densLaw f) n := integral_sub (i1.sub i2) i3
    rw [e1, integral_sub i1 i2]; rfl
  have eD' (w : Batch) : D w = win f n x z w - win f n x y w - win f n y z w := by
    simp only [D, seg_pos (h3.trans h4), seg_pos h3, seg_pos h4]
  simp only [← eD'] at h1 h2
  rw [eD]
  refine abs_integral_le_integral_abs.trans ?_
  have key (w : Batch) : |D w| ≤ T + |D w|^4/T^3 := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    rcases le_total |D w| T with h5 | h5
    · have : (|D w| - T)*T^3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      exact this.trans (by positivity)
    · calc (|D w| - T)*T^3 ≤ |D w| * |D w|^3 := by
            gcongr
            linarith
        _ = _ := by ring
  have i4 : Integrable (fun w => |D w|^4/T^3) (poissonSample (densLaw f) n) := h1.div_const _
  calc _ ≤ ∫ w, (T + |D w|^4/T^3) ∂poissonSample (densLaw f) n :=
        integral_mono iD.abs ((integrable_const _).add i4) key
    _ = T + (∫ w, |D w|^4 ∂poissonSample (densLaw f) n)/T^3 := by
        rw [integral_add (integrable_const _) i4, integral_div]; simp
    _ ≤ T + (|C| * T^4)/T^3 := by
        gcongr
        exact h2.trans (by gcongr; exact le_abs_self C)
    _ = _ := by field_simp

/-- **The mean of K windows.** -/
theorem mean_windows (h : H1Density f) (hf : Continuous f) (hb : 0 < b) (hD : PointDefect f b C) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : ℕ) (z : ℕ → ℝ), 0 ≤ z 0 → z K ≤ 1 →
      (∀ a < K, b ≤ (n:ℝ)^(1/3:ℝ)*(z (a+1) - z a)) → ∀ win, IsWin win →
      segMean win f n (z 0) (z K) ≤
        (∑ a ∈ Finset.range K, segMean win f n (z a) (z (a+1))) +
          K*((1+|C|)*(n:ℝ)^(1/3:ℝ)) := by
  filter_upwards [mean_split h hf hb hD, eventually_gt_atTop 0] with n hM hn K z h0 h1 hz win hw
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  induction K with
  | zero => simp [segMean, seg_self le_rfl]
  | succ K ih =>
    have pos (a : ℕ) (ha : a < K+1) : z a ≤ z (a+1) := by
      by_contra h5
      have := mul_nonpos_of_nonneg_of_nonpos hT.le (by linarith : z (a+1) - z a ≤ 0)
      linarith [hz a ha]
    have h2 := ih ((pos K (Nat.lt_succ_self K)).trans h1) fun a ha => hz a (by omega)
    have h3 : z 0 = z K ∨ b ≤ (n:ℝ)^(1/3:ℝ)*(z K - z 0) := by
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · exact .inl rfl
      · right
        have h4 : ∀ j, j < K → z 0 ≤ z j := by
          intro j
          induction j with
          | zero => intro _; exact le_rfl
          | succ j ihj => intro hj; exact (ihj (by omega)).trans (pos j (by omega))
        obtain ⟨j, rfl⟩ : ∃ j, K = j+1 := ⟨K-1, by omega⟩
        refine (hz j (by omega)).trans ?_
        gcongr
        exact h4 j (by omega)
    have h4 := (abs_le.mp (hM (z 0) (z K) (z (K+1)) h0 h1 h3 (.inr (hz K (by omega))) win hw)).2
    rw [Finset.sum_range_succ]
    push_cast
    linarith

/-! ### From the sample size n to the Poisson model -/

/-- The mean of a statistic of the data in a set of probability at most 1/2. -/
theorem local_mean (μ : Measure ℝ) [IsProbabilityMeasure μ] : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
    ∀ S, MeasurableSet S → μ.real S ≤ 1/2 → ∀ X : Batch → ℝ, Measurable[countField S] X →
      Integrable X (poissonSample μ n) → (∀ w, 0 ≤ X w) →
      ∫ x, X (draw n x) ∂iidLaw μ n ≤ C * ∫ w, X w ∂poissonSample μ n := by
  obtain ⟨C, hC, h⟩ := iid_transfer μ
  refine ⟨C, hC, fun n hn S hS hp X hX hi h0 => ?_⟩
  have hL := measurable_countIn hS.compl
  have hK := measurable_countIn hS
  refine ((h n hn).2 X (countIn S) (countIn Sᶜ) (n * (μ Sᶜ).toNNReal)
    (hX.mono (countField_le S) le_rfl) hi h0 hK hL (ae_of_all _ fun w => ?_)
    (countIn_law μ n hS.compl) ?_ ?_).2
  · simp only [countIn, ← Finset.sum_add_distrib, mem_compl_iff]
    rw [Finset.sum_congr rfl (g := fun _ => 1) fun i _ => by split_ifs <;> simp_all]
    simp
  · have h1 : (((n:ℝ≥0) * (μ Sᶜ).toNNReal : ℝ≥0) : ℝ) = n * (1 - μ.real S) := by
      push_cast
      rw [← measureReal_def, probReal_compl_eq_one_sub hS]
    rw [h1]
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (field_indep μ n (A := S) (B := Sᶜ) disjoint_compl_right) ?_) ?_
    · exact (countIn_field hS.compl subset_rfl).comap_le
    · exact (hX.prodMk (countIn_field hS subset_rfl)).comap_le

/-! ### Small defects -/

/-- The defect of [x,z) at y. -/
def cutDefect (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (n : ℕ) (x y z : ℝ)
    (w : Batch) : ℝ :=
  seg win f n x z w - seg win f n x y w - seg win f n y z w

/-- The defect of [x,z) at y has a fourth moment of smaller order than n^{3/2}. This is what the
step to the sample size n needs. -/
def SmallDefect (f : ℝ → ℝ) (x y z : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∀ win, IsWin win → Integrable (fun w => cutDefect win f n x y z w ^ 4)
      (poissonSample (densLaw f) n) ∧
    √n * ∫ w, cutDefect win f n x y z w ^ 4 ∂poissonSample (densLaw f) n ≤ ε*(n:ℝ)^2

/-- No defect at the ends. -/
theorem SmallDefect.of_end (h : x = y ∨ y = z) : SmallDefect f x y z := by
  intro ε hε
  refine Eventually.of_forall fun n win hw => ?_
  have e (w : Batch) : cutDefect win f n x y z w = 0 := by
    rcases h with rfl | rfl <;> simp [cutDefect, seg_self le_rfl]
  simp only [e]
  refine ⟨by simp, ?_⟩
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, mul_zero]
  positivity

theorem cutDefect_meas (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) :
    Measurable (cutDefect win f n x y z) :=
  ((seg_meas hw hf hn _ _).sub (seg_meas hw hf hn _ _)).sub (seg_meas hw hf hn _ _)

theorem cutDefect_memLp (hw : IsWin win) (hf : Continuous f) (hn : 0 < n)
    [IsProbabilityMeasure (densLaw f)] :
    MemLp (cutDefect win f n x y z) 2 (poissonSample (densLaw f) n) :=
  ((seg_memLp hw hf hn _ _ _ _).sub (seg_memLp hw hf hn _ _ _ _)).sub (seg_memLp hw hf hn _ _ _ _)

/-- The square of the mean is at most the mean of the square. -/
theorem sq_mean_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) : (∫ ω, X ω ∂P)^2 ≤ ∫ ω, X ω ^ 2 ∂P := by
  have := variance_nonneg X P
  rw [variance_eq_sub hX] at this
  simp only [Pi.pow_apply] at this
  exact sub_nonneg.mp this

/-- A point with `PointDefect` has a small defect. -/
theorem PointDefect.small (hD : PointDefect f b C) (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (hz : z ≤ 1) : SmallDefect f x y z := by
  intro ε hε
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hS : Tendsto (fun n : ℕ => (n:ℝ)^(1/6:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hD, hT.eventually_ge_atTop (b/(y-x)), hT.eventually_ge_atTop (b/(z-y)),
    hS.eventually_ge_atTop (|C|/ε), eventually_gt_atTop 0] with n hD t1 t2 t3 hn win hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e (w : Batch) : |win f n x z w - win f n x y w - win f n y z w|^4 =
      cutDefect win f n x y z w ^ 4 := by
    rw [cutDefect, seg_pos (hxy.trans hyz), seg_pos hxy, seg_pos hyz, show 4 = 2*2 from rfl,
      pow_mul, sq_abs, ← pow_mul]
  obtain ⟨d1, d2⟩ := hD x y z hx hz (by rwa [div_le_iff₀ (sub_pos.mpr hxy)] at t1)
    (by rwa [div_le_iff₀ (sub_pos.mpr hyz)] at t2) win hw
  simp only [e] at d1 d2
  refine ⟨d1, ?_⟩
  have e1 : √(n:ℝ) = ((n:ℝ)^(1/6:ℝ))^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have e2 : (n:ℝ)^(1/3:ℝ) = ((n:ℝ)^(1/6:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have e4 : (n:ℝ)^2 = ((n:ℝ)^(1/6:ℝ))^12 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  rw [div_le_iff₀ hε] at t3
  rw [e2] at d2
  have hs : 0 < (n:ℝ)^(1/6:ℝ) := Real.rpow_pos_of_pos hn' _
  rw [e1, e4]
  set s := (n:ℝ)^(1/6:ℝ)
  calc _ ≤ s^3*(C*(s^2)^4) := by gcongr
    _ ≤ s^3*(|C| * (s^2)^4) := by gcongr; exact le_abs_self C
    _ = |C| * s^11 := by ring
    _ ≤ (s*ε)*s^11 := by gcongr
    _ = _ := by ring

/-- The mean of the square of a small defect is of smaller order than n in the Poisson model. -/
theorem SmallDefect.sq (h : SmallDefect f x y z) (hf : Continuous f)
    [IsProbabilityMeasure (densLaw f)] {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
      ∫ w, cutDefect win f n x y z w ^ 2 ∂poissonSample (densLaw f) n ≤ ε*n := by
  filter_upwards [h (ε^2) (by positivity), eventually_gt_atTop 0] with n h hn win hw
  obtain ⟨h1, h2⟩ := h win hw
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm := cutDefect_meas (x := x) (y := y) (z := z) hw hf hn
  have e5 (w : Batch) : (cutDefect win f n x y z w ^ 2) ^ 2 = cutDefect win f n x y z w ^ 4 := by
    ring
  have m2 : MemLp (fun w => cutDefect win f n x y z w ^ 2) 2 (poissonSample (densLaw f) n) :=
    (memLp_two_iff_integrable_sq (hm.pow_const 2).aestronglyMeasurable).mpr
      (by simpa only [e5] using h1)
  have h4 := sq_mean_le m2
  simp only [e5] at h4
  have h6 : 0 ≤ ∫ w, cutDefect win f n x y z w ^ 4 ∂poissonSample (densLaw f) n :=
    integral_nonneg fun w => by positivity
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  calc _ ≤ _ := h4
    _ ≤ _ := le_mul_of_one_le_left h6 (Real.one_le_sqrt.mpr hn1)
    _ ≤ _ := h2
    _ = _ := by ring

/-- A small defect has a small mean in the Poisson model. -/
theorem SmallDefect.mean (h : SmallDefect f x y z) (hf : Continuous f)
    [IsProbabilityMeasure (densLaw f)] {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
      |segMean win f n x z - segMean win f n x y - segMean win f n y z| ≤ ε*((n:ℝ)^(1/3:ℝ))^2 := by
  filter_upwards [h.sq hf (ε := ε^2) (by positivity), eventually_gt_atTop 0] with n h hn win hw
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have i1 := seg_int hw hf hn x z (densLaw f) n
  have i2 := seg_int hw hf hn x y (densLaw f) n
  have i3 := seg_int hw hf hn y z (densLaw f) n
  have e : segMean win f n x z - segMean win f n x y - segMean win f n y z =
      ∫ w, cutDefect win f n x y z w ∂poissonSample (densLaw f) n := by
    have e1 : ∫ w, cutDefect win f n x y z w ∂poissonSample (densLaw f) n =
        (∫ w, (seg win f n x z w - seg win f n x y w) ∂poissonSample (densLaw f) n) -
          ∫ w, seg win f n y z w ∂poissonSample (densLaw f) n := integral_sub (i1.sub i2) i3
    rw [e1, integral_sub i1 i2]; rfl
  have h7 : (n:ℝ) ≤ (((n:ℝ)^(1/3:ℝ))^2)^2 := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.self_le_rpow_of_one_le hn1 (by norm_num)
  rw [e]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ _ := sq_mean_le (cutDefect_memLp hw hf hn)
    _ ≤ ε^2*n := h win hw
    _ ≤ ε^2*(((n:ℝ)^(1/3:ℝ))^2)^2 := by gcongr
    _ = _ := by ring

/-- **A small defect at the sample size n.** The mean of its square is of smaller order than n. -/
theorem SmallDefect.iid (h : SmallDefect f x y z) (hf : Continuous f)
    [IsProbabilityMeasure (densLaw f)] {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
      ∫ X, cutDefect win f n x y z (draw n X) ^ 2 ∂iidLaw (densLaw f) n ≤ ε*n := by
  obtain ⟨C, hC⟩ := defect_transfer (densLaw f)
  filter_upwards [h (ε^2/(|C|+1)) (by positivity), eventually_gt_atTop 0] with n h hn win hw
  obtain ⟨h1, h2⟩ := h win hw
  have h3 := hC n hn _ (cutDefect_meas (x := x) (y := y) (z := z) hw hf hn) h1
  have h4 : 0 ≤ ∫ w, cutDefect win f n x y z w ^ 4 ∂poissonSample (densLaw f) n :=
    integral_nonneg fun w => by positivity
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h3.trans ?_)
  calc _ = C*(√n * ∫ w, cutDefect win f n x y z w ^ 4 ∂poissonSample (densLaw f) n) := by ring
    _ ≤ (|C|+1)*(ε^2/(|C|+1)*(n:ℝ)^2) := by
      gcongr
      linarith [le_abs_self C]
    _ = _ := by field_simp

/-! ### The mean count on [0,1) -/

/-- **The two cuts.** Two points outside of a finite set that cut [0,1] into three parts of mass at
most 1/2. -/
theorem exists_quarters (hr : Regular f) (Z : Finset ℝ) : ∃ q₁ q₂ : ℝ, 0 < q₁ ∧ q₁ < q₂ ∧ q₂ < 1 ∧
    q₁ ∉ Z ∧ q₂ ∉ Z ∧ (∫ x in (0:ℝ)..q₁, f x) ≤ 1/2 ∧ (∫ x in q₁..q₂, f x) ≤ 1/2 ∧
    (∫ x in q₂..1, f x) ≤ 1/2 := by
  have hf := hr.cont
  have hd := hr.h1
  obtain ⟨lo, hi, Λ, hB⟩ := exists_bounds hf hr.pos hr.lip
  obtain ⟨p, p1, p2, p3, p4, p5⟩ := mass_grid hB hf le_rfl zero_lt_one le_rfl hd.mass
    (J := 4) (by norm_num)
  have hI (a b : ℝ) := hf.intervalIntegrable (μ := volume) a b
  have e1 := p5 1 (by norm_num)
  have e2 := p5 2 (by norm_num)
  have e3 := p5 3 (by norm_num)
  have nn {a b : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ b) (h3 : b ≤ 1) : 0 ≤ ∫ x in a..b, f x :=
    intervalIntegral.integral_nonneg h1 fun t ht => hd.nonneg t ⟨h0.trans ht.1, ht.2.trans h3⟩
  have add (a b c : ℝ) := intervalIntegral.integral_add_adjacent_intervals (hI a b) (hI b c)
  have lt {i j : ℕ} (hij : i ≤ j) (hne : ∫ x in (0:ℝ)..p i, f x ≠ ∫ x in (0:ℝ)..p j, f x) :
      p i < p j := (p1 hij).lt_of_ne fun h => hne (by rw [h])
  have l1 : p 1 < p 2 := lt (by norm_num) (by rw [e1, e2]; norm_num)
  have l2 : p 2 < p 3 := lt (by norm_num) (by rw [e2, e3]; norm_num)
  obtain ⟨a, ha, ha'⟩ := (Ioo_infinite l1).exists_notMem_finset Z
  obtain ⟨c, hc, hc'⟩ := (Ioo_infinite l2).exists_notMem_finset Z
  have hac : a < c := ha.2.trans hc.1
  have a0 := (p4 1).1
  have c1 := (p4 3).2
  have n1 := nn a0 ha.1.le (hac.le.trans (hc.2.le.trans c1))
  have n2 := nn (a0.trans ha.1.le) ha.2.le (p4 2).2
  have n3 := nn (p4 2).1 hc.1.le (hc.2.le.trans c1)
  have n4 := nn ((p4 2).1.trans hc.1.le) hc.2.le c1
  have s1 := add 0 (p 1) a
  have s2 := add 0 a (p 2)
  have s3 := add 0 (p 2) c
  have s4 := add 0 c (p 3)
  have s5 := add 0 a c
  have s6 := add 0 c 1
  have hm := hd.mass
  norm_num at e1 e2 e3
  exact ⟨a, c, a0.trans_lt ha.1, hac, hc.2.trans_le c1, ha', hc', by linarith, by linarith,
    by linarith⟩

/-- **The mean count in the Poisson model has at least the order n^{2/3}**, if two points cut [0,1]
into parts of mass at most 1/2 and the defects at these points are small. -/
theorem mean_lower_cuts (hd : H1Density f) (hf : Continuous f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (h0 : 0 < q₁) (h12 : q₁ < q₂) (h1 : q₂ < 1)
    (m1 : (∫ x in (0:ℝ)..q₁, f x) ≤ 1/2) (m2 : (∫ x in q₁..q₂, f x) ≤ 1/2)
    (m3 : (∫ x in q₂..1, f x) ≤ 1/2) (d1 : SmallDefect f 0 q₁ 1) (d2 : SmallDefect f q₁ q₂ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
      c*((n:ℝ)^(1/3:ℝ))^2 ≤ segMean win f n 0 1 := by
  have := hd.prob
  obtain ⟨c₀, _, hc₀, -, hord, -⟩ := h1_count_order hd hne
  obtain ⟨C₁, hC₁, hloc⟩ := local_mean (densLaw f)
  have hC0 : 0 < C₁ := by linarith
  refine ⟨c₀/(4*C₁), by positivity, ?_⟩
  filter_upwards [hord, d1.mean hf (ε := c₀/(8*C₁)) (by positivity),
    d2.mean hf (ε := c₀/(8*C₁)) (by positivity), d1.iid hf (ε := (c₀/4)^2) (by positivity),
    d2.iid hf (ε := (c₀/4)^2) (by positivity), eventually_gt_atTop 0]
    with n hord a1 a2 b1 b2 hn win hw
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have e2 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have e3 : (n:ℝ) ≤ (((n:ℝ)^(1/3:ℝ))^2)^2 := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.self_le_rpow_of_one_le hn1 (by norm_num)
  rw [e2] at hord
  have a1 := (abs_le.mp (a1 win hw)).1
  have a2 := (abs_le.mp (a2 win hw)).1
  have b1 := b1 win hw
  have b2 := b2 win hw
  set T := (n:ℝ)^(1/3:ℝ)
  -- the count for the sample size n
  let I (Φ : Batch → ℝ) : ℝ := ∫ X, Φ (draw n X) ∂iidLaw (densLaw f) n
  have low : c₀*T^2 ≤ I (win f n 0 1) := by
    rcases hw with rfl | rfl
    · simp only [I, (winLo_eq hf hn _).1]; exact hord.1
    · simp only [I, (winLo_eq hf hn _).2]; exact hord.1.trans hord.2.1
  have hi (u v : ℝ) : Integrable (fun X => seg win f n u v (draw n X)) (iidLaw (densLaw f) n) :=
    integrable_iid (seg_int hw hf hn u v (densLaw f) n)
  have part {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hm : (∫ x in u..v, f x) ≤ 1/2) :
      I (seg win f n u v) ≤ C₁*segMean win f n u v :=
    hloc n hn _ measurableSet_Ico (by rwa [densLaw_mass hd hu huv hv])
      _ (seg_field hw hf hn _ _) (seg_int hw hf hn u v _ _) (seg_nonneg hw hf hn _ _)
  have p1 := part le_rfl h0.le (h12.trans h1).le m1
  have p2 := part h0.le h12.le h1.le m2
  have p3 := part (h0.trans h12).le h1.le le_rfl m3
  -- the defects
  have def_le {x y z : ℝ} (h : ∫ X, cutDefect win f n x y z (draw n X) ^ 2 ∂iidLaw (densLaw f) n ≤
      (c₀/4)^2*n) : I (cutDefect win f n x y z) ≤ c₀/4*T^2 := by
    have j1 : MemLp (fun X => cutDefect win f n x y z (draw n X)) 2 (iidLaw (densLaw f) n) := by
      refine (memLp_two_iff_integrable_sq
        (((hi x z).sub (hi x y)).sub (hi y z)).aestronglyMeasurable).mpr ?_
      exact integrable_iid (X := fun w => cutDefect win f n x y z w ^ 2)
        (cutDefect_memLp hw hf hn).integrable_sq
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ _ := sq_mean_le j1
      _ ≤ (c₀/4)^2*n := h
      _ ≤ (c₀/4)^2*(T^2)^2 := by gcongr
      _ = _ := by ring
  have s1 := def_le b1
  have s2 := def_le b2
  have eq (x y z : ℝ) : I (cutDefect win f n x y z) =
      I (seg win f n x z) - I (seg win f n x y) - I (seg win f n y z) := by
    have e4 := integral_sub ((hi x z).sub (hi x y)) (hi y z)
    have e5 := integral_sub (hi x z) (hi x y)
    simp only [Pi.sub_apply] at e4
    rw [e5] at e4
    exact e4
  have e6 : I (win f n 0 1) = I (seg win f n 0 1) := by
    simp only [I, seg_pos zero_lt_one]
  rw [eq] at s1 s2
  rw [e6] at low
  have k1 : c₀/2*T^2 ≤
      C₁*(segMean win f n 0 q₁ + segMean win f n q₁ q₂ + segMean win f n q₂ 1) := by
    linarith
  have k2 : C₁*(segMean win f n 0 q₁ + segMean win f n q₁ q₂ + segMean win f n q₂ 1) ≤
      C₁*(segMean win f n 0 1 + 2*(c₀/(8*C₁)*T^2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC0.le
  have k3 : C₁*(segMean win f n 0 1 + 2*(c₀/(8*C₁)*T^2)) =
      C₁*segMean win f n 0 1 + c₀/4*T^2 := by field_simp; ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **The mean count in the Poisson model has at least the order n^{2/3}.** -/
theorem poisson_mean_lower (hr : Regular f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hD : PointDefect f b C) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
      c*((n:ℝ)^(1/3:ℝ))^2 ≤ segMean win f n 0 1 := by
  obtain ⟨q₁, q₂, h0, h12, h1, -, -, m1, m2, m3⟩ := exists_quarters hr ∅
  exact mean_lower_cuts hr.h1 hr.cont hne h0 h12 h1 m1 m2 m3
    (hD.small le_rfl h0 (h12.trans h1) le_rfl) (hD.small h0.le h12 h1 le_rfl)

end OracleCount.CLT
