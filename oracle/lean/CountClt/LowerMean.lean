module

public import CountClt.OuterCuts
public import CountClt.Class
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
(`poisson_mean_lower`). This follows from `h1_count_order` for the sample size n: cut at the median,
then each half is a statistic of the data in a set of probability 1/2. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n : ℕ} {b C q x y z : ℝ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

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
    ∀ᶠ n : ℕ in atTop, ∀ (K : ℕ) (z : ℕ → ℝ), z 0 = 0 → z K ≤ 1 →
      (∀ a < K, b ≤ (n:ℝ)^(1/3:ℝ)*(z (a+1) - z a)) → ∀ win, IsWin win →
      segMean win f n 0 (z K) ≤
        (∑ a ∈ Finset.range K, segMean win f n (z a) (z (a+1))) +
          K*((1+|C|)*(n:ℝ)^(1/3:ℝ)) := by
  filter_upwards [mean_split h hf hb hD, eventually_gt_atTop 0] with n hM hn K z h0 h1 hz win hw
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  induction K with
  | zero => simp [h0, segMean, seg_self le_rfl]
  | succ K ih =>
    have pos (a : ℕ) (ha : a < K+1) : z a ≤ z (a+1) := by
      by_contra h5
      have := mul_nonpos_of_nonneg_of_nonpos hT.le (by linarith : z (a+1) - z a ≤ 0)
      linarith [hz a ha]
    have h2 := ih ((pos K (Nat.lt_succ_self K)).trans h1) fun a ha => hz a (by omega)
    have h3 : (0:ℝ) = z K ∨ b ≤ (n:ℝ)^(1/3:ℝ)*(z K - 0) := by
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · exact .inl h0.symm
      · right
        have h4 : ∀ j, j < K → 0 ≤ z j := by
          intro j
          induction j with
          | zero => intro _; rw [h0]
          | succ j ihj => intro hj; exact (ihj (by omega)).trans (pos j (by omega))
        obtain ⟨j, rfl⟩ : ∃ j, K = j+1 := ⟨K-1, by omega⟩
        refine (hz j (by omega)).trans ?_
        gcongr
        exact h4 j (by omega)
    have h4 := (abs_le.mp (hM 0 (z K) (z (K+1)) le_rfl h1 h3 (.inr (hz K (by omega))) win hw)).2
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

/-- **The mean count in the Poisson model has at least the order n^{2/3}.** -/
theorem poisson_mean_lower (h : Sloped f) (hf : Continuous f) (hb : 0 < b)
    (hD : PointDefect f b C) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
      c*((n:ℝ)^(1/3:ℝ))^2 ≤ segMean win f n 0 1 := by
  have hd := h.h1
  have := hd.prob
  have hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1 := by
    by_contra! h1
    obtain ⟨Λ, hΛ, h2 | h2⟩ := h.slope
    all_goals
      have h3 := (h2 0 1 le_rfl zero_le_one le_rfl).1
      simp only [h1 0 (by simp), h1 1 (by simp), sub_self, sub_zero] at h3
      exact (div_pos one_pos hΛ).not_ge h3
  obtain ⟨c₀, _, hc₀, -, hord, -⟩ := h1_count_order hd hne
  obtain ⟨C₁, hC₁, hloc⟩ := local_mean (densLaw f)
  obtain ⟨C₂, hglob⟩ := defect_transfer (densLaw f)
  obtain ⟨lo, hi, Λ, hB⟩ := h.bounds hf
  -- the median
  obtain ⟨p, p1, p2, p3, p4, p5⟩ := mass_grid hB hf le_rfl zero_lt_one le_rfl hd.mass
    (J := 2) (by norm_num)
  have m1 : ∫ x in (0:ℝ)..p 1, f x = 1/2 := by simpa using p5 1 (by norm_num)
  set q := p 1
  have hq := p4 1
  have m2 : ∫ x in q..(1:ℝ), f x = 1/2 := by
    have := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 q) (hf.intervalIntegrable q 1)
    rw [hd.mass, m1] at this; linarith
  have q0 : 0 < q := hq.1.lt_of_ne fun h1 => by
    rw [show q = 0 from h1.symm, intervalIntegral.integral_same] at m1; norm_num at m1
  have q1 : q < 1 := hq.2.lt_of_ne fun h1 => by
    rw [show q = 1 from h1, intervalIntegral.integral_same] at m2; norm_num at m2
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  let K := |C₂| * |C|
  refine ⟨c₀/(4*C₁), by positivity, ?_⟩
  filter_upwards [hord, hD, mean_split hd hf hb hD, hT.eventually_ge_atTop (b/q),
    hT.eventually_ge_atTop (b/(1-q)), hT.eventually_ge_atTop (4*(1+|C|)*C₁/c₀),
    hT.eventually_ge_atTop (256*K/c₀^4+1), eventually_gt_atTop 0]
    with n hord hD hM t1 t2 t3 t4 hn win hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set T := (n:ℝ)^(1/3:ℝ) with hTd
  have hT0 : 0 < T := Real.rpow_pos_of_pos hn' _
  have e1 : (n:ℝ) = T^3 := by
    rw [hTd, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have e2 : (n:ℝ)^(2/3:ℝ) = T^2 := by
    rw [hTd, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  rw [e2] at hord
  have b1 : b ≤ T*(q-0) := by rw [sub_zero]; rwa [div_le_iff₀ q0] at t1
  have b2 : b ≤ T*(1-q) := by rwa [div_le_iff₀ (by linarith)] at t2
  -- the count for the sample size n
  let I (Φ : Batch → ℝ) : ℝ := ∫ X, Φ (draw n X) ∂iidLaw (densLaw f) n
  have a1 : c₀*T^2 ≤ I (win f n 0 1) := by
    rcases hw with rfl | rfl
    · simp only [I, (winLo_eq hf hn _).1]; exact hord.1
    · simp only [I, (winLo_eq hf hn _).2]; exact hord.1.trans hord.2.1
  have i1 := seg_int hw hf hn 0 1 (densLaw f) n
  have i2 := seg_int hw hf hn 0 q (densLaw f) n
  have i3 := seg_int hw hf hn q 1 (densLaw f) n
  have a2 : I (seg win f n 0 q) ≤ C₁*segMean win f n 0 q :=
    hloc n hn _ measurableSet_Ico (by rw [densLaw_mass hd le_rfl hq.1 hq.2, m1])
      _ (seg_field hw hf hn _ _) i2 (seg_nonneg hw hf hn _ _)
  have a3 : I (seg win f n q 1) ≤ C₁*segMean win f n q 1 :=
    hloc n hn _ measurableSet_Ico (by rw [densLaw_mass hd hq.1 hq.2 le_rfl, m2])
      _ (seg_field hw hf hn _ _) i3 (seg_nonneg hw hf hn _ _)
  let D (w : Batch) : ℝ := seg win f n 0 1 w - seg win f n 0 q w - seg win f n q 1 w
  have mD : Measurable D := ((seg_meas hw hf hn _ _).sub (seg_meas hw hf hn _ _)).sub
    (seg_meas hw hf hn _ _)
  have eD (w : Batch) : win f n 0 1 w - win f n 0 q w - win f n q 1 w = D w := by
    simp only [D, seg_pos zero_lt_one, seg_pos q0, seg_pos q1]
  obtain ⟨d1, d2⟩ := hD 0 q 1 le_rfl le_rfl b1 b2 win hw
  simp only [eD] at d1 d2
  have e4 (w : Batch) : |D w|^4 = D w^4 := by
    rw [show 4 = 2*2 from rfl, pow_mul, sq_abs, ← pow_mul]
  simp only [e4] at d1 d2
  have d3 := hglob n hn D mD d1
  have j1 : Integrable (fun X => D (draw n X)) (iidLaw (densLaw f) n) :=
    integrable_iid ((i1.sub i2).sub i3)
  -- the defect is small
  have a4 : I D ≤ c₀*T^2/4 := by
    have h1 : (I D)^2 ≤ ∫ X, D (draw n X)^2 ∂iidLaw (densLaw f) n := by
      have hL : MemLp (fun X => D (draw n X)) 2 (iidLaw (densLaw f) n) := by
        refine (memLp_two_iff_integrable_sq j1.aestronglyMeasurable).mpr ?_
        have hL4 := ((seg_memLp hw hf hn 0 1 (densLaw f) n).sub
          (seg_memLp hw hf hn 0 q (densLaw f) n)).sub (seg_memLp hw hf hn q 1 (densLaw f) n)
        exact integrable_iid (X := fun w => D w^2) hL4.integrable_sq
      have := variance_nonneg (fun X => D (draw n X)) (iidLaw (densLaw f) n)
      rw [variance_eq_sub hL] at this
      simp only [Pi.pow_apply] at this
      exact sub_nonneg.mp this
    have h2 : (I D)^4 ≤ K*√n*T^4 := by
      calc (I D)^4 = ((I D)^2)^2 := by ring
        _ ≤ (∫ X, D (draw n X)^2 ∂iidLaw (densLaw f) n)^2 := by gcongr
        _ ≤ _ := d3
        _ ≤ |C₂| * √n * (|C| * T^4) := by
          have h3 : 0 ≤ ∫ w, D w^4 ∂poissonSample (densLaw f) n :=
            integral_nonneg fun w => by positivity
          calc _ ≤ |C₂| * √n * ∫ w, D w^4 ∂poissonSample (densLaw f) n := by
                gcongr; exact le_abs_self _
            _ ≤ _ := by gcongr; exact d2.trans (by gcongr; exact le_abs_self _)
        _ = _ := by simp only [K]; ring
    have hK : 0 ≤ K := by positivity
    have hT1 : 1 ≤ T := le_trans (by linarith [show 0 ≤ 256*K/c₀^4 by positivity]) t4
    have h3 : √n ≤ T^2 := by
      rw [Real.sqrt_le_left (by positivity), e1]
      calc T^3 ≤ T^4 := pow_le_pow_right₀ hT1 (by norm_num)
        _ = _ := by ring
    have h4 : 256*K ≤ c₀^4*T := by
      have : 256*K/c₀^4 ≤ T := by linarith
      rwa [div_le_iff₀' (by positivity)] at this
    have h5 : (I D)^4 ≤ (c₀*T^2/4)^4 := by
      have h6 : T ≤ T^2 := le_self_pow₀ hT1 two_ne_zero
      calc _ ≤ K*T^2*T^4 := h2.trans (by gcongr)
        _ = (256*K)*T^6/256 := by ring
        _ ≤ (c₀^4*T^2)*T^6/256 := by
          have h7 := h4.trans (mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ c₀^4))
          gcongr ?_*_/_
        _ = _ := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h5
  have a5 : I (win f n 0 1) = I (seg win f n 0 q) + I (seg win f n q 1) + I D := by
    have k2 : Integrable (fun X => seg win f n 0 q (draw n X)) (iidLaw (densLaw f) n) :=
      integrable_iid i2
    have k3 : Integrable (fun X => seg win f n q 1 (draw n X)) (iidLaw (densLaw f) n) :=
      integrable_iid i3
    simp only [I]
    rw [← integral_add k2 k3, ← integral_add (f := fun X => seg win f n 0 q (draw n X) +
      seg win f n q 1 (draw n X)) (k2.add k3) j1]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [D, seg_pos zero_lt_one]; ring
  have a6 := (abs_le.mp (hM 0 q 1 le_rfl le_rfl (.inr b1) (.inr b2) win hw)).1
  have a7 : (1+|C|)*T*C₁ ≤ c₀*T^2/4 := by
    rw [div_le_iff₀ hc₀] at t3
    nlinarith
  have a8 : C₁*(segMean win f n 0 q + segMean win f n q 1) ≤
      C₁*(segMean win f n 0 1 + (1+|C|)*T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end OracleCount.CLT
