module

public import CountClt.LimitWindow
import Mathlib.Tactic

/-! # The limit of the variance in a window, and `count_clt`

The rest of section 10.4 of `oracle/notes/clt-lean.md`. `near_mean` and `near_mean_poisson` give the
means of bounded functions of the scaled count and of the number of observations, `window_four`
bounds the fourth moments, `pair_near` compares two densities, and `window_var_of` is the limit of
the variance and of the covariance with the sample size. Then `count_clt_near` is the limit of
Var m/n. All this is from `WindowNear`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot SharpRisk SharpCount SharpCount.Mesh OracleCount.AlmostSure

/-! ### Bounded functions, fixed sample size -/

theorem tiltUp_nonneg {a η δ : ℝ} (ha : 0 < a) (hη : 0 < η) (hδ : 0 < δ) (k : ℕ) (g : ℕ → ℝ) :
    0 ≤ tiltUp a η δ k g := by
  refine div_nonneg (sub_nonneg.mpr (best_mono (Nat.zero_le k) fun i j _ _ _ => ?_)) hη.le
  refine Finset.sum_le_sum fun x _ => ?_
  have : 0 ≤ η*tub a δ (path δ g) i j x :=
    mul_nonneg hη.le (mul_nonneg hδ.le (tri_nonneg ha _))
  unfold til; linarith

theorem winNoise_meas (f g : ℝ → ℝ) (n : ℕ) (a b : ℝ) (k i : ℕ) :
    Measurable fun w => winNoise f g n a b k w i := by
  have hc (l r : ℝ) : Measurable fun w : Batch => (cnt w l r : ℝ) :=
    (measurable_of_countable fun k : ℕ => (k:ℝ)).comp (measurable_countIn measurableSet_Ico)
  exact (((hc _ _).sub_const _).const_mul _).div_const _

/-- The scaled count. -/
def WinCase.count {L : ℝ} (d : WinCase L) (n : ℕ) (w : Batch) : ℝ :=
  d.win d.f n (d.u n) (d.v n) w/√(unitMass d.f d.g n (d.u n))

/-- The standardized number of observations. -/
def WinCase.size {L : ℝ} (d : WinCase L) (n : ℕ) (w : Batch) : ℝ :=
  winSize d.f d.g n (d.u n) (d.v n) w

theorem WinCase.count_nonneg {L : ℝ} (d : WinCase L) {n : ℕ} (hn : 0 < n) (w : Batch) :
    0 ≤ d.count n w :=
  div_nonneg (d.isWin.range d.smooth.cont hn (d.seq.lt n) w).1 (Real.sqrt_nonneg _)

theorem WinCase.count_field {L : ℝ} (d : WinCase L) {n : ℕ} (hn : 0 < n) :
    Measurable[countField (Ico (d.u n) (d.v n))] (d.count n) := by
  let _ : MeasurableSpace Batch := countField (Ico (d.u n) (d.v n))
  exact Measurable.div_const (d.isWin.measurable d.smooth.cont hn (d.seq.lt n)) _

theorem WinCase.size_field {L : ℝ} (d : WinCase L) (n : ℕ) :
    Measurable[countField (Ico (d.u n) (d.v n))] (d.size n) := by
  have h := countIn_field (A := Ico (d.u n) (d.v n)) measurableSet_Ico subset_rfl
  let _ : MeasurableSpace Batch := countField (Ico (d.u n) (d.v n))
  exact ((((measurable_of_countable fun k : ℕ => (k:ℝ)).comp h).sub_const _).const_mul
    _).div_const _

theorem WinCase.count_meas {L : ℝ} (d : WinCase L) {n : ℕ} (hn : 0 < n) :
    Measurable (d.count n) := (d.count_field hn).mono (countField_le _) le_rfl

theorem WinCase.size_meas {L : ℝ} (d : WinCase L) (n : ℕ) : Measurable (d.size n) :=
  (d.size_field n).mono (countField_le _) le_rfl

theorem min_lip {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : 0 ≤ M) :
    |min x M - min y M| ≤ |x - y| ∧ |min x M - min y M| ≤ M := by
  refine ⟨?_, ?_⟩
  · simpa using abs_min_sub_min_le_max x M y M
  · obtain ⟨h1, h2, -⟩ := min_cut hM hx
    obtain ⟨h3, h4, -⟩ := min_cut hM hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {L M K R ϑ : ℝ} {G ρ : ℝ → ℝ}

theorem lip_bound (hG : ∀ s ∈ Icc 0 M, ∀ t ∈ Icc 0 M, |G s - G t| ≤ K * |s-t|) (hK : 0 ≤ K)
    (hM : 0 ≤ M) {t : ℝ} (ht : t ∈ Icc 0 M) : |G t| ≤ |G 0| + K*M := by
  have h1 := hG t ht 0 ⟨le_rfl, hM⟩
  rw [sub_zero, abs_of_nonneg ht.1] at h1
  have h2 := abs_sub_abs_le_abs_sub (G t) (G 0)
  have h3 : K*t ≤ K*M := mul_le_mul_of_nonneg_left ht.2 hK
  linarith

/-- **Bounded functions of the count and of the number of observations**, for a fixed sample size.
The mean is close to one number for all densities. This number is zero in the odd case. -/
theorem near_mean (hN : WindowNear) (hL : 0 < L) (hM : 0 ≤ M) (hGc : Continuous G)
    (hK : 0 ≤ K) (hG : ∀ s ∈ Icc 0 M, ∀ t ∈ Icc 0 M, |G s - G t| ≤ K * |s-t|)
    (hρ : Continuous ρ) (hR : ∀ x, |ρ x| ≤ R) (hϑ : 0 < ϑ) :
    ∃ c : ℝ, (∀ d : WinCase L, ∀ᶠ n : ℕ in atTop,
      |(∫ x, G (min (d.count n (draw n x)) M) * ρ (d.size n (draw n x)) ∂iidLaw (densLaw d.f) n)
        - c| ≤ ϑ) ∧ ((∀ x, G x = x) → (∀ x, ρ (-x) = -ρ x) → c = 0) := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  obtain ⟨e, he, he1⟩ : ∃ e : ℝ, 0 < e ∧ R*K*(1+M)*e ≤ ϑ/2 := by
    refine ⟨ϑ/2/(R*K*(1+M)+1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨a, η, ha, hη, hk⟩ := hN L e hL he
  obtain ⟨k, hk, hk0⟩ := (hk.and (eventually_gt_atTop 0)).exists
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hδ : 0 < L/k := by positivity
  let φ (y : ℕ → ℝ) : ℝ := G (min (tiltUp a η (L/k) k y) M) * ρ ((∑ i ∈ Finset.range k, y i)/√k)
  have hφc : Continuous φ :=
    (hGc.comp ((tiltUp_continuous a η (L/k) k).min continuous_const)).mul
      (hρ.comp ((continuous_finsetSum _ fun i _ => continuous_apply i).div_const _))
  have hmem {x : ℝ} (hx : 0 ≤ x) : min x M ∈ Icc 0 M := ⟨(min_cut hM hx).1, (min_cut hM hx).2.1⟩
  have hφb (y) : |φ y| ≤ (|G 0| + K*M)*R := by
    rw [abs_mul]
    exact mul_le_mul (lip_bound hG hK hM (hmem (tiltUp_nonneg ha hη hδ k y))) (hR _)
      (abs_nonneg _) (by positivity)
  have hφd (x y : ℕ → ℝ) (h : ∀ i < k, x i = y i) : φ x = φ y := by
    simp only [φ]
    rw [tiltUp_congr hδ h, Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)]
  refine ⟨∫ y, φ y ∂gaussLaw, fun d => ?_, fun h1 h2 => ?_⟩
  · have hP := d.smooth.prob
    have h1 := winNoise_tendsto hL d.smooth d.seq hk0 hφc ⟨_, hφb⟩ hφd
    have h2 := (h1.sub_const (∫ y, φ y ∂gaussLaw)).abs.eventually_le_const
      (show |(∫ y, φ y ∂gaussLaw) - ∫ y, φ y ∂gaussLaw| < ϑ/2 by
        rw [sub_self, abs_zero]; positivity)
    filter_upwards [h2, hk d.f d.g d.smooth d.u d.v d.seq d.win d.isWin, eventually_gt_atTop 0]
      with n h2 h3 hn
    set Q := iidLaw (densLaw d.f) n
    let N (x : Fin n → ℝ) : ℕ → ℝ := winNoise d.f d.g n (d.u n) (d.v n) k (draw n x)
    let A (x : Fin n → ℝ) : ℝ := tiltUp a η (L/k) k (N x)
    have mN : Measurable N := Measurable.of_eval fun i =>
      (winNoise_meas d.f d.g n (d.u n) (d.v n) k i).comp (measurable_draw n)
    have mA : Measurable A := (tiltUp_continuous a η (L/k) k).measurable.comp mN
    have mX : Measurable fun x => d.count n (draw n x) := (d.count_meas hn).comp (measurable_draw n)
    have mZ : Measurable fun x => d.size n (draw n x) := (d.size_meas n).comp (measurable_draw n)
    let B : Set (Fin n → ℝ) := {x | e < |d.count n (draw n x) - A x|}
    have mB : MeasurableSet B := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (mX.sub mA))
    have hB : Q.real B ≤ e := h3
    have iφ : Integrable (fun x => φ (N x)) Q :=
      Integrable.of_bound (hφc.measurable.comp mN).aestronglyMeasurable _
        (ae_of_all _ fun x => hφb _)
    have iF : Integrable
        (fun x => G (min (d.count n (draw n x)) M) * ρ (d.size n (draw n x))) Q := by
      refine Integrable.of_bound ((hGc.measurable.comp (mX.min measurable_const)).mul
        (hρ.measurable.comp mZ)).aestronglyMeasurable ((|G 0| + K*M)*R) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (lip_bound hG hK hM (hmem (d.count_nonneg hn _))) (hR _)
        (abs_nonneg _) (by positivity)
    have h4 : |(∫ x, G (min (d.count n (draw n x)) M) * ρ (d.size n (draw n x)) ∂Q) -
        ∫ x, φ (N x) ∂Q| ≤ R*K*(1+M)*e := by
      rw [← integral_sub iF iφ, ← Real.norm_eq_abs]
      have iB : Integrable (B.indicator fun _ => M) Q := (integrable_const M).indicator mB
      refine (norm_integral_le_of_norm_le (((integrable_const e).add iB).const_mul (R*K))
        (ae_of_all _ fun x => ?_)).trans ?_
      · have hx := d.count_nonneg hn (draw n x)
        have hy := tiltUp_nonneg ha hη hδ k (N x)
        have es : (∑ i ∈ Finset.range k, N x i)/√k = d.size n (draw n x) :=
          sum_noise d.g d.smooth.cont n (d.seq.lt n).le hk0 (draw n x)
        have h5 : |min (d.count n (draw n x)) M - min (A x) M| ≤
            e + B.indicator (fun _ => M) x := by
          obtain ⟨b1, b2⟩ := min_lip hx hy hM
          by_cases hxB : x ∈ B
          · rw [indicator_of_mem hxB]; exact b2.trans (by linarith)
          · rw [indicator_of_notMem hxB, add_zero]; exact b1.trans (not_lt.mp hxB)
        simp only [φ, es, Pi.add_apply]
        rw [← sub_mul, Real.norm_eq_abs, abs_mul]
        calc _ ≤ K*(e + B.indicator (fun _ => M) x)*R := by
              refine mul_le_mul ((hG _ (hmem hx) _ (hmem hy)).trans
                (mul_le_mul_of_nonneg_left h5 hK)) (hR _) (abs_nonneg _) ?_
              exact mul_nonneg hK ((abs_nonneg _).trans h5)
          _ = _ := by ring
      · rw [integral_const_mul]
        simp only [Pi.add_apply]
        rw [integral_add (integrable_const e) iB, integral_indicator mB]
        simp only [integral_const, probReal_univ, one_mul, measureReal_restrict_apply_univ,
          smul_eq_mul]
        calc R*K*(e + Q.real B*M) ≤ R*K*(e + e*M) := by gcongr
          _ = _ := by ring
    have e1 (x y z : ℝ) : x - z = (x-y) + (y-z) := by ring
    rw [e1 _ (∫ x, φ (N x) ∂Q)]
    exact (abs_add_le _ _).trans (by linarith)
  · have h3 := tiltUp_odd (a := a) (η := η) (M := M) hδ hk0 (ρ := fun x => ρ (x/√k))
      (hρ.measurable.comp (measurable_id.div_const _)) fun x => by rw [neg_div, h2]
    simp only [φ, h1]
    exact h3

/-! ### The Poisson model -/

/-- The probability of the window goes to zero. -/
theorem WinCase.prob_tendsto (d : WinCase L) :
    Tendsto (fun n => (densLaw d.f).real (Ico (d.u n) (d.v n))) atTop (𝓝 0) := by
  obtain ⟨lo, hi, Λ, hb⟩ := d.smooth.sloped.bounds d.smooth.cont
  have h1 := (d.seq.width d.smooth).const_mul hi
  rw [mul_zero] at h1
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) h1
  rw [densLaw_mass d.smooth.sloped.h1 (d.seq.low n) (d.seq.lt n).le (d.seq.high n)]
  exact (hb.mass d.smooth.cont (d.seq.low n) (d.seq.lt n).le (d.seq.high n)).2

/-- The same limits in the Poisson model. -/
theorem near_mean_poisson (hN : WindowNear) (hL : 0 < L) (hM : 0 ≤ M) (hGc : Continuous G)
    (hK : 0 ≤ K) (hG : ∀ s ∈ Icc 0 M, ∀ t ∈ Icc 0 M, |G s - G t| ≤ K * |s-t|)
    (hρ : Continuous ρ) (hR : ∀ x, |ρ x| ≤ R) (hϑ : 0 < ϑ) :
    ∃ c : ℝ, (∀ d : WinCase L, ∀ᶠ n : ℕ in atTop,
      |(∫ w, G (min (d.count n w) M) * ρ (d.size n w) ∂poissonSample (densLaw d.f) n) - c| ≤ ϑ) ∧
      ((∀ x, G x = x) → (∀ x, ρ (-x) = -ρ x) → c = 0) := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  obtain ⟨c, h1, h2⟩ := near_mean hN hL hM hGc hK hG hρ hR (half_pos hϑ)
  refine ⟨c, fun d => ?_, h2⟩
  have hP := d.smooth.prob
  set D := (|G 0| + K*M)*R
  have h3 : Tendsto (fun n : ℕ => √(2*((densLaw d.f).real (Ico (d.u n) (d.v n)) + 1/n)*D^2))
      atTop (𝓝 0) := by
    have h4 := (((d.prob_tendsto.add tendsto_one_div_atTop_nhds_zero_nat).const_mul 2).mul_const
      (D^2)).sqrt
    simpa using h4
  filter_upwards [h1 d, h3.eventually_le_const (half_pos hϑ), eventually_ge_atTop 4,
    d.prob_tendsto.eventually_le_const one_half_pos] with n h1 h3 hn hp
  have hn0 : 0 < n := by omega
  set P := poissonSample (densLaw d.f) n
  let Φ (w : Batch) : ℝ := G (min (d.count n w) M) * ρ (d.size n w)
  have hΦ : Measurable[countField (Ico (d.u n) (d.v n))] Φ := by
    have a1 := d.count_field hn0
    have a2 := d.size_field n
    let _ : MeasurableSpace Batch := countField (Ico (d.u n) (d.v n))
    exact (hGc.measurable.comp (a1.min measurable_const)).mul (hρ.measurable.comp a2)
  have hb (w) : ‖Φ w‖ ≤ D := by
    have hx := d.count_nonneg hn0 w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (lip_bound hG hK hM ⟨(min_cut hM hx).1, (min_cut hM hx).2.1⟩) (hR _)
      (abs_nonneg _) (by positivity)
  have hm := (hΦ.mono (countField_le _) le_rfl).aestronglyMeasurable (μ := P)
  have h4 := window_tv (densLaw d.f) measurableSet_Ico hp hn hΦ (MemLp.of_bound hm D
    (ae_of_all _ hb))
  have h5 : ∫ w, Φ w ^ 2 ∂P ≤ D^2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) (integrable_const (D^2))
      (ae_of_all _ fun w => ?_)).trans (by simp)
    exact sq_le_sq' (abs_le.mp (hb w)).1 (abs_le.mp (hb w)).2
  have h6 : |(∫ x, Φ (draw n x) ∂iidLaw (densLaw d.f) n) - ∫ w, Φ w ∂P| ≤ ϑ/2 := by
    refine h4.trans (le_trans (Real.sqrt_le_sqrt ?_) h3)
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have h1' : |(∫ x, Φ (draw n x) ∂iidLaw (densLaw d.f) n) - c| ≤ ϑ/2 := h1
  change |(∫ w, Φ w ∂P) - c| ≤ ϑ
  rw [abs_sub_comm] at h6
  have e1 (x y z : ℝ) : x - z = (x-y) + (y-z) := by ring
  rw [e1 _ (∫ x, Φ (draw n x) ∂iidLaw (densLaw d.f) n)]
  exact (abs_add_le _ _).trans (by linarith)

/-! ### Fourth moments -/

/-- The fourth moments of the scaled count are bounded. The bound depends on the density. -/
theorem WinCase.count_four (d : WinCase L) (hL : 0 < L) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    MemLp (d.count n) 4 (poissonSample (densLaw d.f) n) ∧
      ∫ w, d.count n w ^ 4 ∂poissonSample (densLaw d.f) n ≤ C := by
  have hP := d.smooth.prob
  obtain ⟨c, C, hc, hC, hu⟩ := d.smooth.unit_bounds
  have hr := d.smooth.sloped.regular d.smooth.cont
  obtain ⟨M, hM⟩ := envelope hr.cont hr.h1 hr.pos hr.lip (show 0 < L/2*c by positivity)
  refine ⟨(|M 4| + 1)*(2*L*C)^4/c^2, by positivity, ?_⟩
  filter_upwards [hM, eventually_gt_atTop 0,
    d.seq.len.eventually_const_le (show L/2 < L by linarith),
    d.seq.len.eventually_le_const (show L < 2*L by linarith)] with n hM hn h1 h2
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm := d.seq.mem_left n
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  obtain ⟨⟨a1, a2⟩, a3, -⟩ := hu n hn _ hm
  have hℓ := d.smooth.unitLen_pos hn hm
  have hN0 := d.smooth.unitMass_pos hn hm
  have eT : (n:ℝ)^(-(1/3):ℝ) = ((n:ℝ)^(1/3:ℝ))⁻¹ := Real.rpow_neg hn'.le _
  have e2 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  rw [le_div_iff₀ hℓ] at h1
  rw [div_le_iff₀ hℓ] at h2
  rw [e2] at a3
  have m4 := d.isWin.four (μ := densLaw d.f) (n := n) d.smooth.cont hn (d.seq.lt n)
  have h3 : L/2*c*(n:ℝ)^(-(1/3):ℝ) ≤ d.v n - d.u n := by
    refine le_trans ?_ h1
    rw [eT, mul_assoc, ← div_eq_mul_inv]
    gcongr
  obtain ⟨Z, hZ, hle⟩ := hM _ _ (d.seq.low n) (d.seq.high n) h3
  have h4 : ∫ w, d.win d.f n (d.u n) (d.v n) w ^ 4 ∂poissonSample (densLaw d.f) n ≤
      (|M 4| + 1)*(((n:ℝ)^(1/3:ℝ))^2*(d.v n - d.u n))^4 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun w => by positivity) (hZ.int 4) ?_).trans
      ((hZ.le 4).trans ?_)
    · filter_upwards [hle] with w hle
      exact pow_le_pow_left₀ (d.isWin.range d.smooth.cont hn (d.seq.lt n) w).1
        (hle _ _ le_rfl le_rfl h3 d.win d.isWin) 4
    · simp only [e2]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) (by positivity)
  refine ⟨m4.mul_const _, ?_⟩
  set T := (n:ℝ)^(1/3:ℝ)
  set N0 := unitMass d.f d.g n (d.u n)
  have h5 (w) : d.count n w ^ 4 = d.win d.f n (d.u n) (d.v n) w ^ 4/N0^2 := by
    have : √N0^4 = N0^2 := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt hN0.le]
    rw [WinCase.count, div_pow, this]
  simp only [h5]
  rw [integral_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hgap : 0 ≤ d.v n - d.u n := (sub_pos.mpr (d.seq.lt n)).le
  have h6 : d.v n - d.u n ≤ 2*L*(C/T) := h2.trans (by gcongr)
  calc _ ≤ (|M 4| + 1)*(T^2*(d.v n - d.u n))^4*c^2 := by gcongr
    _ ≤ (|M 4| + 1)*(T^2*(2*L*(C/T)))^4*c^2 := by gcongr
    _ = (|M 4| + 1)*(2*L*C)^4*(c*T^2)^2 := by field_simp
    _ ≤ _ := by gcongr

theorem WinCase.mass_eq (d : WinCase L) (n : ℕ) :
    n*(densLaw d.f).real (Ico (d.u n) (d.v n)) = winMass d.f n (d.u n) (d.v n) := by
  rw [densLaw_mass d.smooth.sloped.h1 (d.seq.low n) (d.seq.lt n).le (d.seq.high n), winMass]

theorem WinCase.size_eq (d : WinCase L) (n : ℕ) (w : Batch) :
    d.size n w = SignType.sign (d.g (d.u n)) *
      cen (densLaw d.f) n (Ico (d.u n) (d.v n)) w/√(winMass d.f n (d.u n) (d.v n)) := by
  rw [cen, d.mass_eq]; rfl

theorem WinCase.size_four (d : WinCase L) (hL : 0 < L) : ∀ᶠ n : ℕ in atTop,
    MemLp (d.size n) 4 (poissonSample (densLaw d.f) n) ∧
      ∫ w, d.size n w ^ 4 ∂poissonSample (densLaw d.f) n ≤ 4 := by
  have hP := d.smooth.prob
  filter_upwards [(d.seq.mass_top d.smooth hL).eventually_ge_atTop 1] with n hm
  change 1 ≤ winMass d.f n (d.u n) (d.v n) at hm
  obtain ⟨i4, -, -, m4⟩ := cen_moments (μ := densLaw d.f) (n := n)
    (measurableSet_Ico (a := d.u n) (b := d.v n))
  rw [d.mass_eq] at m4
  set m := winMass d.f n (d.u n) (d.v n)
  have hs := d.smooth.sign_sq (d.seq.mem_left n)
  have h5 (w) : d.size n w ^ 4 = cen (densLaw d.f) n (Ico (d.u n) (d.v n)) w ^ 4/m^2 := by
    have h1 : √m^4 = m^2 := by
      rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt (by linarith)]
    have h2 : ((SignType.sign (d.g (d.u n)) : ℝ))^4 = 1 := by
      rw [show (4:ℕ) = 2*2 from rfl, pow_mul, hs, one_pow]
    rw [d.size_eq, div_pow, mul_pow, h1, h2, one_mul]
  refine ⟨(memLp_four_iff (d.size_meas n).aestronglyMeasurable).mpr ?_, ?_⟩
  · simp only [h5]; exact i4.div_const _
  · simp only [h5]
    rw [integral_div, m4, div_le_iff₀ (by positivity)]
    nlinarith

/-! ### Two densities -/

/-- **Two densities have the same limits.** H is a function of the scaled count and of the number of
observations, and it is close to a bounded function of product form below every level M. -/
theorem pair_near (hN : WindowNear) (hL : 0 < L) {H : ℝ → ℝ → ℝ}
    (hH : Measurable (Function.uncurry H))
    {G ρ : ℝ → ℝ → ℝ} {K R : ℝ → ℝ} (hGc : ∀ M, Continuous (G M)) (hρ : ∀ M, Continuous (ρ M))
    (hK : ∀ M, 1 ≤ M → 0 ≤ K M)
    (hG : ∀ M, 1 ≤ M → ∀ s ∈ Icc 0 M, ∀ t ∈ Icc 0 M, |G M s - G M t| ≤ K M * |s-t|)
    (hR : ∀ M, 1 ≤ M → ∀ x, |ρ M x| ≤ R M)
    (hc : ∀ M, 1 ≤ M → ∀ x z, 0 ≤ x → |H x z - G M (min x M) * ρ M z| ≤ 2*(x^4+z^4)/M)
    (d d' : WinCase L) (hϑ : 0 < ϑ) : ∃ c : ℝ,
      (∀ᶠ n : ℕ in atTop,
        |(∫ w, H (d.count n w) (d.size n w) ∂poissonSample (densLaw d.f) n) - c| ≤ ϑ) ∧
      (∀ᶠ n : ℕ in atTop,
        |(∫ w, H (d'.count n w) (d'.size n w) ∂poissonSample (densLaw d'.f) n) - c| ≤ ϑ) ∧
      ((∀ M x, G M x = x) → (∀ M, 1 ≤ M → ∀ x, ρ M (-x) = -ρ M x) → c = 0) := by
  obtain ⟨C, hC, h1⟩ := d.count_four hL
  obtain ⟨C', hC', h1'⟩ := d'.count_four hL
  let M := 1 + 4*(C+C'+4)/ϑ
  have hM : 1 ≤ M := by have : 0 ≤ 4*(C+C'+4)/ϑ := by positivity
                        simp only [M]; linarith
  have hM0 : 0 < M := by linarith
  have hMϑ : 2*(C+C'+4)/M ≤ ϑ/2 := by
    rw [div_le_iff₀ hM0]
    have : ϑ/2*M = ϑ/2 + 2*(C+C'+4) := by simp only [M]; field_simp; ring
    linarith
  obtain ⟨c, h2, h3⟩ := near_mean_poisson hN hL hM0.le (hGc M) (hK M hM) (hG M hM) (hρ M) (hR M hM)
    (half_pos hϑ)
  have key (e : WinCase L) {E : ℝ} (hE : 2*(E+4)/M ≤ ϑ/2) (h1 : ∀ᶠ n : ℕ in atTop,
      MemLp (e.count n) 4 (poissonSample (densLaw e.f) n) ∧
        ∫ w, e.count n w ^ 4 ∂poissonSample (densLaw e.f) n ≤ E) : ∀ᶠ n : ℕ in atTop,
      |(∫ w, H (e.count n w) (e.size n w) ∂poissonSample (densLaw e.f) n) - c| ≤ ϑ := by
    have hP := e.smooth.prob
    filter_upwards [h1, h2 e, e.size_four hL, eventually_gt_atTop 0] with n ⟨a1, a2⟩ h2 ⟨b1, b2⟩ hn
    set P := poissonSample (densLaw e.f) n
    have mX := e.count_meas hn
    have mZ := e.size_meas n
    have i1 := (memLp_four_iff mX.aestronglyMeasurable).mp a1
    have i2 := (memLp_four_iff mZ.aestronglyMeasurable).mp b1
    let F (w : Batch) : ℝ := H (e.count n w) (e.size n w)
    let F' (w : Batch) : ℝ := G M (min (e.count n w) M) * ρ M (e.size n w)
    have mF : Measurable F := hH.comp (mX.prodMk mZ)
    have mF' : Measurable F' := ((hGc M).measurable.comp (mX.min measurable_const)).mul
      ((hρ M).measurable.comp mZ)
    have iF' : Integrable F' P := by
      refine Integrable.of_bound mF'.aestronglyMeasurable ((|G M 0| + K M*M)*R M)
        (ae_of_all _ fun w => ?_)
      have hx := e.count_nonneg hn w
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (lip_bound (hG M hM) (hK M hM) hM0.le
        ⟨(min_cut hM0.le hx).1, (min_cut hM0.le hx).2.1⟩) (hR M hM _) (abs_nonneg _)
        (by have := hK M hM; positivity)
    have iB : Integrable (fun w => 2*(e.count n w ^ 4 + e.size n w ^ 4)/M) P :=
      ((i1.add i2).const_mul 2).div_const M
    have hle (w) : ‖F w - F' w‖ ≤ 2*(e.count n w ^ 4 + e.size n w ^ 4)/M :=
      hc M hM _ _ (e.count_nonneg hn w)
    have iD : Integrable (fun w => F w - F' w) P :=
      iB.mono' (mF.sub mF').aestronglyMeasurable (ae_of_all _ hle)
    have iF : Integrable F P := (iD.add iF').congr (ae_of_all _ fun w => by simp)
    have h4 : |(∫ w, F w ∂P) - ∫ w, F' w ∂P| ≤ ϑ/2 := by
      rw [← integral_sub iF iF']
      refine (norm_integral_le_of_norm_le iB (ae_of_all _ hle)).trans (le_trans ?_ hE)
      rw [integral_div, integral_const_mul, integral_add i1 i2]
      gcongr
    have h2' : |(∫ w, F' w ∂P) - c| ≤ ϑ/2 := h2
    change |(∫ w, F w ∂P) - c| ≤ ϑ
    have e1 (x y z : ℝ) : x - z = (x-y) + (y-z) := by ring
    rw [e1 _ (∫ w, F' w ∂P)]
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨c, key d (le_trans (by gcongr; linarith) hMϑ) h1,
    key d' (le_trans (by gcongr; linarith) hMϑ) h1', fun a1 a2 => h3 (a1 M) (a2 M hM)⟩

/-- Sequences that are close to common numbers have one limit. -/
theorem common_limit {ι : Type*} {S : ι → ℕ → ℝ} (h : ∀ i j, ∀ ϑ : ℝ, 0 < ϑ → ∃ c : ℝ,
    (∀ᶠ n in atTop, |S i n - c| ≤ ϑ) ∧ ∀ᶠ n in atTop, |S j n - c| ≤ ϑ) :
    ∃ l : ℝ, ∀ i, Tendsto (S i) atTop (𝓝 l) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => hι.elim i⟩
  have hs : CauchySeq (S i₀) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨c, h1, -⟩ := h i₀ i₀ (ε/3) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp h1
    refine ⟨N, fun n hn => ?_⟩
    have h2 := abs_le.mp (hN n hn)
    have h3 := abs_le.mp (hN N le_rfl)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hs
  refine ⟨l, fun i => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, h1, h2⟩ := h i i₀ (ε/4) (by positivity)
  filter_upwards [h1, h2, (Metric.tendsto_nhds.mp hl) (ε/4) (by positivity)] with n h1 h2 h3
  rw [Real.dist_eq] at h3 ⊢
  have h1 := abs_le.mp h1
  have h2 := abs_le.mp h2
  have h3 := abs_lt.mp h3
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### The variance -/

/-- The covariance of the count with the sample size, from the number of observations in the
window. -/
theorem WinCase.cov_eq (d : WinCase L) {n : ℕ} (hn : 0 < n)
    (hm : 0 < winMass d.f n (d.u n) (d.v n)) :
    cov[d.win d.f n (d.u n) (d.v n), fun w => (w.1:ℝ); poissonSample (densLaw d.f) n]/
        unitMass d.f d.g n (d.u n) = SignType.sign (d.g (d.u n)) *
      √(winMass d.f n (d.u n) (d.v n)/unitMass d.f d.g n (d.u n)) *
        ∫ w, d.count n w * d.size n w ∂poissonSample (densLaw d.f) n := by
  have hP := d.smooth.prob
  have hN0 := d.smooth.unitMass_pos hn (d.seq.mem_left n)
  set μ := densLaw d.f
  set P := poissonSample μ n
  set S := Ico (d.u n) (d.v n)
  set m := winMass d.f n (d.u n) (d.v n)
  set N0 := unitMass d.f d.g n (d.u n)
  set W := d.win d.f n (d.u n) (d.v n)
  have mW := four_two (d.isWin.four (μ := μ) (n := n) d.smooth.cont hn (d.seq.lt n))
  have mc {A : Set ℝ} (hA : MeasurableSet A) : MemLp (cen μ n A) 2 P := four_two
    ((memLp_four_iff (cen_meas hA).aestronglyMeasurable).mpr (cen_moments hA).1)
  have hS : MeasurableSet S := measurableSet_Ico
  have e1 : (fun w : Batch => (w.1:ℝ)) = fun w => (cen μ n S + cen μ n Sᶜ) w + n := by
    funext w
    have h1 := size_cen (μ := μ) (n := n) w
    have h2 := countIn_union (disjoint_compl_right (a := S)) w
    rw [union_compl_self] at h2
    have h3 := probReal_add_probReal_compl (μ := μ) hS
    simp only [Pi.add_apply, cen] at h1 ⊢
    rw [h2] at h1
    push_cast at h1
    rw [probReal_univ] at h1
    have h4 : n*μ.real S + n*μ.real Sᶜ = n := by rw [← mul_add, h3, mul_one]
    linarith
  have hind : IndepFun W (cen μ n Sᶜ) P := by
    refine (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (field_indep μ n disjoint_compl_right) (cen_field hS.compl).comap_le) ?_)
    exact (d.isWin.measurable d.smooth.cont hn (d.seq.lt n)).comap_le
  have e2 : cov[W, fun w => (w.1:ℝ); P] = ∫ w, W w * cen μ n S w ∂P := by
    rw [e1, covariance_add_const_right (((mc hS).add (mc hS.compl)).integrable one_le_two),
      covariance_add_right mW (mc hS) (mc hS.compl), hind.covariance_eq_zero mW (mc hS.compl),
      add_zero, covariance_eq_sub mW (mc hS), (cen_moments hS).2.1, mul_zero, sub_zero]
    rfl
  have e3 (w) : W w * cen μ n S w =
      √N0*√m*SignType.sign (d.g (d.u n))*(d.count n w * d.size n w) := by
    have h1 : √N0 ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
    have h2 : √m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    have h3 := d.smooth.sign_sq (d.seq.mem_left n)
    rw [d.size_eq, WinCase.count]
    change _ = √N0*√m*SignType.sign (d.g (d.u n)) *
      (W w/√N0*(SignType.sign (d.g (d.u n))*cen μ n S w/√m))
    field_simp
    rw [h3, mul_one]
  rw [e2]
  simp only [e3]
  rw [integral_const_mul, Real.sqrt_div' _ hN0.le]
  have h4 := Real.sq_sqrt hN0.le
  have h1 : √N0 ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
  rw [div_eq_iff hN0.ne']
  nth_rewrite 3 [← h4]
  field_simp

/-- **Proposition 12, the limits in a window**, from `WindowNear`. -/
theorem window_var_of (hN : WindowNear) {L : ℝ} (hL : 0 < L) : ∃ V : ℝ, ∀ (f g : ℝ → ℝ),
    Smooth f g → ∀ u v : ℕ → ℝ, WinSeq f g L u v → ∀ win, IsWin win →
    Tendsto (fun n : ℕ => Var[win f n (u n) (v n); poissonSample (densLaw f) n]/
      unitMass f g n (u n)) atTop (𝓝 V) ∧
    Tendsto (fun n : ℕ => cov[win f n (u n) (v n), fun w => (w.1:ℝ); poissonSample (densLaw f) n]/
      unitMass f g n (u n)) atTop (𝓝 0) := by
  -- the mean and the second moment
  obtain ⟨l₁, h1⟩ := common_limit (ι := WinCase L)
    (S := fun d n => ∫ w, d.count n w ∂poissonSample (densLaw d.f) n) fun d d' ϑ hϑ => by
      obtain ⟨c, a1, a2, -⟩ := pair_near hN hL (H := fun x _ => x) measurable_fst
        (G := fun _ x => x) (ρ := fun _ _ => 1) (K := fun _ => 1) (R := fun _ => 1)
        (fun _ => continuous_id) (fun _ => continuous_const) (fun _ _ => zero_le_one)
        (fun _ _ s _ t _ => by rw [one_mul]) (fun _ _ _ => by simp)
        (fun M hM x z hx => by rw [mul_one]; exact cut_one hM hx z) d d' hϑ
      exact ⟨c, a1, a2⟩
  obtain ⟨l₂, h2⟩ := common_limit (ι := WinCase L)
    (S := fun d n => ∫ w, d.count n w ^ 2 ∂poissonSample (densLaw d.f) n) fun d d' ϑ hϑ => by
      obtain ⟨c, a1, a2, -⟩ := pair_near hN hL (H := fun x _ => x^2) (measurable_fst.pow_const 2)
        (G := fun _ x => x^2) (ρ := fun _ _ => 1) (K := fun M => 2*M) (R := fun _ => 1)
        (fun _ => continuous_pow 2) (fun _ => continuous_const) (fun M hM => by linarith)
        (fun M hM s hs t ht => by
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith [hs.1, ht.1])]
          exact mul_le_mul_of_nonneg_right (by linarith [hs.2, ht.2]) (abs_nonneg _))
        (fun _ _ _ => by simp)
        (fun M hM x z hx => by rw [mul_one]; exact cut_two hM hx z) d d' hϑ
      exact ⟨c, a1, a2⟩
  refine ⟨l₂ - l₁^2, fun f g h u v hs win hw => ?_⟩
  let d : WinCase L := ⟨f, g, u, v, win, h, hs, hw⟩
  have hP : IsProbabilityMeasure (densLaw f) := h.prob
  obtain ⟨C, -, hC⟩ := d.count_four hL
  constructor
  · refine ((h2 d).sub ((h1 d).pow 2)).congr' ?_
    filter_upwards [hC, eventually_gt_atTop 0] with n hC hn
    have hN0 := h.unitMass_pos hn (hs.mem_left n)
    have e1 : Var[d.count n; poissonSample (densLaw f) n] =
        Var[win f n (u n) (v n); poissonSample (densLaw f) n]/unitMass f g n (u n) := by
      have e2 : d.count n = fun w => (√(unitMass f g n (u n)))⁻¹ * win f n (u n) (v n) w := by
        funext w; rw [WinCase.count, div_eq_inv_mul]
      rw [e2, variance_const_mul, inv_pow, Real.sq_sqrt hN0.le, inv_mul_eq_div]
    rw [← e1, variance_eq_sub (four_two hC.1)]
    rfl
  · -- the covariance
    have h3 : Tendsto (fun n : ℕ => ∫ w, d.count n w * d.size n w ∂poissonSample (densLaw f) n)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨c, a1, -, a3⟩ := pair_near hN hL (H := fun x z => x*z) measurable_mul
        (G := fun _ x => x) (ρ := cutAt) (K := fun _ => 1) (R := fun M => M)
        (fun _ => continuous_id) cutAt_cont (fun _ _ => zero_le_one)
        (fun _ _ s _ t _ => by rw [one_mul]) (fun M hM => cutAt_le (by linarith))
        (fun M hM x z hx => cut_mul hM hx z) d d (half_pos hε)
      rw [a3 (fun _ _ => rfl) fun M hM => cutAt_neg (by linarith)] at a1
      filter_upwards [a1] with n a1
      rw [Real.dist_eq]
      exact a1.trans_lt (by linarith)
    have h4 := (hs.mass_ratio h).sqrt.mul h3.abs
    rw [abs_zero, mul_zero] at h4
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [eventually_gt_atTop 0, (hs.mass_top h hL).eventually_gt_atTop 0] with n hn hm
    have e1 := d.cov_eq hn hm
    have hsg : |((SignType.sign (g (u n)) : ℝ))| = 1 := by
      have := h.sign_sq (hs.mem_left n)
      rwa [← sq_abs, pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero] at this
    change ‖cov[d.win d.f n (d.u n) (d.v n), fun w => (w.1:ℝ); poissonSample (densLaw d.f) n]/
      unitMass d.f d.g n (d.u n)‖ ≤ _
    rw [e1, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    change |((SignType.sign (g (u n)) : ℝ))| * _ * _ ≤ _
    rw [hsg, one_mul]
    rfl

/-- **The limit of the variance of the number of bins**, from `WindowNear`. -/
theorem count_clt_near (hN : WindowNear) : ∃ v : ℝ≥0, 0 < v ∧ ∀ f, Sloped f → ContDiff ℝ 1 f →
    ∀ count, IsExtreme count →
      Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 v) := by
  have h (L : ℝ) : ∃ V : ℝ, 0 < L → ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ,
      WinSeq f g L u v → ∀ win, IsWin win →
      Tendsto (fun n : ℕ => Var[win f n (u n) (v n); poissonSample (densLaw f) n]/
        unitMass f g n (u n)) atTop (𝓝 V) ∧
      Tendsto (fun n : ℕ => cov[win f n (u n) (v n), fun w => (w.1:ℝ);
        poissonSample (densLaw f) n]/unitMass f g n (u n)) atTop (𝓝 0) := by
    by_cases hL : 0 < L
    · obtain ⟨V, hV⟩ := window_var_of hN hL
      exact ⟨V, fun _ => hV⟩
    · exact ⟨0, fun h => absurd h hL⟩
  choose V hV using h
  exact count_clt_of (V := V) hV

end OracleCount.CLT
