module

public import SplineSure.Window
public import GeneralPilot.Spline
import Mathlib.Tactic

/-! # The cross-validated spline is close to f almost surely

The windows [2^m, 2^(m+1)] have failure probabilities of order m 2^(-m/3), which are summable. So
almost surely all scores and losses are close to the risks for large n, and the selected spline has
n^{2/3}‖ĝ - f‖² → 0. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SplineSure
open AlmostSure GeneralPilot

variable {f : ℝ → ℝ}

/-- The risk of the projection estimate on J cells. -/
def hatRisk (f : ℝ → ℝ) (J n : ℕ) : ℝ := genRisk unitVol (densLaw f) (ext f) (hatKernel J) n

/-- Score and loss of the estimate on J cells are within a quarter of the risk plus η. -/
def CloseTo (f : ℝ → ℝ) (J : ℕ) (η : ℝ) (n : ℕ) (X : Fin n → ℝ) : Prop :=
  |shiftScore f (hatKernel J) X - hatRisk f J n| ≤ (hatRisk f J n + η)/4 ∧
    |sqDist (linPilot (hatKernel J) X) f - hatRisk f J n| ≤ (hatRisk f J n + η)/4

theorem hatRisk_nonneg (h : H1Density f) (J n : ℕ) : 0 ≤ hatRisk f J n :=
  have := unitVol_isProb
  have := h.prob
  KerData.genRisk_nonneg n

theorem hatRisk_le (h : H1Density f) {J n : ℕ} (hJ : 0 < J) (hn : 1 ≤ n) :
    hatRisk f J n ≤ sqDist (nodal J f) f + 4 * J / n := by
  have hK := hatKernel_good' hJ
  rw [hatRisk, genRisk_eq hK h, ← (linPilot_risk h hK (by omega)).2]
  exact cand_risk h hn hJ

theorem cube_root (m : ℕ) : (((2^m : ℕ):ℝ)^(1/3:ℝ))^3 = ((2^m : ℕ):ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-- The cube root changes by at most a factor two in a window. -/
theorem root_le_log {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)^(1/3:ℝ) ≤ 2 * ((2^Nat.log 2 n : ℕ):ℝ)^(1/3:ℝ) := by
  have h1 : (n:ℝ) ≤ 8 * ((2^Nat.log 2 n : ℕ):ℝ) := by
    have : (n:ℝ) < ((2^(Nat.log 2 n+1) : ℕ):ℝ) :=
      Nat.cast_lt.mpr (Nat.lt_pow_succ_log_self (by norm_num) n)
    rw [pow_succ] at this; push_cast at this ⊢
    linarith [show (0:ℝ) < 2^Nat.log 2 n by positivity]
  calc (n:ℝ)^(1/3:ℝ) ≤ (8 * ((2^Nat.log 2 n : ℕ):ℝ))^(1/3:ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), show (8:ℝ) = 2^(3:ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num

/-- The estimate for one window and one number of cells, with a constant that depends on f, ε. -/
theorem window_prob (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m J : ℕ, 1 ≤ m →
    0 < J → (J:ℝ) ≤ 2 * ((2^m : ℕ):ℝ)^(1/3:ℝ) → ∃ A : Set (ℕ → ℝ),
      (seqLaw f).real A ≤ C / ((2^m : ℕ):ℝ)^(1/3:ℝ) ∧ ∀ᵐ ω ∂seqLaw f, ω ∉ A →
        ∀ n, 2^m ≤ n → n ≤ 2*2^m → CloseTo f J (ε / (((2^m : ℕ):ℝ)^(1/3:ℝ))^2) n (first n ω) := by
  have := unitVol_isProb
  have := h.prob
  obtain ⟨F, hF⟩ := density_bound h
  set G := ∫ x, ext f x ^ 2 ∂unitVol
  have hG : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hF0 : 0 ≤ F := (h.dens.nonneg 0).trans (hF 0)
  refine ⟨6400*F/ε + 25600*(16+2*G)/ε^2 + 819200*F/ε^2, by positivity, fun m J hm hJ hJt => ?_⟩
  set t := ((2^m : ℕ):ℝ)^(1/3:ℝ)
  have ht3 : t^3 = ((2^m : ℕ):ℝ) := cube_root m
  have ht : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast Nat.one_le_two_pow) (by norm_num)
  have ht0 : 0 < t := by linarith
  have hK := hatKernel_good' hJ
  have hd := hK.data h hF
  have hN : 2 ≤ 2^m := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hm
  obtain ⟨A, hA, hc⟩ := window hd hN (η := ε/t^2) (by positivity)
  refine ⟨A, hA.trans ?_, ?_⟩
  · rw [← ht3]
    have hD : 4*(J:ℝ) ≤ 8*t := by linarith
    have hJ0 : (0:ℝ) ≤ 4*J := by positivity
    have e1 : 6400*F/(t^3*(ε/t^2)) = 6400*F/ε/t := by field_simp
    have e2 : 3200*((2*(4*(J:ℝ))+2*G)*(4*J))/((t^3)^3*(ε/t^2)^2) ≤ 25600*(16+2*G)/ε^2/t := by
      have h1 : (2*(4*(J:ℝ))+2*G)*(4*J) ≤ ((16+2*G)*t)*(8*t) := by
        refine mul_le_mul ?_ hD hJ0 (by positivity)
        nlinarith
      calc _ ≤ 3200*(((16+2*G)*t)*(8*t))/((t^3)^3*(ε/t^2)^2) := by gcongr
        _ = 25600*(16+2*G)/ε^2/t * (1/t^2) := by field_simp; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).mpr (one_le_pow₀ ht))
    have e3 : 102400*(F*(4*(J:ℝ)))/((t^3)^2*(ε/t^2)^2) ≤ 819200*F/ε^2/t := by
      calc _ ≤ 102400*(F*(8*t))/((t^3)^2*(ε/t^2)^2) := by gcongr
        _ = _ := by field_simp; ring
    rw [e1, add_div, add_div]
    exact add_le_add (add_le_add le_rfl e2) e3
  · filter_upwards [hc, seq_ae (p := fun n X => shiftScore f (hatKernel J) X =
      genScore unitVol (densLaw f) (ext f) (hatKernel J) X) fun n => shiftScore_ae h hK]
      with ω h1 h2 hω n hn1 hn2
    have h3 := h1 hω n hn1 hn2
    rwa [← h2 n, ← sqDist_loss] at h3

/-- **All candidates at once**, along almost every sequence. -/
theorem close_ae (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∀ᵐ ω ∂seqLaw f, ∀ᶠ n : ℕ in atTop,
    ∀ j ≤ top n, CloseTo f (2^j) (ε / (((2^Nat.log 2 n : ℕ):ℝ)^(1/3:ℝ))^2) n (first n ω) := by
  classical
  have := h.prob
  obtain ⟨C, hC, H⟩ := window_prob h hε
  let t (m : ℕ) : ℝ := ((2^m : ℕ):ℝ)^(1/3:ℝ)
  have hA (m j : ℕ) : ∃ A : Set (ℕ → ℝ), (seqLaw f).real A ≤ C / t m ∧
      ∀ᵐ ω ∂seqLaw f, ω ∉ A → 1 ≤ m → ((2^j : ℕ):ℝ) ≤ 2 * t m → ∀ n, 2^m ≤ n → n ≤ 2*2^m →
        CloseTo f (2^j) (ε / (t m)^2) n (first n ω) := by
    by_cases hmj : 1 ≤ m ∧ ((2^j : ℕ):ℝ) ≤ 2 * t m
    · obtain ⟨A, h1, h2⟩ := H m (2^j) hmj.1 (by positivity) hmj.2
      exact ⟨A, h1, h2.mono fun ω h3 h4 _ _ => h3 h4⟩
    · exact ⟨∅, by simp only [measureReal_empty]; positivity,
        ae_of_all _ fun ω _ h1 h2 => absurd ⟨h1, h2⟩ hmj⟩
  choose A hA1 hA2 using hA
  let S (m : ℕ) : Set (ℕ → ℝ) := ⋃ j ∈ Finset.range (m+2), A m j
  have hS (m : ℕ) : (seqLaw f).real (S m) ≤ ((m:ℝ)+2) * (C / t m) := by
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun j _ => hA1 m j).trans ?_)
    simp
  have hsum : Summable fun m : ℕ => ((m:ℝ)+2) * (C / t m) := by
    set r : ℝ := (2:ℝ)^(-(1/3):ℝ)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    have hr (m : ℕ) : 1 / t m = r^m := by
      simp only [t, r]
      push_cast
      rw [one_div, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
      (r := r) (by rwa [Real.norm_of_nonneg hr0])
    have h2 := (h1.add ((summable_geometric_of_lt_one hr0 hr1).mul_left 2)).mul_left C
    refine h2.congr fun m => ?_
    rw [← hr]; ring
  have hfin : ∑' m, seqLaw f (S m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' m : ℕ, ENNReal.ofReal (((m:ℝ)+2) * (C / t m))) ?_
      (tsum_le_tsum fun m => ?_)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum]
      exact ENNReal.ofReal_ne_top
    · rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (hS m)
  filter_upwards [ae_eventually_notMem hfin, ae_all_iff.mpr fun m => ae_all_iff.mpr (hA2 m)]
    with ω h1 h2
  have hlog : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (2^b)] with n hn
    exact Nat.le_log_of_pow_le (by norm_num) hn
  filter_upwards [hlog.eventually h1, hlog.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with n k1 k2 hn j hj
  set m := Nat.log 2 n
  have k3 : 2^m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have k4 : n < 2^(m+1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have k5 : ((2^j : ℕ):ℝ) ≤ (n:ℝ)^(1/3:ℝ) :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) hj)).trans (top_le hn)
  have k6 : (n:ℝ)^(1/3:ℝ) ≤ 2 * t m := root_le_log hn
  have k7 : j < m+2 := by
    have h3 : ((2^j : ℕ):ℝ) < ((2^(m+1) : ℕ):ℝ) := by
      refine k5.trans_lt (lt_of_le_of_lt ?_ (Nat.cast_lt.mpr k4))
      calc (n:ℝ)^(1/3:ℝ) ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = n := Real.rpow_one _
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (Nat.cast_lt.mp h3)
    omega
  refine h2 m j (fun h3 => k1 ?_) k2 (k5.trans k6) n k3 (by rw [pow_succ] at k4; omega)
  exact mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr k7)) h3

/-- For one sequence: if all candidates are close, the selected spline has a small loss. -/
theorem select_le (h : H1Density f) {n : ℕ} {X : Fin n → ℝ}
    {s : (Fin n → ℝ) → Fin (top n + 1)} {η : ℝ}
    (hη : 0 ≤ η) (hc : ∀ j ≤ top n, CloseTo f (2^j) η n X)
    (hmin : ∀ j, cvScore (cand n (s X)) X ≤ cvScore (cand n j) X) {k : ℕ} (hk : k ≤ top n) :
    sqDist (cvSpline n s X) f ≤ 4 * hatRisk f (2^k) n + 2 * η := by
  have hj (j : Fin (top n + 1)) := hc j (Nat.lt_succ_iff.mp j.2)
  have h1 := selection_bound (S := fun j => shiftScore f (cand n j) X)
    (L := fun j => sqDist (linPilot (cand n j) X) f)
    (M := fun j : Fin (top n + 1) => hatRisk f (2^(j:ℕ)) n) (η := η) (U := 0) (h := s X)
    (k := ⟨k, by omega⟩) (by simp only [shiftScore]; linarith [hmin ⟨k, by omega⟩])
    (hatRisk_nonneg h _ _) hη (fun j => by rw [add_zero]; exact (hj j).1)
    (fun j => by rw [add_zero]; exact (hj j).2)
  rw [cvSpline_sqDist]
  have h2 := hatRisk_nonneg h (2^((s X):ℕ)) n
  simp only at h1
  linarith

/-- The bound of `select_le` for the candidate with 2^{top n - a} cells, in units of n^{-2/3}. -/
theorem compare_le (h : H1Density f) {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ top n) {ε : ℝ} (hε : 0 ≤ ε) :
    (n:ℝ)^(2/3:ℝ) * (4 * hatRisk f (2^(top n - a)) n +
      2 * (ε / (((2^Nat.log 2 n : ℕ):ℝ)^(1/3:ℝ))^2)) ≤
    16 * ((2:ℝ)^a)^2 * (((2^(top n - a) : ℕ):ℝ)^2 * sqDist (nodal (2^(top n - a)) f) f) +
      16 / (2:ℝ)^a + 8 * ε := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hr := hatRisk_le h (J := 2^(top n - a)) (by positivity) hn
  have hT1 := top_le hn
  have hT2 := lt_top n
  have hT5 := root_le_log hn
  have hT3 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hT4 : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hJa : ((2^top n : ℕ):ℝ) = (2:ℝ)^a * ((2^(top n - a) : ℕ):ℝ) := by
    push_cast; rw [← pow_add, Nat.add_sub_cancel' ha]
  have hz := sqDist_nonneg (nodal (2^(top n - a)) f) f
  rw [hT3]
  set T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hT1
  set Q := ((2^(top n - a) : ℕ):ℝ)
  have hQ : 0 < Q := by positivity
  set z := sqDist (nodal (2^(top n - a)) f) f
  set t := ((2^Nat.log 2 n : ℕ):ℝ)^(1/3:ℝ)
  have ht : 0 < t := by positivity
  have h1 : T^2 * (4 * z) ≤ 16 * ((2:ℝ)^a)^2 * (Q^2 * z) := by
    have : T^2 ≤ (2 * ((2:ℝ)^a * Q))^2 := by
      refine pow_le_pow_left₀ hT.le ?_ 2
      rw [← hJa]; exact hT2.le
    nlinarith
  have h2 : T^2 * (4 * (4 * Q / n)) ≤ 16 / (2:ℝ)^a := by
    have e : T^2 * (4 * (4 * Q / n)) = 16 * Q / T := by rw [hT4]; field_simp; norm_num
    rw [e, div_le_div_iff₀ hT (by positivity)]
    rw [hJa] at hT1
    linarith
  have h3 : T^2 * (2 * (ε / t^2)) ≤ 8 * ε := by
    have : T^2 ≤ (2*t)^2 := pow_le_pow_left₀ hT.le hT5 2
    calc T^2 * (2 * (ε / t^2)) ≤ (2*t)^2 * (2 * (ε / t^2)) := by gcongr
      _ = 8 * ε := by field_simp; ring
  have h4 := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ T^2 * 4)
  nlinarith

/-- **The cross-validated spline is close almost surely**, for every minimizer of the score. The
rate n^{2/3} is the one of the oracle loss. Measurability of the rule is not needed. -/
theorem cvSpline_close_all (h : H1Density f) : ∀ᵐ ω ∂seqLaw f,
    ∀ s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1),
      (∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * sqDist (cvSpline n (s n) (first n ω)) f) atTop
        (𝓝 0) := by
  have h0 : ∀ᵐ ω ∂seqLaw f, ∀ i : ℕ, ∀ᶠ n : ℕ in atTop, ∀ j ≤ top n, CloseTo f (2^j)
      ((1/((i:ℝ)+1)) / (((2^Nat.log 2 n : ℕ):ℝ)^(1/3:ℝ))^2) n (first n ω) :=
    ae_all_iff.mpr fun i => close_ae h (by positivity)
  filter_upwards [h0] with ω hω s hmin
  have hnn (n : ℕ) : 0 ≤ (n:ℝ)^(2/3:ℝ) * sqDist (cvSpline n (s n) (first n ω)) f :=
    mul_nonneg (by positivity) (sqDist_nonneg _ _)
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hnn n),
    fun δ hδ => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 16 / (2:ℝ)^a < δ / 3 := by
    obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (48/δ) (one_lt_two (α := ℝ))
    refine ⟨a, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at ha ⊢
    linarith
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt (show 0 < δ/24 by positivity)
  have hJ : Tendsto (fun n : ℕ => 2^(top n - a)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2)).comp
      ((tendsto_sub_atTop_nat a).comp top_tendsto)
  have hb := ((nodal_error h.ac h.sq).comp hJ).const_mul (16 * ((2:ℝ)^a)^2)
  rw [mul_zero] at hb
  filter_upwards [hω i, eventually_ge_atTop 1, top_tendsto.eventually_ge_atTop a,
    hb.eventually (gt_mem_nhds (show 0 < δ/3 by positivity))] with n k1 hn hna k2
  have k3 := select_le h (by positivity) k1 (hmin n (first n ω)) (Nat.sub_le (top n) a)
  have k4 := compare_le h hn hna (ε := 1/((i:ℝ)+1)) (by positivity)
  have k5 := mul_le_mul_of_nonneg_left k3 (show 0 ≤ (n:ℝ)^(2/3:ℝ) by positivity)
  simp only [Function.comp_apply] at k2
  linarith

/-- The form of the contract. -/
theorem cvSpline_close_ae (h : H1Density f)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)} (_hs : ∀ n j, MeasurableSet {X | s n X = j})
    (hmin : ∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X) :
    ∀ᵐ ω ∂seqLaw f, Tendsto (fun n : ℕ =>
      (n:ℝ)^(2/3:ℝ) * sqDist (cvSpline n (s n) (first n ω)) f) atTop (𝓝 0) :=
  (cvSpline_close_all h).mono fun _ hω => hω s hmin

end OracleCount.SplineSure
