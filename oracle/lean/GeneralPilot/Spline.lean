module

public import GeneralPilot.Main
public import GeneralPilot.CV

/-! # A fully data-driven histogram on [0,1]

The candidates are the projections of the sample onto continuous linear splines with
1, 2, 4, …, 2^{top n} equal cells, where 2^{top n} is the largest power of two that is at most
n^{1/3} (for n ≥ 1). Cross-validation on the same sample selects one of them, and the histogram is fitted to
it. Every candidate is a spline on the finest grid, so no projection is needed at the end. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

/-- The finest dyadic level: 2^{top n} is the largest power of two that is at most n^{1/3},
for n ≥ 1. -/
def top (n : ℕ) : ℕ := Nat.log 2 ⌊(n:ℝ)^(1/3:ℝ)⌋₊

/-- Kernels of the candidates: projections onto linear splines with 1, 2, 4, …, 2^{top n} cells. -/
def cand (n : ℕ) (j : Fin (top n + 1)) : ℝ → ℝ → ℝ := hatKernel (2^(j:ℕ))

/-- The estimate selected by s, written as a spline on the finest grid. On [0,1] it is the
selected estimate itself (`cvSpline_eq`). -/
def cvSpline (n : ℕ) (s : (Fin n → ℝ) → Fin (top n + 1)) (X : Fin n → ℝ) : ℝ → ℝ :=
  nodal (2^top n) (linPilot (cand n (s X)) X)

theorem top_le {n : ℕ} (hn : 1 ≤ n) : ((2^top n : ℕ):ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by
  have h1 : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have h2 : ⌊(n:ℝ)^(1/3:ℝ)⌋₊ ≠ 0 := (Nat.floor_pos.mpr h1).ne'
  exact (Nat.cast_le.mpr (Nat.pow_log_le_self 2 h2)).trans (Nat.floor_le (by positivity))

theorem lt_top (n : ℕ) : (n:ℝ)^(1/3:ℝ) < 2 * ((2^top n : ℕ):ℝ) := by
  have h1 : ⌊(n:ℝ)^(1/3:ℝ)⌋₊ + 1 ≤ 2^(top n + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : ((⌊(n:ℝ)^(1/3:ℝ)⌋₊ + 1 : ℕ):ℝ) ≤ ((2^(top n + 1) : ℕ):ℝ) := Nat.cast_le.mpr h1
  have h3 := Nat.lt_floor_add_one ((n:ℝ)^(1/3:ℝ))
  push_cast at h2 ⊢
  rw [pow_succ] at h2
  linarith

theorem top_range : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^(1/3:ℝ)/2 ≤ (2^top n : ℕ) ∧ ((2^top n : ℕ):ℝ) ≤ 2*(n:ℝ)^(1/3:ℝ) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have := top_le hn
  exact ⟨by linarith [lt_top n], by linarith [show 0 ≤ (n:ℝ)^(1/3:ℝ) by positivity]⟩

theorem top_tendsto : Tendsto top atTop atTop := by
  have h : Tendsto (fun n : ℕ => 2^top n) atTop atTop := range_tendsto (top_range.mono fun _ h => h.1)
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [h.eventually_ge_atTop (2^b)] with n hn
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hn

theorem linPilot_hat (J : ℕ) {n : ℕ} (X : Fin n → ℝ) :
    ∃ c, linPilot (hatKernel J) X = hatSum J c := by
  refine ⟨fun i => (∑ k, hatSum J (hatInv J i) (X k)) / n, funext fun x => ?_⟩
  change (∑ k, ∑ i ∈ Finset.range (J+1), hatSum J (hatInv J i) (X k) * hat J i x) / n =
    ∑ i ∈ Finset.range (J+1), (∑ k, hatSum J (hatInv J i) (X k)) / n * hat J i x
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]; ring

/-- A spline on the grid is its own interpolant. -/
theorem nodal_hatSum {J : ℕ} (hJ : 0 < J) (c : ℕ → ℝ) : nodal J (hatSum J c) = hatSum J c := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  funext x
  unfold nodal
  conv_lhs => unfold hatSum
  conv_rhs => unfold hatSum
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  change hatSum J c (i / J) = c i
  have e : (J:ℝ) * (i / J) = i := by field_simp
  rcases Nat.lt_or_ge i J with h | h
  · rw [hatSum_cell h c (by rw [e]) (by rw [e]; linarith), e]; ring
  · obtain rfl : i = J := le_antisymm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
    rw [hatSum_cell (Nat.lt_succ_self m) c (by rw [e]; push_cast; linarith)
      (by rw [e]; push_cast; linarith), e]
    push_cast; ring

/-- On [0,1] the pilot is exactly the selected estimate. -/
theorem cvSpline_eq (n : ℕ) (s : (Fin n → ℝ) → Fin (top n + 1)) (X : Fin n → ℝ) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : cvSpline n s X x = linPilot (cand n (s X)) X x := by
  obtain ⟨c, hc⟩ := linPilot_hat (2^((s X):ℕ)) X
  have hle : ((s X):ℕ) ≤ top n := Nat.lt_succ_iff.mp (s X).2
  obtain ⟨c', hc'⟩ := hatSum_refine (J := 2^((s X):ℕ)) (m := 2^(top n - (s X))) (by positivity)
    (by positivity) c
  rw [← pow_add, Nat.sub_add_cancel hle] at hc'
  have h0 : (0:ℝ) < (2^top n : ℕ) := by positivity
  have h1 : cvSpline n s X = nodal (2^top n) (hatSum (2^top n) c') := by
    funext y
    change ∑ i ∈ Finset.range (2^top n + 1), _ = ∑ i ∈ Finset.range (2^top n + 1), _
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : (i:ℝ) ≤ (2^top n : ℕ) :=
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    change linPilot (hatKernel _) X _ * _ = _
    rw [hc, hc' _ ⟨by positivity, (div_le_one h0).mpr hi'⟩]
  rw [h1, nodal_hatSum (by positivity), ← hc' x hx, ← hc]; rfl

theorem cvSpline_sqDist (f : ℝ → ℝ) (n : ℕ) (s : (Fin n → ℝ) → Fin (top n + 1))
    (X : Fin n → ℝ) : sqDist (cvSpline n s X) f = sqDist (linPilot (cand n (s X)) X) f := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [cvSpline_eq n s X hx]

/-- A statistic that is measurable for each fixed index stays measurable at a selected one. -/
theorem measurable_select {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {s : Ω → ι}
    (hs : ∀ j, MeasurableSet {X | s X = j}) {φ : ι → Ω → ℝ} (hφ : ∀ j, Measurable (φ j)) :
    Measurable fun X => φ (s X) X := by
  intro t ht
  have e : (fun X => φ (s X) X) ⁻¹' t = ⋃ j, {X | s X = j} ∩ φ j ⁻¹' t := by
    ext X
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨s X, rfl, h⟩, fun ⟨j, hj, h⟩ => by rwa [hj]⟩
  rw [e]
  exact MeasurableSet.iUnion fun j => (hs j).inter (hφ j ht)

theorem measurable_linPilot_hat (J n : ℕ) (y : ℝ) :
    Measurable fun X : Fin n → ℝ => linPilot (hatKernel J) X y := by
  unfold linPilot
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  exact ((hatKernel_cont J).comp (Continuous.prodMk_right y)).measurable.comp
    (measurable_pi_apply i)

theorem cvSpline_coef {n : ℕ} {s : (Fin n → ℝ) → Fin (top n + 1)}
    (hs : ∀ j, MeasurableSet {X | s X = j}) (y : ℝ) :
    Measurable fun X => linPilot (cand n (s X)) X y :=
  measurable_select hs (φ := fun j X => linPilot (cand n j) X y)
    fun j => measurable_linPilot_hat (2^(j:ℕ)) n y

/-- The risk of a fixed candidate. -/
theorem cand_risk {f : ℝ → ℝ} (h : H1Density f) {n J : ℕ} (hn : 1 ≤ n) (hJ : 0 < J) :
    ∫ X, sqDist (linPilot (hatKernel J) X) f ∂sampleLaw f n ≤
      sqDist (nodal J f) f + 4 * J / n := by
  refine (linPilot_risk_le h (hatKernel_good' hJ) hn).2.trans (add_le_add ?_ le_rfl)
  have h1 := hatProj_sqDist_le hJ (h1_memLp h) (h1_memLp h) (fun i => f (i / J))
  have h2 : sqDist f f = 0 := by simp [sqDist]
  rw [h2, zero_add] at h1
  exact h1

/-- **The cross-validated spline satisfies (R)** for every density in H¹[0,1]. Any measurable
minimizer of the score is allowed. -/
theorem cvSpline_risk {f : ℝ → ℝ} (h : H1Density f)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)} (hs : ∀ n j, MeasurableSet {X | s n X = j})
    (hmin : ∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X) :
    PilotRisk f fun n => cvSpline n (s n) := by
  obtain ⟨C, hC, hcv⟩ := cv_risk h 1 4
  have hgood {n : ℕ} (hn : 1 ≤ n) (j) : GoodKernel 1 (4*n) (cand n j) := by
    have h1 := hatKernel_good' (J := 2^(j:ℕ)) (by positivity)
    refine ⟨h1.meas, h1.op, h1.adj, h1.col_memLp, fun t ht => (h1.col t ht).trans ?_⟩
    have h2 : ((2^(j:ℕ) : ℕ):ℝ) ≤ (2^top n : ℕ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp j.2))
    have h3 : (n:ℝ)^(1/3:ℝ) ≤ n := by
      calc _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
        _ = n := Real.rpow_one _
    linarith [top_le hn]
  refine ⟨fun n => l2Pilot_hatSum fun _ => cvSpline_coef (hs n) _, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    simp_rw [cvSpline_sqDist]
    exact (hcv n hn (cand n) (hgood (by omega)) (s n) (hs n) (hmin n)).1
  · have hnn (n : ℕ) : 0 ≤ (n:ℝ)^(2/3:ℝ) *
        ∫ X, sqDist (cvSpline n (s n) X) f ∂sampleLaw f n :=
      mul_nonneg (by positivity) (integral_nonneg fun X => sqDist_nonneg _ _)
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hnn n),
      fun ε hε => ?_⟩
    -- the comparison candidate has 2^{top n - a} cells, with a fixed
    obtain ⟨a, ha⟩ : ∃ a : ℕ, 16 / (2:ℝ)^a < ε / 3 := by
      obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (48/ε) (one_lt_two (α := ℝ))
      refine ⟨a, ?_⟩
      rw [div_lt_iff₀ (by positivity)] at ha ⊢
      linarith
    have hJ : Tendsto (fun n : ℕ => 2^(top n - a)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2)).comp
        ((tendsto_sub_atTop_nat a).comp top_tendsto)
    have hb := ((nodal_error h.ac h.sq).comp hJ).const_mul (16 * ((2:ℝ)^a)^2)
    have hl : Tendsto (fun n : ℕ => C * (((top n:ℕ):ℝ) + 1) / (2:ℝ)^top n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (m:ℝ)^1 / (2:ℝ)^m) atTop (𝓝 0) :=
        tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
      have h2 : Tendsto (fun m : ℕ => 1 / (2:ℝ)^m) atTop (𝓝 0) := by
        simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
      have h3 := (((h1.add h2).const_mul C)).comp top_tendsto
      simp only [add_zero, mul_zero] at h3
      refine h3.congr fun n => ?_
      simp only [Function.comp_apply, pow_one]; ring
    simp only [mul_zero] at hb
    filter_upwards [eventually_ge_atTop 2, top_tendsto.eventually_ge_atTop a,
      hb.eventually (gt_mem_nhds (show 0 < ε/3 by positivity)),
      hl.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with n hn hna hb hl
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hk := (hcv n hn (cand n) (hgood (by omega)) (s n) (hs n) (hmin n)).2
      ⟨top n - a, by omega⟩
    rw [Fintype.card_fin] at hk
    simp_rw [cvSpline_sqDist]
    have hr := cand_risk h (n := n) (J := 2^(top n - a)) (by omega) (by positivity)
    have hT1 := top_le (n := n) (by omega)
    have hT2 := lt_top n
    have hT3 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    have hT4 : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    have hJa : ((2^top n : ℕ):ℝ) = (2:ℝ)^a * ((2^(top n - a) : ℕ):ℝ) := by
      push_cast; rw [← pow_add, Nat.add_sub_cancel' hna]
    simp only [Function.comp_apply] at hb
    have hz := sqDist_nonneg (nodal (2^(top n - a)) f) f
    set T := (n:ℝ)^(1/3:ℝ)
    have hT : 0 < T := lt_of_lt_of_le (by positivity) hT1
    set Q := ((2^(top n - a) : ℕ):ℝ)
    have hQ : 0 < Q := by positivity
    set z := sqDist (nodal (2^(top n - a)) f) f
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
    have h3 : T^2 * (C * ((top n + 1 : ℕ):ℝ) / n) ≤ C * (((top n:ℕ):ℝ) + 1) / (2:ℝ)^top n := by
      have e : T^2 * (C * ((top n + 1 : ℕ):ℝ) / n) = C * (((top n:ℕ):ℝ) + 1) / T := by
        rw [hT4]; push_cast; field_simp
      rw [e]
      push_cast at hT1
      gcongr
    rw [hT3]
    have h4 : T^2 * ∫ X, sqDist (linPilot (cand n (s n X)) X) f ∂sampleLaw f n ≤
        T^2 * (4 * z) + T^2 * (4 * (4 * Q / n)) + T^2 * (C * ((top n + 1 : ℕ):ℝ) / n) := by
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left (hk.trans ?_) (by positivity)
      have : ∫ X, sqDist (linPilot (cand n ⟨top n - a, by omega⟩) X) f ∂sampleLaw f n ≤
        z + 4 * Q / n := hr
      linarith
    linarith

/-- **A fully data-driven histogram.** Let f be any density in H¹[0,1]. Estimate f by linear
spline projections of the sample on 1, 2, 4, …, 2^{top n} cells, select one by
cross-validation on the same sample, and fit the histogram to it, again on the same sample. All
conclusions of `FitsWell` hold, with every hypothesis proved. -/
theorem cvSpline_fitsWell {f : ℝ → ℝ} (h : H1Density f)
    {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)} (hs : ∀ n j, MeasurableSet {X | s n X = j})
    (hmin : ∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X) {τ : ℕ → ℝ}
    (h0 : ∀ n, 0 < τ n) (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    FitsWell f (fun n => cvSpline n (s n)) τ :=
  have hr := cvSpline_risk h hs hmin
  fitsWell h hr (slopeClose_of_spline h top_range (fun n _ => cvSpline_coef (hs n) _) hr)
    (fun _ _ => hatSum_cont _ _) h0 hτ

/-- **The rule exists, with tolerance n^{-3}, and does not depend on f.** The number of cells is
a measurable function of the sample, and the histogram is chosen among countably many partitions
with measurable level sets. All expectations below are of integrable functions for large n. -/
theorem data_driven_histogram :
    ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ n j, MeasurableSet {X | s n X = j}) ∧ (∀ n, CountableRule (B n)) ∧
      (∀ n, Measurable fun X => (occupied X (B n X) : ℝ)) ∧
      (∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X) ∧
      (∀ n, 1 ≤ n → ∀ X, PilotNear (cvSpline n (s n) X) X (B n X) ((n:ℝ)^(-3:ℝ))) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        FitsWell f (fun n => cvSpline n (s n)) (fun n => (max n 1 : ℝ)^(-3:ℝ)) ∧
        (∀ n, Measurable fun X => histLoss f X (B n X)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ X, (histLoss f X (B n X) - oracleLoss f X) ∂sampleLaw f n) atTop (𝓝 0) ∧
        (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) ∧
          Integrable (oracleLoss f) (sampleLaw f n)) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          Integrable (fun X => (occupied X (B n X) : ℝ)) (sampleLaw f n) ∧
          (∫ X, (occupied X (B n X) : ℝ) ∂sampleLaw f n) ≤ C * (n:ℝ)^(2/3:ℝ) := by
  choose s hs hmin using fun n : ℕ => exists_cv_index (K := cand n)
    (fun j => (hatKernel_cont (2^(j:ℕ))).measurable) n
  let τ (n : ℕ) : ℝ := (max n 1 : ℝ)^(-3:ℝ)
  have h0 (n) : 0 < τ n := by positivity
  have hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-(7/3):ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    simp only [τ, max_eq_left hn']
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hl2 (n) : L2Pilot (cvSpline n (s n)) := l2Pilot_hatSum fun _ => cvSpline_coef (hs n) _
  choose B hB hR hBl hBh hBo using fun n =>
    exists_rule (hl2 n) (fun _ => hatSum_cont _ _) (h0 n)
  refine ⟨s, B, hs, hR, hBo, hmin, fun n hn X => ?_, fun f h => ?_⟩
  · have := hB n X
    simpa only [τ, max_eq_left (show (1:ℝ) ≤ n by exact_mod_cast hn)] using this
  · have hF := cvSpline_fitsWell h hs hmin h0 hτ
    refine ⟨hF, fun n => hBh n f h, (hF.excess B (fun n => ae_of_all _ (hB n))
      fun n => (hBh n f h).aestronglyMeasurable).2, ?_, ?_⟩
    · obtain ⟨C, -, hC⟩ := oracle_risk h
      filter_upwards [(hF.excess B (fun n => ae_of_all _ (hB n))
        fun n => (hBh n f h).aestronglyMeasurable).1, eventually_ge_atTop 1] with n h1 hn
      exact ⟨h1, (hC n hn).1⟩
    obtain ⟨C, hC, hc⟩ := hF.count
    refine ⟨C, hC, hc.mono fun n ⟨V, hVi, hVe, hV⟩ => ⟨hVi.mono' (hBo n).aestronglyMeasurable (by
      filter_upwards [hV] with X hX
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact hX _ (hB n X)), (integral_mono_of_nonneg
      (ae_of_all _ fun X => Nat.cast_nonneg _) hVi ?_).trans hVe⟩⟩
    filter_upwards [hV] with X hX
    exact hX _ (hB n X)

end OracleCount.GeneralPilot
