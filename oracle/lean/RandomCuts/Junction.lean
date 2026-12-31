import RandomCuts.Spike

/-! # The best partition of a finite interval costs strictly more than its share

Let κ(l) be the mean cost of the best partition of [0,l] in the Brownian model. A knot forced at m
has a positive price: κ(2m) ≤ 2κ(m) - c with one c > 0 for all m ≥ 1. So κ(l) ≥ C l + c, where C is
the constant of the best partition. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
open Penalised.Extreme.Fast
open AlmostSure BrownianC SharpRisk
open BrownianRange (Lin)
variable {w : ℝ → ℝ} {a b c m p r s u C : ℝ}

/-! ### Linear growth away from a point -/

theorem amp_big {a d : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hd : ∀ k, 0 < d k) (hd2 : ∀ k, d k ≤ 2^k) (hC : 0 < C) :
    wiener {W | ∃ k : ℕ, C*2^k < WienerClock.amp (a k) (d k) W} ≤ ENNReal.ofReal (2*WienerClock.moment 4/C^4) := by
  have m0 : 0 ≤ WienerClock.moment 4 := integral_nonneg fun W => by positivity
  have h (k : ℕ) : wiener {W | C*2^k < WienerClock.amp (a k) (d k) W} ≤
      ENNReal.ofReal (WienerClock.moment 4/C^4*(1/2)^k) := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := wiener) (f := fun W => WienerClock.amp (a k) (d k) W ^ 4)
      (ae_of_all _ fun W => by positivity) (WienerClock.amp_int (ha k) (hd k) 4) ((C*2^k)^4)
    rw [WienerClock.amp_avg (ha k) (hd k) 4] at h1
    have h2 : (√(d k))^4 ≤ 4^k := by
      rw [show (√(d k))^4 = ((√(d k))^2)^2 by ring, Real.sq_sqrt (hd k).le]
      calc (d k)^2 ≤ (2^k)^2 := pow_le_pow_left₀ (hd k).le (hd2 k) 2
        _ = 4^k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h3 : wiener.real {W | (C*2^k)^4 ≤ WienerClock.amp (a k) (d k) W ^ 4} ≤ WienerClock.moment 4/C^4*(1/2)^k := by
      have hp : 0 < (C*2^k)^4 := by positivity
      rw [← mul_le_mul_iff_right₀ hp]
      refine (h1.trans (mul_le_mul_of_nonneg_right h2 m0)).trans ?_
      have e : (C*2^k)^4 * (WienerClock.moment 4/C^4*(1/2)^k) = WienerClock.moment 4 * 8^k := by
        have : ((2:ℝ)^k)^4*(1/2)^k = 8^k := by
          rw [← pow_mul, mul_comm k 4, pow_mul, ← mul_pow]; norm_num
        rw [← this]; field_simp
      rw [e, mul_comm]
      gcongr; norm_num
    refine (measure_mono fun W hW => ?_).trans ((ofReal_measureReal (μ := wiener)).symm.le.trans (ENNReal.ofReal_le_ofReal h3))
    have hW' : C*2^k < WienerClock.amp (a k) (d k) W := hW
    exact pow_le_pow_left₀ (by positivity) hW'.le 4
  rw [show {W | ∃ k : ℕ, C*2^k < WienerClock.amp (a k) (d k) W} = ⋃ k : ℕ, {W | C*2^k < WienerClock.amp (a k) (d k) W} by
    ext W; simp]
  refine (measure_iUnion_le _).trans ((tsum_le_tsum h).trans ?_)
  have hs : Summable fun k : ℕ => WienerClock.moment 4/C^4*(1/2:ℝ)^k := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by rw [show ((1:ℝ)-1/2)⁻¹ = 2 by norm_num]; exact le_of_eq (by ring))

theorem scale_at (hu : 0 ≤ u) : ∃ k : ℕ, u ≤ 2^k ∧ (2:ℝ)^k ≤ 2*(1+u) := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (show 1 ≤ 1+u by linarith) one_lt_two
  exact ⟨n+1, by linarith, by rw [pow_succ]; linarith⟩

/-- With probability at least 3/4 the path moves at most linearly to the right of p. -/
theorem grow_right (hC : 0 < C) (hp : 0 ≤ p) :
    wiener {W : Path | ¬∀ s, p ≤ s → |W p - W s| ≤ 2*C*(1+(s-p))} ≤ ENNReal.ofReal (2*WienerClock.moment 4/C^4) := by
  refine (measure_mono fun W hW => ?_).trans
    (amp_big (a := fun _ => p) (d := fun k => 2^k) (fun _ => hp) (fun k => by positivity) (fun _ => le_rfl) hC)
  by_contra h
  simp only [mem_ofPred_eq, not_exists, not_lt] at h
  refine hW fun s hs => ?_
  obtain ⟨k, h1, h2⟩ := scale_at (sub_nonneg.mpr hs)
  have h3 := WienerClock.point (a := p) (d := 2^k) W (by positivity) (x := s) ⟨hs, by linarith⟩
  rw [abs_sub_comm]
  calc _ ≤ C*2^k := h3.trans (h k)
    _ ≤ C*(2*(1+(s-p))) := by gcongr
    _ = _ := by ring

theorem grow_left (hC : 0 < C) (hp : 0 < p) :
    wiener {W : Path | ¬∀ s ∈ Icc 0 p, |W p - W s| ≤ 4*C*(1+(p-s))} ≤ ENNReal.ofReal (2*WienerClock.moment 4/C^4) := by
  refine (measure_mono fun W hW => ?_).trans
    (amp_big (a := fun k => max (p-2^k) 0) (d := fun k => min (2^k) p) (fun _ => le_max_right _ _)
      (fun k => lt_min (by positivity) hp) (fun _ => min_le_left _ _) hC)
  by_contra h
  simp only [mem_ofPred_eq, not_exists, not_lt] at h
  refine hW fun s hs => ?_
  obtain ⟨k, h1, h2⟩ := scale_at (sub_nonneg.mpr hs.2)
  have e : max (p-2^k) 0 + min (2^k) p = p := by
    rcases le_total (2^k) p with h | h
    · rw [max_eq_left (by linarith), min_eq_left h]; ring
    · rw [max_eq_right (by linarith), min_eq_right h]; ring
  have hd : 0 < min ((2:ℝ)^k) p := lt_min (by positivity) hp
  have h3 := WienerClock.point (a := max (p-2^k) 0) W hd (x := s) ⟨max_le (by linarith) hs.1, by rw [e]; exact hs.2⟩
  have h4 := WienerClock.point (a := max (p-2^k) 0) W hd (x := p) ⟨max_le (by linarith [pow_pos two_pos (M₀ := ℝ) k]) hp.le, by rw [e]⟩
  have h5 := h k
  have h6 : C*2^k ≤ C*(2*(1+(p-s))) := by gcongr
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-! ### The path at m given the path away from m -/

/-- The height of the path at m over its neighbours. -/
def peak (m : ℝ) (W : Path) : ℝ := 2*W m - W (m-1) - W (m+1)

theorem peak_lin (hm : 1 ≤ m) : Lin (peak m) := by
  have e : peak m = fun W : Path => 2*W m + ((-1)*W (m-1) + (-1)*W (m+1)) := by ext W; unfold peak; ring
  rw [e]
  exact ((Lin.eval (by linarith)).mul 2).add (((Lin.eval (by linarith)).mul _).add ((Lin.eval (by linarith)).mul _))

theorem peak_cov (hm : 1 ≤ m) (hs : 0 ≤ s) (h : s ≤ m-1 ∨ m+1 ≤ s) : ∫ W : Path, W s * peak m W ∂wiener = 0 := by
  have i (t : ℝ) (ht : 0 ≤ t) : Integrable (fun W : Path => W s * W t) wiener :=
    (BrownianRange.eval_L2 hs).integrable_mul (BrownianRange.eval_L2 ht)
  have e : (fun W : Path => W s * peak m W) = fun W : Path => 2*(W s * W m) - W s * W (m-1) - W s * W (m+1) := by
    ext W; unfold peak; ring
  have i1 := (i m (by linarith)).const_mul 2
  have i2 := i (m-1) (by linarith)
  have j : Integrable (fun W : Path => 2*(W s * W m) - W s * W (m-1)) wiener := i1.sub i2
  rw [e, integral_sub j (i (m+1) (by linarith)), integral_sub i1 i2, integral_const_mul,
    BrownianRange.eval_cov hs (by linarith), BrownianRange.eval_cov hs (by linarith), BrownianRange.eval_cov hs (by linarith)]
  rcases h with h | h
  · rw [min_eq_left (by linarith), min_eq_left h, min_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right h]; ring

theorem peak_var (hm : 1 ≤ m) : ∫ W : Path, peak m W * peak m W ∂wiener = 2 := by
  have hL := (peak_lin hm).L2
  have i (t : ℝ) (ht : 0 ≤ t) : Integrable (fun W : Path => W t * peak m W) wiener :=
    (BrownianRange.eval_L2 ht).integrable_mul hL
  have e : (fun W : Path => peak m W * peak m W) = fun W : Path => 2*(W m * peak m W) - W (m-1) * peak m W - W (m+1) * peak m W := by
    ext W; simp only [peak]; ring
  have i1 := (i m (by linarith)).const_mul 2
  have j : Integrable (fun W : Path => 2*(W m * peak m W) - W (m-1) * peak m W) wiener := i1.sub (i (m-1) (by linarith))
  rw [e, integral_sub j (i (m+1) (by linarith)), integral_sub i1 (i (m-1) (by linarith)), integral_const_mul,
    peak_cov hm (by linarith) (Or.inl le_rfl), peak_cov hm (by linarith) (Or.inr le_rfl)]
  have k (t : ℝ) (ht : 0 ≤ t) : Integrable (fun W : Path => W m * W t) wiener :=
    (BrownianRange.eval_L2 (by linarith)).integrable_mul (BrownianRange.eval_L2 ht)
  have e2 : (fun W : Path => W m * peak m W) = fun W : Path => 2*(W m * W m) - W m * W (m-1) - W m * W (m+1) := by
    ext W; unfold peak; ring
  have k1 := (k m (by linarith)).const_mul 2
  have j2 : Integrable (fun W : Path => 2*(W m * W m) - W m * W (m-1)) wiener := k1.sub (k (m-1) (by linarith))
  rw [e2, integral_sub j2 (k (m+1) (by linarith)), integral_sub k1 (k (m-1) (by linarith)), integral_const_mul,
    BrownianRange.eval_cov (by linarith) (by linarith), BrownianRange.eval_cov (by linarith) (by linarith),
    BrownianRange.eval_cov (by linarith) (by linarith), min_self, min_eq_right (by linarith), min_eq_left (by linarith)]
  ring

theorem peak_law (hm : 1 ≤ m) : wiener.map (peak m) = gaussianReal 0 2 := by
  rw [(peak_lin hm).law, peak_var hm]
  rw [Real.toNNReal_ofNat]

/-- The path away from m is independent of the peak at m. -/
theorem peak_indep (hm : 1 ≤ m) (T : Set ℝ≥0) (hT : ∀ t ∈ T, (t:ℝ) ≤ m-1 ∨ m+1 ≤ t) :
    IndepFun (fun (W : Path) (t : T) => W ((t:ℝ≥0):ℝ)) (fun (W : Path) (_ : Unit) => peak m W) wiener := by
  have hB := wiener_brownian.toIsPreBrownianReal
  have cm (t : ℝ) (ht : 0 ≤ t) : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht
  have mx (t : ℝ) : Measurable fun W : Path => W t := ContinuousMap.measurable_eval t
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero (X := fun (t : T) (W : Path) => W ((t:ℝ≥0):ℝ))
    (Y := fun (_ : Unit) => peak m) ?_ (fun t => (mx _).aemeasurable) (fun _ => (peak_lin hm).meas.aemeasurable) ?_
  · apply hB.isGaussianProcess.of_isGaussianProcess
    rintro (t | _)
    · exact ⟨{(t:ℝ≥0)},
        { toFun x := x ⟨t, by simp⟩
          map_add' x y := by simp
          map_smul' c x := by simp }, by simp⟩
    · refine ⟨{m.toNNReal, (m-1).toNNReal, (m+1).toNNReal},
        { toFun x := 2*x ⟨m.toNNReal, by simp⟩ - x ⟨(m-1).toNNReal, by simp⟩ - x ⟨(m+1).toNNReal, by simp⟩
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring }, fun W => ?_⟩
      simp [peak, cm m (by linarith), cm (m-1) (by linarith), cm (m+1) (by linarith)]
  · rintro ⟨t, ht⟩ _
    have t0 : (0:ℝ) ≤ (t:ℝ) := NNReal.coe_nonneg t
    have h0 : (∫ W : Path, W (t:ℝ) ∂wiener) = 0 := BrownianRange.eval_mean t0
    change cov[fun W : Path => W (t:ℝ), peak m; wiener] = 0
    rw [covariance_eq_sub (BrownianRange.eval_L2 t0) (peak_lin hm).L2]
    simp only [Pi.mul_apply]
    rw [peak_cov hm t0 (hT t ht), h0, zero_mul, sub_zero]

end OracleCount.RandomCuts
