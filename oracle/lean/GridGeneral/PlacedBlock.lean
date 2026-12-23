module

public import GridGeneral.PlacedCost
public import GridGeneral.CellLimit

/-! # The best cost of m cells of nearly equal width

`NearWin.risk`: a window of m cells contains x, and all its cells have width (δ + o(1)) n^(-1/3).
Then the mean cost of the best chain converges to the risk of the Gaussian model with mesh δ. The
window is compared with the window of m equal cells and the same ends. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n m : ℕ} {x a d δ K : ℝ}

/-- The scale n^(1/3). -/
def cb (n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)

theorem cb_nonneg (n : ℕ) : 0 ≤ cb n := Real.rpow_nonneg n.cast_nonneg _

theorem cb_pos (hn : 0 < n) : 0 < cb n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem cb_cube (n : ℕ) : cb n ^ 3 = n := by
  rw [cb, ← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num

theorem cb_atTop : Tendsto cb atTop atTop := cbrt_tendsto

theorem cb_eventually : ∀ᶠ n in atTop, 0 < cb n := cb_atTop.eventually_gt_atTop 0

/-- A sequence tends to zero if it is eventually at most A ϑ for every small ϑ. -/
theorem tendsto_zero_of_small {u : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 → ∀ᶠ n in atTop, |u n| ≤ A * ϑ) : Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : 0 < ε / (A+1) := by positivity
  filter_upwards [h (min 1 (ε/(A+1))) (lt_min one_pos h1) (min_le_left _ _)] with n hn
  rw [Real.dist_0_eq_abs]
  have h2 : A * min 1 (ε/(A+1)) ≤ A * (ε/(A+1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA
  have h3 : A * (ε/(A+1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-! ### One bin -/

/-- The scaled bias of a bin of width about d n^(-1/3) near x. -/
theorem near_bias (hf : Continuous f) (hd : HasDerivAt f a x) {l r : ℕ → ℝ} (hd0 : 0 ≤ d)
    (hK : 0 ≤ K) (hlr : ∀ᶠ n in atTop, l n < r n)
    (hx : ∀ᶠ n in atTop, ∀ y ∈ Icc (l n) (r n), cb n * |y - x| ≤ K)
    (hw : Tendsto (fun n => cb n * (r n - l n)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (n:ℝ) * SharpRisk.bias f (l n) (r n)) atTop (𝓝 (a^2 * d^3 / 12)) := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) * SharpRisk.bias f (l n) (r n) -
      a^2 * (cb n * (r n - l n))^3 / 12) atTop (𝓝 0) := by
    refine tendsto_zero_of_small (A := (d+1) * (4*|a| * (d+1)*K + 4*K^2)) (by positivity)
      fun ϑ h0 h1 => ?_
    obtain ⟨e, he0, he1⟩ := Metric.eventually_nhds_iff.mp
      (hasDerivAt_iff_isLittleO.mp hd |>.def h0)
    filter_upwards [hlr, hx, cb_eventually, hw.eventually_lt_const (lt_add_one d),
      cb_atTop.eventually_gt_atTop (K/e)] with n b1 b2 b3 b4 b5
    have hnear : ∀ y ∈ Icc (l n) (r n), |f y - ((f x - a*x) + a*y)| ≤ ϑ * (K / cb n) := by
      intro y hy
      have c1 : |y - x| ≤ K / cb n := by rw [le_div_iff₀ b3, mul_comm]; exact b2 y hy
      have c2 := he1 (y := y) (c1.trans_lt (by
        rw [div_lt_iff₀ b3]; rwa [div_lt_iff₀' he0] at b5))
      simp only [Real.norm_eq_abs, smul_eq_mul] at c2
      rw [show f y - ((f x - a*x) + a*y) = f y - f x - (y - x)*a by ring]
      exact c2.trans (mul_le_mul_of_nonneg_left c1 h0.le)
    have h2 := mul_le_mul_of_nonneg_left (bias_near hf b1 hnear) (n.cast_nonneg (α := ℝ))
    rw [← abs_of_nonneg (n.cast_nonneg (α := ℝ)), ← abs_mul,
      abs_of_nonneg (n.cast_nonneg (α := ℝ))] at h2
    set w := cb n * (r n - l n) with hw'
    have hw0 : 0 ≤ w := mul_nonneg b3.le (sub_nonneg.2 b1.le)
    have e1 : (n:ℝ) * SharpRisk.bias f (l n) (r n) - a^2 * w^3 / 12 =
        n * (SharpRisk.bias f (l n) (r n) - a^2 * (r n - l n)^3 / 12) := by
      rw [hw', mul_pow, cb_cube]; ring
    have e2 : (n:ℝ) * ((r n - l n) * (2*|a| * (r n - l n) * (2 * (ϑ * (K / cb n))) +
        (2 * (ϑ * (K / cb n)))^2)) = w * (4*|a| * w*K*ϑ + 4*K^2*(ϑ*ϑ)) := by
      rw [← cb_cube n, hw']; field_simp; ring
    rw [e1]
    refine (h2.trans_eq e2).trans ?_
    have h3 : ϑ*ϑ ≤ ϑ := by nlinarith
    calc w * (4*|a| * w*K*ϑ + 4*K^2*(ϑ*ϑ)) ≤ (d+1) * (4*|a| * (d+1)*K*ϑ + 4*K^2*ϑ) := by
          gcongr
      _ = _ := by ring
  have h2 := h1.add (((hw.pow 3).const_mul (a^2)).div_const 12)
  rw [zero_add] at h2
  exact h2.congr fun n => by ring

/-- Two bins with ends that differ by o(n^(-1/3)) have nearly the same count error. -/
theorem near_charge (hD : Dens f g) {l r l' r' : ℕ → ℝ} (hd : 0 < d)
    (h1 : ∀ᶠ n in atTop, 0 ≤ l n ∧ l n < r n ∧ r n ≤ 1)
    (h2 : ∀ᶠ n in atTop, 0 ≤ l' n ∧ l' n < r' n ∧ r' n ≤ 1)
    (hw : Tendsto (fun n => cb n * (r n - l n)) atTop (𝓝 d))
    (hw' : Tendsto (fun n => cb n * (r' n - l' n)) atTop (𝓝 d))
    (hl : Tendsto (fun n => cb n * (l' n - l n)) atTop (𝓝 0))
    (hr : Tendsto (fun n => cb n * (r' n - r n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ X, |n * massErr f X (l' n) (r' n) ^ 2 / (r' n-l' n) -
      n * massErr f X (l n) (r n) ^ 2 / (r n-l n)| ∂iidLaw (densLaw f) n) atTop (𝓝 0) := by
  have hS := supBd_pos g
  refine tendsto_zero_of_small (A := 2 * supBd g) (by positivity) fun η h0 _ => ?_
  have hlim : Tendsto (fun n => supBd g * ((1+1/η) * (4*(|cb n * (l' n - l n)| +
      |cb n * (r' n - r n)|)) + η * (cb n * (r n - l n)) +
        |cb n * (r n - l n) - cb n * (r' n - l' n)|) / (cb n * (r' n - l' n))) atTop
      (𝓝 (supBd g * ((1+1/η) * (4*(|0| + |0|)) + η * d + |d - d|) / d)) :=
    ((((((hl.abs.add hr.abs).const_mul 4).const_mul _).add (hw.const_mul η)).add
      (hw.sub hw').abs).const_mul _).div hw' hd.ne'
  have e : supBd g * ((1+1/η) * (4*(|0| + |0|)) + η * d + |d - d|) / d = supBd g * η := by
    simp only [abs_zero, sub_self]; field_simp; ring
  rw [e] at hlim
  filter_upwards [h1, h2, hlim.eventually_lt_const (show supBd g * η < 2 * supBd g * η by
    nlinarith [mul_pos hS h0]), eventually_gt_atTop 0] with n a1 a2 a3 hn
  have hc := cb_pos hn
  rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  refine (charge_diff hD hn (e := |l' n - l n| + |r' n - r n|) h0 a1.2.1 a2.2.1 a1.1 a1.2.2 a2.1
    a2.2.2 (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _))).trans (le_of_eq_of_le ?_ a3.le)
  rw [← mul_sub (cb n) (r n - l n), abs_mul, abs_mul, abs_mul, abs_of_pos hc]
  have : r' n - l' n ≠ 0 := (sub_pos.2 a2.2.1).ne'
  field_simp

/-! ### Windows near a point -/

/-- Windows of m cells that contain x, with cells of width (δ + o(1)) n^(-1/3). -/
structure NearWin (x δ : ℝ) (m : ℕ) (q : ℕ → ℕ → ℝ) : Prop where
  win : ∀ᶠ n in atTop, Win (q n) m
  mem : ∀ᶠ n in atTop, x ∈ Icc (q n 0) (q n m)
  width : ∀ i ≤ m, Tendsto (fun n => cb n * (q n i - q n 0)) atTop (𝓝 (i * δ))

section near
variable {q q' : ℕ → ℕ → ℝ}

theorem NearWin.step (h : NearWin x δ m q) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    Tendsto (fun n => cb n * (q n j - q n i)) atTop (𝓝 (((j:ℝ)-i) * δ)) := by
  have := (h.width j hj).sub (h.width i hi)
  rw [← sub_mul] at this
  exact this.congr fun n => by ring

theorem NearWin.near (h : NearWin x δ m q) {i j : ℕ} (hj : j ≤ m) (hi : i ≤ m) :
    ∀ᶠ n in atTop, ∀ y ∈ Icc (q n i) (q n j), cb n * |y - x| ≤ m * δ + 1 := by
  filter_upwards [h.win, h.mem, (h.width m le_rfl).eventually_lt_const (lt_add_one _)]
    with n h1 h2 h3 y hy
  refine (mul_le_mul_of_nonneg_left ?_ (cb_nonneg n)).trans h3.le
  have h4 := h1.le (Nat.zero_le i) hi
  have h5 := h1.le hj le_rfl
  rw [abs_le]; constructor <;> linarith [hy.1, hy.2, h2.1, h2.2]

theorem NearWin.cost_bias (h : NearWin x δ m q) (hf : Continuous f) (hδ : 0 < δ)
    (hd : HasDerivAt f a x) {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    Tendsto (fun n : ℕ => (n:ℝ) * SharpRisk.bias f (q n i) (q n j)) atTop
      (𝓝 (a^2 * (((j:ℝ)-i) * δ)^3 / 12)) :=
  near_bias hf hd (mul_nonneg (sub_nonneg.2 (by exact_mod_cast hij.le)) hδ.le) (by positivity)
    (h.win.mono fun n h1 => h1.lt i j hij hj) (h.near hj (by omega)) (h.step (by omega) hj)

/-- Two such windows with the same first point have nearly the same mean cost. -/
theorem NearWin.compare (h : NearWin x δ m q) (h' : NearWin x δ m q') (hD : Dens f g) (hδ : 0 < δ)
    (hd : HasDerivAt f a x) (h0 : ∀ n, q' n 0 = q n 0) :
    Tendsto (fun n : ℕ => ∫ X, opt (meshCost f X (q' n)) m ∂iidLaw (densLaw f) n -
      ∫ X, opt (meshCost f X (q n)) m ∂iidLaw (densLaw f) n) atTop (𝓝 0) := by
  have := hD.prob
  have hmove (i : ℕ) (hi : i ≤ m) : Tendsto (fun n => cb n * (q' n i - q n i)) atTop (𝓝 0) := by
    have := (h'.width i hi).sub (h.width i hi)
    rw [sub_self] at this
    exact this.congr fun n => by rw [h0]; ring
  let S := (Finset.range (m+1) ×ˢ Finset.range (m+1)).filter fun p => p.1 < p.2
  let b (n : ℕ) (p : ℕ × ℕ) : ℝ := |(n:ℝ) * SharpRisk.bias f (q' n p.1) (q' n p.2) -
    n * SharpRisk.bias f (q n p.1) (q n p.2)|
  let c (n : ℕ) (p : ℕ × ℕ) (X : Fin n → ℝ) : ℝ :=
    |n * massErr f X (q' n p.1) (q' n p.2) ^ 2 / (q' n p.2 - q' n p.1) -
      n * massErr f X (q n p.1) (q n p.2) ^ 2 / (q n p.2 - q n p.1)|
  have hS (p) (hp : p ∈ S) : p.1 < p.2 ∧ p.2 ≤ m := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨hp.2, by omega⟩
  have hlim : Tendsto (fun n => ∑ p ∈ S, (b n p + ∫ X, c n p X ∂iidLaw (densLaw f) n)) atTop
      (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := S)]
    refine tendsto_finsetSum _ fun p hp => ?_
    obtain ⟨hij, hj⟩ := hS p hp
    have h1 := ((h'.cost_bias hD.cont hδ hd hij hj).sub (h.cost_bias hD.cont hδ hd hij hj)).abs
    rw [sub_self, abs_zero] at h1
    have h2 := near_charge hD (mul_pos (sub_pos.2 (by exact_mod_cast hij)) hδ)
      (h.win.mono fun n h1 => ⟨(h1.mem (by omega)).1, h1.lt _ _ hij hj, (h1.mem hj).2⟩)
      (h'.win.mono fun n h1 => ⟨(h1.mem (by omega)).1, h1.lt _ _ hij hj, (h1.mem hj).2⟩)
      (h.step (by omega) hj) (h'.step (by omega) hj) (hmove p.1 (by omega)) (hmove p.2 hj)
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [h.win, h'.win, eventually_gt_atTop 0] with n h1 h2 hn
  have hci (p) (hp : p ∈ S) : Integrable (c n p) (iidLaw (densLaw f) n) := by
    obtain ⟨hij, hj⟩ := hS p hp
    exact ((charge_mean hD hn (h2.mem (by omega)).1 (h2.lt _ _ hij hj) (h2.mem hj).2).1.sub
      (charge_mean hD hn (h1.mem (by omega)).1 (h1.lt _ _ hij hj) (h1.mem hj).2).1).abs
  have hi1 := meshOpt_integrable hD hn h2
  have hi2 := meshOpt_integrable hD hn h1
  rw [← integral_sub hi1 hi2]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hi1.sub hi2).norm
    (integrable_finsetSum S fun p hp => (integrable_const (b n p)).add (hci p hp))
    fun X => ?_).trans_eq ?_)
  · refine (opt_lip_lt _ _ m).trans (Finset.sum_le_sum fun p hp => ?_)
    obtain ⟨hij, hj⟩ := hS p hp
    simp only [Pi.add_apply]
    rw [meshCost_split hD.cont X (h2.lt _ _ hij hj), meshCost_split hD.cont X (h1.lt _ _ hij hj),
      add_sub_add_comm]
    exact abs_add_le _ _
  · rw [integral_finsetSum _ fun p hp => (integrable_const (b n p)).add (hci p hp)]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hci p hp), integral_const, probReal_univ, one_smul]

/-- **The best cost of a window near x with nearly equal cells.** -/
theorem NearWin.risk (h : NearWin x δ m q) (hD : Dens f g) (hm : 0 < m) (hδ : 0 < δ)
    (hd : HasDerivAt f a x) :
    Tendsto (fun n : ℕ => ∫ X, opt (meshCost f X (q n)) m ∂iidLaw (densLaw f) n) atTop
      (𝓝 (modelRisk |a| (f x) δ m)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let D (n : ℕ) : ℝ := (q n m - q n 0) / m
  have hend (n : ℕ) : pt (q n 0) (D n) m = q n m := by simp only [pt, D]; field_simp; ring
  have hD0 : ∀ᶠ n in atTop, 0 < D n :=
    h.win.mono fun n h1 => div_pos (sub_pos.2 (h1.lt 0 m hm le_rfl)) hm'
  have hw : Tendsto (fun n => cb n * D n) atTop (𝓝 δ) := by
    have := (h.width m le_rfl).div_const (m:ℝ)
    rw [mul_div_cancel_left₀ _ hm'.ne'] at this
    exact this.congr fun n => mul_div_assoc _ _ _
  have hb : NearBlock x m m (fun n => q n 0) D := by
    refine ⟨hm'.le, hD0, h.win.mono fun n h1 => h1.nonneg, ?_, ?_⟩
    · filter_upwards [h.win] with n h1
      rw [hend]; exact h1.le_one
    · filter_upwards [h.mem] with n h1 y hy
      rw [hend] at hy
      have : (m:ℝ) * D n = q n m - q n 0 := mul_div_cancel₀ _ hm'.ne'
      rw [this, abs_le]; constructor <;> linarith [hy.1, hy.2, h1.1, h1.2]
  have h1 := hb.risk hD hm hδ hd ((hw.pow 3).congr fun n => by rw [mul_pow, cb_cube])
  have h' : NearWin x δ m fun n => pt (q n 0) (D n) := by
    refine ⟨?_, ?_, fun i _ => ?_⟩
    · filter_upwards [hD0, h.win] with n h1 h2
      exact ⟨fun i j hij _ => pt_strict _ h1 hij, by rw [pt_zero]; exact h2.nonneg,
        by rw [hend]; exact h2.le_one⟩
    · filter_upwards [h.mem] with n h1
      rwa [hend, pt_zero]
    · exact (hw.const_mul (i:ℝ)).congr fun n => by simp only [pt]; ring
  have h2 := (h'.compare h hD hδ hd fun n => (pt_zero _ _).symm).add h1
  rw [zero_add] at h2
  exact h2.congr fun n => sub_add_cancel _ _

end near
end OracleCount.GridGeneral
