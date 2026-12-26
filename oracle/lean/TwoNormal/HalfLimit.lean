module

public import TwoNormal.HalfTail
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# The limit law of the number of meetings

If `(d - k)/√k → D`, then `hitNo/√k` exceeds `x` with a probability that tends to
`exp (-x²/2 - x|D|)` (`hitTail_tendsto`). The means of smooth functions converge, too
(`hit_tendsto`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal
open OracleCount (iidLaw)
open TameBins.FlatPiece (uniformLaw birthdayTail birthdayTail_nonneg tail_tendsto tail_dominated
  lt_scaled layer)

variable {ι : Type*} {l : Filter ι} {κ : ι → ℕ} {d : ι → ℝ} {D x : ℝ}

theorem bend_nonneg {c : ℝ} {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (h : δ < c * k) :
    0 ≤ bend c k δ := by
  have hk : 0 < c * k := hδ.trans_lt h
  have h1 : δ / (c * k) < 1 := (div_lt_one hk).2 h
  have h2 : 0 ≤ δ / (c * k) := by positivity
  have h3 : 0 < 1 - (δ / (c * k)) ^ 2 := by nlinarith
  rw [bend, sub_nonneg, le_div_iff₀ h3]
  nlinarith [mul_nonneg hδ (sq_nonneg (δ / (c * k)))]

theorem sqrt_top (hκ : Tendsto κ l atTop) : Tendsto (fun i => √(κ i : ℝ)) l atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)

/-- The distance of `d` from `k` is small against `k`. -/
theorem dist_small (hκ : Tendsto κ l atTop)
    (hD : Tendsto (fun i => (d i - κ i) / √(κ i)) l (𝓝 D)) :
    Tendsto (fun i => |d i - κ i| / κ i) l (𝓝 0) := by
  have h := hD.abs.mul (tendsto_inv_atTop_zero.comp (sqrt_top hκ))
  rw [mul_zero] at h
  refine h.congr fun i => ?_
  simp only [Function.comp]
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_mul_eq_mul_div, ← div_eq_mul_inv, div_div,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem bend_tendsto (hκ : Tendsto κ l atTop)
    (hD : Tendsto (fun i => (d i - κ i) / √(κ i)) l (𝓝 D)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun i => bend c (κ i) |d i - κ i|) l (𝓝 0) := by
  have h1 := (dist_small hκ hD).div_const c
  rw [zero_div] at h1
  have h2 := ((((hD.abs.pow 3).mul (tendsto_inv_atTop_zero.comp (sqrt_top hκ))).const_mul
    (2 / c ^ 2)).div (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (h1.pow 2)) (by norm_num))
  rw [mul_zero, mul_zero, zero_div] at h2
  refine h2.congr' ?_
  filter_upwards [hκ.eventually_gt_atTop 0, h1.eventually (gt_mem_nhds one_pos)] with i h3 h4
  have h5 : (0 : ℝ) < κ i := by exact_mod_cast h3
  have h6 := Real.sqrt_pos.2 h5
  have h7 : (0 : ℝ) ≤ |d i - κ i| / κ i / c := by positivity
  have h8 : 1 - (|d i - κ i| / κ i / c) ^ 2 ≠ 0 := by nlinarith
  have e : |d i - κ i| / (c * κ i) = |d i - κ i| / κ i / c := by field_simp
  simp only [Pi.div_apply, Function.comp, bend]
  rw [e, eq_sub_iff_add_eq, div_add' _ _ _ h8]
  congr 1
  rw [abs_div, abs_of_pos h6]
  have e2 : √(κ i : ℝ) ^ 2 = κ i := Real.sq_sqrt h5.le
  have e4 : √(κ i : ℝ) ^ 4 = (κ i : ℝ) ^ 2 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, e2]
  field_simp
  rw [e4]; ring

theorem rank_tendsto (hκ : Tendsto κ l atTop) (hx : 0 ≤ x) :
    Tendsto (fun i => ((⌊x * √(κ i)⌋₊ + 1 : ℕ) : ℝ) / √(κ i)) l (𝓝 x) := by
  have h1 := ((tendsto_nat_floor_mul_div_atTop hx).comp (sqrt_top hκ)).add
    (tendsto_inv_atTop_zero.comp (sqrt_top hκ))
  rw [add_zero] at h1
  refine h1.congr fun i => ?_
  simp only [Function.comp]; push_cast; ring

/-- The closed form for the reflected line. -/
def upperTail (k : ℕ) (a : ℝ) (r : ℕ) : ℝ := birthdayTail k r * (k / (k + a)) ^ r

theorem upperTail_tendsto (hκ : Tendsto κ l atTop)
    (hD : Tendsto (fun i => (d i - κ i) / √(κ i)) l (𝓝 D)) (hx : 0 ≤ x) :
    Tendsto (fun i => upperTail (κ i) |d i - κ i| (⌊x * √(κ i)⌋₊ + 1)) l
      (𝓝 (Real.exp (-(x ^ 2 / 2 + x * |D|)))) := by
  have h0 := dist_small hκ hD
  have h1 := tail_tendsto (N := κ) (ν := κ) hκ one_pos (tendsto_const_nhds.congr' <| by
    filter_upwards [hκ.eventually_gt_atTop 0] with i hi
    exact (div_self (by exact_mod_cast hi.ne')).symm) hx
  rw [mul_one] at h1
  -- the exponent of the second factor
  have up : Tendsto (fun i => ((⌊x * √(κ i)⌋₊ + 1 : ℕ) : ℝ) * (|d i - κ i| / κ i)) l
      (𝓝 (x * |D|)) := by
    refine ((rank_tendsto hκ hx).mul hD.abs).congr fun i => ?_
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_mul_div_comm,
      Real.mul_self_sqrt (Nat.cast_nonneg _), mul_div_assoc]
  have lo := up.div (tendsto_const_nhds (x := (1 : ℝ)) |>.add h0) (by norm_num)
  rw [add_zero, div_one] at lo
  have h2 : Tendsto (fun i => ((⌊x * √(κ i)⌋₊ + 1 : ℕ) : ℝ) *
      Real.log (1 + |d i - κ i| / κ i)) l (𝓝 (x * |D|)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo up (fun i => ?_) fun i => ?_
    · have h3 : 0 < 1 + |d i - κ i| / κ i := by positivity
      simp only [Pi.div_apply]
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos h3)
      field_simp; ring
    · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + |d i - κ i| / κ i by positivity)
      linarith
  have h3 := h1.mul h2.neg.rexp
  rw [← Real.exp_add, ← neg_add] at h3
  refine h3.congr' ?_
  filter_upwards [hκ.eventually_gt_atTop 0] with i hi
  have hi' : (0 : ℝ) < κ i := by exact_mod_cast hi
  have h4 : 0 < 1 + |d i - κ i| / κ i := by positivity
  rw [upperTail, ← mul_neg, ← Real.log_inv, Real.exp_natCast_mul, Real.exp_log (by positivity)]
  congr 2
  field_simp

/-- The bounds for the tail in both cases. -/
theorem tail_between {k r : ℕ} {d c : ℝ} (hk : 0 < k) (hr : 1 ≤ r) (h1 : |d - k| < k) (hc : 0 < c)
    (hc1 : c ≤ 1 / 2) (h2 : |d - k| < c * k) :
    Real.exp (-bend c k |d - k|) * (upperTail k |d - k| r - (1 + 3 * √(c * k)) * (2 * r / k)) ≤
        hitTail k d r ∧
      hitTail k d r ≤ Real.exp (bend 1 k |d - k|) * upperTail k |d - k| r := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : upperTail k |d - k| r = hitTail k (k + |d - k|) r :=
    (tail_closed hk hr (by linarith [abs_nonneg (d - k)])).symm
  have b1 := bend_nonneg (abs_nonneg (d - k)) (c := 1) (by rwa [one_mul])
  have b2 := bend_nonneg (abs_nonneg (d - k)) h2
  have h0 : 0 ≤ upperTail k |d - k| r :=
    mul_nonneg (birthdayTail_nonneg hk r) (by positivity)
  rcases le_or_gt (k : ℝ) d with h | h
  · have e2 : (k : ℝ) + |d - k| = d := by rw [abs_of_nonneg (sub_nonneg.2 h)]; ring
    have e3 := e
    rw [e2] at e3
    rw [← e3]
    constructor
    · have h3 : Real.exp (-bend c k |d - k|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h4 : 0 ≤ (1 + 3 * √(c * k)) * (2 * r / k) := by positivity
      nlinarith [Real.exp_pos (-bend c k |d - k|)]
    · exact le_mul_of_one_le_left h0 (Real.one_le_exp b1)
  · have hδ : 0 < |d - k| := abs_pos.2 (sub_ne_zero.2 h.ne)
    have e2 : d = k - |d - k| := by rw [abs_of_neg (sub_neg.2 h)]; ring
    have h3 := le_tail hr hδ h1 hc hc1 h2
    have h4 := tail_le hr hδ h1
    rw [← e2, ← e] at h3 h4
    exact ⟨h3, h4⟩

/-- **The limit of the tail.** -/
theorem hitTail_tendsto (hκ : Tendsto κ l atTop)
    (hD : Tendsto (fun i => (d i - κ i) / √(κ i)) l (𝓝 D)) (hx : 0 ≤ x) :
    Tendsto (fun i => hitTail (κ i) (d i) (⌊x * √(κ i)⌋₊ + 1)) l
      (𝓝 (Real.exp (-(x ^ 2 / 2 + x * |D|)))) := by
  have h0 := dist_small hκ hD
  have hU := upperTail_tendsto hκ hD hx
  have hev {c : ℝ} (hc : 0 < c) : ∀ᶠ i in l, 0 < κ i ∧ |d i - κ i| < c * κ i := by
    filter_upwards [hκ.eventually_gt_atTop 0, h0.eventually (gt_mem_nhds hc)] with i h1 h2
    exact ⟨h1, (div_lt_iff₀ (by exact_mod_cast h1)).1 h2⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- the lower bound
    set E := Real.exp (-(x ^ 2 / 2 + x * |D|))
    obtain ⟨c, hc, hc1, hca⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ a < E - 6 * √c * x := by
      have h : Tendsto (fun c : ℝ => E - 6 * √c * x) (𝓝[>] 0) (𝓝 (E - 6 * √0 * x)) :=
        ((by fun_prop : Continuous fun c : ℝ => E - 6 * √c * x).tendsto 0).mono_left
          nhdsWithin_le_nhds
      rw [Real.sqrt_zero, mul_zero, zero_mul, sub_zero] at h
      obtain ⟨c, h1, h2, h3⟩ := ((h.eventually (lt_mem_nhds ha)).and
        ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
          (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))).exists
      exact ⟨c, h2, h3, h1⟩
    have hR : Tendsto (fun i => (1 + 3 * √(c * κ i)) * (2 * ((⌊x * √(κ i)⌋₊ + 1 : ℕ) : ℝ) / κ i))
        l (𝓝 (6 * √c * x)) := by
      have h1 := ((tendsto_inv_atTop_zero.comp (sqrt_top hκ)).add_const (3 * √c)).mul
        ((rank_tendsto hκ hx).const_mul 2)
      rw [zero_add, show 3 * √c * (2 * x) = 6 * √c * x by ring] at h1
      refine h1.congr' ?_
      filter_upwards [hκ.eventually_gt_atTop 0] with i hi
      have hi' : (0 : ℝ) < κ i := by exact_mod_cast hi
      have h6 := Real.sqrt_pos.2 hi'
      have e2 : √(κ i : ℝ) ^ 2 = κ i := Real.sq_sqrt hi'.le
      rw [Real.sqrt_mul hc.le]
      simp only [Function.comp]
      field_simp
      rw [e2]
    have hL := (bend_tendsto hκ hD hc).neg.rexp.mul (hU.sub hR)
    rw [neg_zero, Real.exp_zero, one_mul] at hL
    filter_upwards [hL.eventually (lt_mem_nhds hca), hev hc] with i h1 ⟨h2, h3⟩
    have h2' : (0 : ℝ) < κ i := by exact_mod_cast h2
    exact h1.trans_le (tail_between h2 (Nat.succ_pos _) (by nlinarith) hc hc1 h3).1
  · have hU' := (bend_tendsto hκ hD one_pos).rexp.mul hU
    rw [Real.exp_zero, one_mul] at hU'
    filter_upwards [hU'.eventually (gt_mem_nhds ha), hev (c := 1 / 2) (by norm_num)]
      with i h1 ⟨h2, h3⟩
    have h2' : (0 : ℝ) < κ i := by exact_mod_cast h2
    exact (tail_between h2 (Nat.succ_pos _) (by linarith) (by norm_num) le_rfl h3).2.trans_lt h1

/-- The bound for all `x` at once. -/
theorem hitTail_dominated (hκ : Tendsto κ l atTop)
    (hD : Tendsto (fun i => (d i - κ i) / √(κ i)) l (𝓝 D)) : ∀ᶠ i in l, ∀ x : ℝ, 0 ≤ x →
      0 ≤ hitTail (κ i) (d i) (⌊x * √(κ i)⌋₊ + 1) ∧ hitTail (κ i) (d i) (⌊x * √(κ i)⌋₊ + 1) ≤
        2 * (Real.exp (1 / (8 * 1)) * Real.exp (-(1 / (8 * 1)) * x ^ 2)) := by
  have hb := (bend_tendsto hκ hD one_pos).rexp
  rw [Real.exp_zero] at hb
  filter_upwards [hκ.eventually_gt_atTop 0, (dist_small hκ hD).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), hb.eventually (gt_mem_nhds one_lt_two)]
    with i h1 h2 h3 x hx
  have h1' : (0 : ℝ) < κ i := by exact_mod_cast h1
  rw [div_lt_iff₀ h1'] at h2
  have hd : 0 < d i := by have := (abs_lt.1 h2).1; linarith
  constructor
  · exact Finset.sum_nonneg fun j _ => by
      split_ifs with h
      · exact place_nonneg hd (Nat.succ_pos _) h
      · exact le_rfl
  have h4 := (tail_between h1 (Nat.succ_pos ⌊x * √(κ i)⌋₊) (by linarith) (by norm_num) le_rfl h2).2
  have h5 := birthdayTail_nonneg h1 (⌊x * √(κ i)⌋₊ + 1)
  have h6 : upperTail (κ i) |d i - κ i| (⌊x * √(κ i)⌋₊ + 1) ≤
      birthdayTail (κ i) (⌊x * √(κ i)⌋₊ + 1) := by
    refine mul_le_of_le_one_right h5 (pow_le_one₀ (by positivity) ?_)
    exact (div_le_one (by positivity)).2 (by linarith [abs_nonneg (d i - κ i)])
  have h7 := tail_dominated (k := κ i) (n := κ i) one_pos hx h1 h1 (by linarith)
  refine h4.trans ?_
  exact mul_le_mul h3.le (h6.trans h7) (mul_nonneg h5 (by positivity)) two_pos.le

theorem hit_layer {k : ℕ} (hk : 0 < k) {d : ℝ} (hd : 0 < d) {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g') {C : ℝ}
    (hC : ∀ x, 0 ≤ x → ‖g' x‖ ≤ C * (1 + x)) :
    ∫ Y, g ((hitNo d Y : ℝ) / √k) ∂iidLaw uniformLaw k =
      g 0 + ∫ x in Ioi (0 : ℝ), hitTail k d (⌊x * √k⌋₊ + 1) • g' x := by
  have hs : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hm : Measurable fun Y : Fin k → ℝ => (hitNo d Y : ℝ) / √k :=
    ((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp (measurable_hitNo d)).div_const _
  have hi : Integrable (fun Y : Fin k → ℝ => ((hitNo d Y : ℝ) / √k) ^ 2) (iidLaw uniformLaw k) := by
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (((k : ℝ) / √k) ^ 2)
      (ae_of_all _ fun Y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have : (hitNo d Y : ℝ) ≤ k := by exact_mod_cast hitNo_le d Y
    gcongr
  rw [layer hm (ae_of_all _ fun Y => by positivity) hi hg hc hC]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [lt_scaled hs (le_of_lt hx), Nat.lt_iff_add_one_le]
  rw [hit_tail hd (Nat.succ_pos _)]; rfl

/-- **The limit of the means** of smooth functions. -/
theorem hit_tendsto [l.IsCountablyGenerated] (hκ : Tendsto κ l atTop)
    (hD : Tendsto (fun i => (d i - κ i) / √(κ i)) l (𝓝 D)) {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g') {C : ℝ}
    (hC : ∀ x, 0 ≤ x → ‖g' x‖ ≤ C * (1 + x)) :
    Tendsto (fun i => ∫ Y, g ((hitNo (d i) Y : ℝ) / √(κ i)) ∂iidLaw uniformLaw (κ i)) l
      (𝓝 (g 0 + ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2 + x * |D|)) • g' x)) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 le_rfl)
  have key : Tendsto (fun i => ∫ x in Ioi (0 : ℝ),
      hitTail (κ i) (d i) (⌊x * √(κ i)⌋₊ + 1) • g' x) l
      (𝓝 (∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2 + x * |D|)) • g' x)) := by
    let b (x : ℝ) : ℝ := 2 * (Real.exp (1 / (8 * 1)) * Real.exp (-(1 / (8 * 1)) * x ^ 2)) *
      (C * (1 + x))
    refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun i => ?_
      have : Measurable fun x : ℝ => hitTail (κ i) (d i) (⌊x * √(κ i)⌋₊ + 1) :=
        (measurable_of_countable fun r : ℕ => hitTail (κ i) (d i) (r + 1)).comp
          (Nat.measurable_floor.comp (measurable_id.mul_const _))
      exact this.aestronglyMeasurable.smul hc.aestronglyMeasurable
    · filter_upwards [hitTail_dominated hκ hD] with i h
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
      have hx : 0 ≤ x := le_of_lt hx
      rw [norm_smul, Real.norm_of_nonneg (h x hx).1]
      exact mul_le_mul (h x hx).2 (hC x hx) (norm_nonneg _) (by positivity)
    · have hb : (0 : ℝ) < 1 / (8 * 1) := by norm_num
      have i1 := (integrable_exp_neg_mul_sq hb).add (integrable_mul_exp_neg_mul_sq hb)
      refine ((i1.const_mul (2 * Real.exp (1 / (8 * 1)) * C)).integrableOn).congr
        (ae_of_all _ fun x => ?_)
      simp only [b, Pi.add_apply]; ring
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
      exact (hitTail_tendsto hκ hD (le_of_lt hx)).smul_const _
  refine (key.const_add (g 0)).congr' ?_
  filter_upwards [hκ.eventually_gt_atTop 0, (dist_small hκ hD).eventually
    (gt_mem_nhds one_pos)] with i h1 h2
  rw [div_lt_one (by exact_mod_cast h1)] at h2
  have hd : 0 < d i := by have := (abs_lt.1 h2).1; linarith
  exact (hit_layer h1 hd hg hc hC).symm

end TwoNormal
