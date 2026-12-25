module

public import TameBins.ExhaustSmall
import Mathlib.Tactic

/-!
# Dyadic shells at an end

`t` is the distance to the end. If the order `t |f'| / f` is at least 1/2 near the end, the sum over
the shells is at most four times the integral of the rate. If it is at most 3/4, then `f` is at most
`C t^(-3/4)` at a point, and at infinity `f` is not integrable.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Exhaust

variable {g : ℝ → ℝ} {T T' : Set ℝ} {η b c R : ℝ}

/-! ## The shells -/

theorem shells_zero (hc : 0 < c) : ∀ᵐ x, x ∈ Ioo 0 c →
    ∃ k : ℕ, x ∈ Ioo (c / 2 * (1 / 2) ^ k) (2 * (c / 2 * (1 / 2) ^ k)) := by
  have hn : ∀ᵐ x : ℝ, x ∉ range fun k : ℕ => c * (1 / 2) ^ k :=
    measure_eq_zero_iff_ae_notMem.1 ((countable_range _).measure_zero _)
  filter_upwards [hn] with x hx h
  obtain ⟨k, h1, h2⟩ := exists_nat_pow_near_of_lt_one (x := x / c) (y := 1 / 2) (div_pos h.1 hc)
    ((div_le_one hc).2 h.2.le) (by norm_num) (by norm_num)
  rw [lt_div_iff₀ hc, pow_succ] at h1
  rw [div_le_iff₀ hc] at h2
  refine ⟨k, by linarith, lt_of_le_of_ne (by linarith) fun e => hx ⟨k, ?_⟩⟩
  simp only; linarith

theorem shells_top (hc : 0 < c) : ∀ᵐ x, x ∈ Ioi c →
    ∃ k : ℕ, x ∈ Ioo (c * 2 ^ k) (2 * (c * 2 ^ k)) := by
  have hn : ∀ᵐ x : ℝ, x ∉ range fun k : ℕ => c * 2 ^ k :=
    measure_eq_zero_iff_ae_notMem.1 ((countable_range _).measure_zero _)
  filter_upwards [hn] with x hx h
  obtain ⟨k, h1, h2⟩ := exists_nat_pow_near (x := x / c) (y := 2)
    ((one_le_div hc).2 (mem_Ioi.1 h).le) (by norm_num)
  rw [le_div_iff₀ hc] at h1
  rw [div_lt_iff₀ hc, pow_succ] at h2
  exact ⟨k, lt_of_le_of_ne (by linarith) fun e => hx ⟨k, e⟩, by linarith⟩

theorem disjoint_shells {u : ℕ → ℝ} (h : (∀ k, 2 * u k ≤ u (k + 1)) ∨ ∀ k, 2 * u (k + 1) ≤ u k)
    (h0 : ∀ k, 0 < u k) : Pairwise (Function.onFun Disjoint fun k => Ioc (u k / 2) (u k)) := by
  rcases h with h | h
  · have hm : StrictMono u := strictMono_nat_of_lt_succ fun k => by linarith [h k, h0 k]
    refine (pairwise_disjoint_on _).2 fun i j hij => disjoint_left.2 fun x hx hy => ?_
    have h1 := hm.monotone (Nat.succ_le_of_lt hij)
    have h2 := h i
    simp only [Nat.succ_eq_add_one] at h1
    linarith [hx.2, hy.1]
  · have hm : StrictAnti u := strictAnti_nat_of_succ_lt fun k => by linarith [h k, h0 (k + 1)]
    refine (pairwise_disjoint_on _).2 fun i j hij => disjoint_left.2 fun x hx hy => ?_
    have h1 := hm.antitone (Nat.succ_le_of_lt hij)
    have h2 := h i
    simp only [Nat.succ_eq_add_one] at h1
    linarith [hx.1, hy.2]

/-! ## Order at least 1/2 -/

theorem rate_nonneg {x : ℝ} (hx : 0 ≤ g x) : 0 ≤ rate g x :=
  Real.rpow_nonneg (mul_nonneg hx (abs_nonneg _)) _

theorem rpow_third {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem rpow_two_thirds {x : ℝ} (hx : 0 ≤ x) : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast]; norm_num

/-- A shell costs at most four times the integral of the rate over the shell before. -/
theorem shell_le (h : Nice g T) (h0 : ∀ x ∈ T, 0 < x) (ha : AntitoneOn g T)
    (hθ : ∀ x ∈ T, 1 / 2 ≤ x * |deriv g x| / g x) (hi : IntegrableOn (rate g) T) {v : ℝ}
    (hv : 0 < v) (hT : Icc (v / 2) v ⊆ T) :
    cost (v, 2 * v) (g v) ≤ 4 * ∫ x in Ioc (v / 2) v, rate g x := by
  have hvT : v ∈ T := hT ⟨by linarith, le_rfl⟩
  have hg := h.pos v hvT
  set r := (g v ^ 2 / (2 * v)) ^ (1 / 3 : ℝ)
  have hr : 0 ≤ r := by positivity
  have h1 : ∀ x ∈ Ioc (v / 2) v, r ≤ rate g x := by
    intro x hx
    have hxT := hT ⟨hx.1.le, hx.2⟩
    have hgx := h.pos x hxT
    have h2 := hθ x hxT
    have h3 := ha hxT hvT hx.2
    have hx0 := h0 x hxT
    rw [le_div_iff₀ hgx] at h2
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    have h4 : g v ^ 2 ≤ g x ^ 2 := pow_le_pow_left₀ hg.le h3 2
    have h5 : g x ^ 2 ≤ g x * |deriv g x| * (2 * x) := by nlinarith
    have h6 : g x * |deriv g x| * (2 * x) ≤ g x * |deriv g x| * (2 * v) := by
      have := hx.2; gcongr
    linarith
  have h2 : v / 2 * r ≤ ∫ x in Ioc (v / 2) v, rate g x := by
    have h3 := setIntegral_mono_on (μ := volume) (integrableOn_const (C := r) (by simp))
      (hi.mono_set (Ioc_subset_Icc_self.trans hT)) measurableSet_Ioc h1
    simp only [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul] at h3
    rwa [max_eq_left (by linarith), show v - v / 2 = v / 2 by ring] at h3
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by norm_num))
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  have hr3 : r ^ 3 = g v ^ 2 / (2 * v) := rpow_third (by positivity)
  have e : (4 * (v / 2 * r)) ^ 3 = 4 * (v * g v) ^ 2 := by
    rw [mul_pow, mul_pow, hr3]; field_simp; ring
  have e' : (2 * v - v) * g v = v * g v := by ring
  rw [e, cost, e', rpow_two_thirds (by positivity)]
  linarith [sq_nonneg (v * g v)]

theorem critical (hT : T.OrdConnected) (h : Nice g T) (h0 : ∀ x ∈ T, 0 < x)
    (ha : AntitoneOn g T) (hθ : ∀ x ∈ T, 1 / 2 ≤ x * |deriv g x| / g x)
    (hi : IntegrableOn (rate g) T) (hm : MeasurableSet T) {u : ℕ → ℝ}
    (hu : ∀ k, u k / 2 ∈ T ∧ 2 * u k ∈ T)
    (hd : (∀ k, 2 * u k ≤ u (k + 1)) ∨ ∀ k, 2 * u (k + 1) ≤ u k)
    (hcov : ∀ᵐ x, x ∈ T' → ∃ k, x ∈ Ioo (u k) (2 * u k)) :
    Small g (4 * ∫ x in T, rate g x) T' := by
  have hu0 (k) : 0 < u k := by linarith [h0 _ (hu k).1]
  have hsub (k) : Icc (u k / 2) (u k) ⊆ T := fun x hx =>
    hT.out (hu k).1 (hu k).2 ⟨hx.1, by linarith [hx.2, hu0 k]⟩
  have huT (k) : u k ∈ T := hsub k ⟨by linarith [hu0 k], le_rfl⟩
  refine ⟨fun k => (u k, 2 * u k), fun k => g (u k), fun k => ?_, fun A => ?_, hcov⟩
  · have hs : Ioo (u k) (2 * u k) ⊆ T := fun x hx => hT.out (huT k) (hu k).2 ⟨hx.1.le, hx.2.le⟩
    have h1 := h.mono hs
    exact ⟨by simp only; linarith [hu0 k], ⟨h1.pos, h1.smooth, .inr (ha.mono hs)⟩,
      fun x hx => ha (huT k) (hs hx) hx.1.le, (h.pos _ (huT k)).le⟩
  · refine (Finset.sum_le_sum fun k _ => shell_le h h0 ha hθ hi (hu0 k) (hsub k)).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc)
      (fun i _ j _ hij => disjoint_shells hd hu0 hij)
      fun k _ => hi.mono_set (Ioc_subset_Icc_self.trans (hsub k))]
    refine setIntegral_mono_set hi ?_ (Eventually.of_forall ?_)
    · filter_upwards [ae_restrict_mem hm] with x hx using rate_nonneg (h.pos x hx).le
    · intro x hx
      obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hx
      exact hsub k (Ioc_subset_Icc_self hk)

/-! ## Order at most 3/4 -/

/-- The function `g t^(3/4)` increases. -/
theorem slow (hT : IsOpen T) (hc : T.OrdConnected) (h : Nice g T) (h0 : ∀ x ∈ T, 0 < x)
    (hθ : ∀ x ∈ T, x * |deriv g x| / g x ≤ 3 / 4) :
    MonotoneOn (fun x => g x * x ^ (3 / 4 : ℝ)) T := by
  have hd : ∀ x ∈ T, HasDerivAt (fun x => g x * x ^ (3 / 4 : ℝ))
      (deriv g x * x ^ (3 / 4 : ℝ) + g x * (3 / 4 * x ^ (3 / 4 - 1 : ℝ))) x := fun x hx =>
    (h.differentiableAt hT hx).hasDerivAt.mul
      (Real.hasDerivAt_rpow_const (.inl (h0 x hx).ne'))
  refine monotoneOn_of_deriv_nonneg hc.convex
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
  have hx := interior_subset hx
  rw [(hd x hx).deriv]
  have h1 := h0 x hx
  have h2 := hθ x hx
  rw [div_le_iff₀ (h.pos x hx)] at h2
  have e : x ^ (3 / 4 : ℝ) = x * x ^ (3 / 4 - 1 : ℝ) := by
    rw [Real.rpow_sub_one h1.ne']; field_simp
  have h3 : 0 < x ^ (3 / 4 - 1 : ℝ) := Real.rpow_pos_of_pos h1 _
  rw [e]
  have h4 : 0 ≤ x * deriv g x + 3 / 4 * g x := by
    have : -(x * |deriv g x|) ≤ x * deriv g x := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) h1.le
    linarith
  calc 0 ≤ (x * deriv g x + 3 / 4 * g x) * x ^ (3 / 4 - 1 : ℝ) := mul_nonneg h4 h3.le
    _ = _ := by ring

/-- At infinity a small order excludes integrability. -/
theorem slow_top (h : Nice g (Ioi R)) (hR : 0 ≤ R)
    (hθ : ∀ x ∈ Ioi R, x * |deriv g x| / g x ≤ 3 / 4) : ¬IntegrableOn g (Ioi R) := by
  intro hi
  have h0 : ∀ x ∈ Ioi R, 0 < x := fun x hx => hR.trans_lt hx
  have hm := slow isOpen_Ioi ordConnected_Ioi h h0 hθ
  have ha : R + 1 ∈ Ioi R := by simp
  set c := g (R + 1) * (R + 1) ^ (3 / 4 : ℝ)
  have hc : 0 < c := mul_pos (h.pos _ ha) (Real.rpow_pos_of_pos (h0 _ ha) _)
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-(3 / 4) : ℝ)) (Ioi (R + 1)) := by
    have h2 : IntegrableOn (fun x => c⁻¹ * g x) (Ioi (R + 1)) :=
      (hi.mono_set (Ioi_subset_Ioi (by linarith))).const_mul _
    refine h2.mono' (measurable_id.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : x ∈ Ioi R := (lt_add_one R).trans hx
    have h3 : c ≤ g x * x ^ (3 / 4 : ℝ) := hm ha hx' (mem_Ioi.1 hx).le
    have h4 := Real.rpow_pos_of_pos (h0 x hx') (3 / 4)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (h0 x hx').le _), Real.rpow_neg (h0 x hx').le,
      inv_mul_eq_div, le_div_iff₀ hc, inv_mul_le_iff₀ h4]
    linarith
  rw [integrableOn_Ioi_rpow_iff (h0 _ ha)] at h1
  norm_num at h1

/-- At a point a small order gives a small sum. -/
theorem slow_zero (h : Nice g (Ioo 0 b)) (hb : 0 < b)
    (hθ : ∀ x ∈ Ioo 0 b, x * |deriv g x| / g x ≤ 3 / 4) (hη : 0 < η) :
    ∃ c ∈ Ioo 0 b, Small g η (Ioo 0 c) := by
  have hm := slow isOpen_Ioo ordConnected_Ioo h (fun x hx => hx.1) hθ
  have ha : b / 2 ∈ Ioo 0 b := ⟨by linarith, by linarith⟩
  set C := g (b / 2) * (b / 2) ^ (3 / 4 : ℝ)
  have hC : 0 < C := mul_pos (h.pos _ ha) (Real.rpow_pos_of_pos ha.1 _)
  have h1 : ∀ x, 0 < x → x ≤ b / 2 → g x ≤ C * x ^ (-(3 / 4) : ℝ) := by
    intro x hx hx'
    have h2 : g x * x ^ (3 / 4 : ℝ) ≤ C := hm ⟨hx, by linarith⟩ ha hx'
    rwa [Real.rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx _)]
  set ρ : ℝ := (1 / 2) ^ (1 / 6 : ℝ)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hlim : Tendsto (fun c : ℝ => C ^ (2 / 3 : ℝ) * (c / 2) ^ (1 / 6 : ℝ) * (1 - ρ)⁻¹) (𝓝[>] 0)
      (𝓝 0) := by
    have h2 : ContinuousAt (fun c : ℝ => C ^ (2 / 3 : ℝ) * (c / 2) ^ (1 / 6 : ℝ) * (1 - ρ)⁻¹) 0
        := by
      refine (continuousAt_const.mul ?_).mul continuousAt_const
      exact (continuousAt_id.div_const 2).rpow_const (.inr (by norm_num))
    have h3 := h2.tendsto
    simp only [zero_div, Real.zero_rpow (show (1 / 6 : ℝ) ≠ 0 by norm_num), mul_zero, zero_mul]
      at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨c, hc1, hc2⟩ := ((hlim.eventually_le_const hη).and (Ioo_mem_nhdsGT ha.1)).exists
  have hc0 := hc2.1
  refine ⟨c, ⟨hc0, hc2.2.trans ha.2⟩, ?_⟩
  let u : ℕ → ℝ := fun k => c / 2 * (1 / 2) ^ k
  have hu0 (k) : 0 < u k := by positivity
  have hu1 (k) : 2 * u k ≤ c := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [u]; nlinarith
  refine ⟨fun k => (u k, 2 * u k), fun k => C * u k ^ (-(3 / 4) : ℝ), fun k => ?_, fun A => ?_,
    shells_zero hc0⟩
  · refine h.piece (fun x hx => ⟨(hu0 k).trans hx.1, ?_⟩) (by linarith [hu0 k]) (fun x hx => ?_) ?_
    · linarith [hx.2, hu1 k, hc2.2, ha.2]
    · refine (h1 x ((hu0 k).trans hx.1) (by linarith [hx.2, hu1 k, hc2.2])).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hu0 k) hx.1.le (by norm_num)) hC.le
    · have := Real.rpow_nonneg (hu0 k).le (-(3 / 4)); positivity
  · have e (k) : cost (u k, 2 * u k) (C * u k ^ (-(3 / 4) : ℝ)) =
        C ^ (2 / 3 : ℝ) * (c / 2) ^ (1 / 6 : ℝ) * ρ ^ k := by
      have e1 : (2 * u k - u k) * (C * u k ^ (-(3 / 4) : ℝ)) = C * u k ^ (1 / 4 : ℝ) := by
        have : u k ^ (1 / 4 : ℝ) = u k * u k ^ (-(3 / 4) : ℝ) := by
          rw [show (1 / 4 : ℝ) = 1 + -(3 / 4) by norm_num, Real.rpow_add (hu0 k), Real.rpow_one]
        rw [this]; ring
      have e2 : ρ ^ k = ((1 / 2 : ℝ) ^ k) ^ (1 / 6 : ℝ) := by
        simp only [ρ]
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
      rw [cost, e1, Real.mul_rpow hC.le (Real.rpow_nonneg (hu0 k).le _),
        ← Real.rpow_mul (hu0 k).le, e2, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
      norm_num [u]
    simp only [e]
    rw [← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hc1
    rw [← tsum_geometric_of_lt_one hρ0.le hρ1]
    exact (summable_geometric_of_lt_one hρ0.le hρ1).sum_le_tsum _ fun _ _ => by positivity

end TameBins.Exhaust
