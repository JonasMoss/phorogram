module

public import Rigid.Interface

/-!
# The sign of the balance

Let `f` rise strictly up to `z` and fall strictly after `z`. For `a < z < b` cut `[a, b]` at
`(1-q) a + q b`. The balance is zero if `f` has the same mean on both sides of the cut. If both ends
move to the right, at least one of them strictly, a zero is left at once, with a fixed sign of the
derivative. So the balance cannot be zero at the start and at the end (`balance_moves`).
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace UniqueKnots

variable {f : ℝ → ℝ} {a b a' b' q z t : ℝ}

/-- The balance of the bin `[a, b]` with a cut that has the share `q` on its left. -/
def bal (f : ℝ → ℝ) (q a b : ℝ) : ℝ :=
  (1 - q) * (∫ x in a..(1 - q) * a + q * b, f x) - q * ∫ x in (1 - q) * a + q * b..b, f x

/-- `f` rises strictly from `a` to `z` and falls strictly from `z` to `b`. -/
def Peak (f : ℝ → ℝ) (a z b : ℝ) : Prop :=
  StrictMonoOn f (Icc a z) ∧ StrictAntiOn f (Icc z b)

/-- **Values at a zero of the balance.** The value at the cut is higher than at both ends. -/
theorem Peak.values (hc : Continuous f) (h : Peak f a z b) (haz : a < z) (hzb : z < b)
    (hq0 : 0 < q) (hq1 : q < 1) (h0 : bal f q a b = 0) :
    f a < f ((1 - q) * a + q * b) ∧ f b < f ((1 - q) * a + q * b) := by
  obtain ⟨h1, h2⟩ := h
  have hab := haz.trans hzb
  set t := (1 - q) * a + q * b with ht
  have q1 : 0 < 1 - q := by linarith
  have e1 : t - a = q * (b - a) := by rw [ht]; ring
  have e2 : b - t = (1 - q) * (b - a) := by rw [ht]; ring
  have at' : a < t := by nlinarith [mul_pos hq0 (sub_pos.2 hab)]
  have tb : t < b := by nlinarith [mul_pos q1 (sub_pos.2 hab)]
  have ii (x y : ℝ) : IntervalIntegrable f volume x y := hc.intervalIntegrable _ _
  -- it is not possible that `f` is lower than `f t` on one side and higher on the other
  have no1 (k1 : ∀ x ∈ Ioo a t, f x < f t) (k2 : ∀ x ∈ Icc t b, f t ≤ f x) : False := by
    have i1 := intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegrable_const (c := f t)).sub (ii a t)) (fun x hx => sub_pos.2 (k1 x hx)) at'
    have i2 := intervalIntegral.integral_mono_on tb.le intervalIntegrable_const (ii t b) k2
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii _ _),
      intervalIntegral.integral_const, smul_eq_mul, e1] at i1
    rw [intervalIntegral.integral_const, smul_eq_mul, e2] at i2
    have j1 := mul_pos q1 i1
    have j2 := mul_le_mul_of_nonneg_left i2 hq0.le
    unfold bal at h0
    rw [← ht] at h0
    linarith
  have no2 (k1 : ∀ x ∈ Icc a t, f t ≤ f x) (k2 : ∀ x ∈ Ioo t b, f x < f t) : False := by
    have i1 := intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegrable_const (c := f t)).sub (ii t b)) (fun x hx => sub_pos.2 (k2 x hx)) tb
    have i2 := intervalIntegral.integral_mono_on at'.le intervalIntegrable_const (ii a t) k1
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ii _ _),
      intervalIntegral.integral_const, smul_eq_mul, e2] at i1
    rw [intervalIntegral.integral_const, smul_eq_mul, e1] at i2
    have j1 := mul_pos hq0 i1
    have j2 := mul_le_mul_of_nonneg_left i2 q1.le
    unfold bal at h0
    rw [← ht] at h0
    linarith
  rcases le_total t z with htz | htz
  · have ka (x) (hx : x ∈ Ico a t) : f x < f t :=
      h1 ⟨hx.1, hx.2.le.trans htz⟩ ⟨at'.le, htz⟩ hx.2
    refine ⟨ka a ⟨le_rfl, at'⟩, ?_⟩
    by_contra! hb
    refine no1 (fun x hx => ka x ⟨hx.1.le, hx.2⟩) fun x hx => ?_
    rcases le_total x z with hxz | hxz
    · exact h1.monotoneOn ⟨at'.le, htz⟩ ⟨at'.le.trans hx.1, hxz⟩ hx.1
    · exact hb.trans (h2.antitoneOn ⟨hxz, hx.2⟩ ⟨hzb.le, le_rfl⟩ hx.2)
  · have kb (x) (hx : x ∈ Ioc t b) : f x < f t :=
      h2 ⟨htz, tb.le⟩ ⟨htz.trans hx.1.le, hx.2⟩ hx.1
    refine ⟨?_, kb b ⟨tb, le_rfl⟩⟩
    by_contra! ha
    refine no2 (fun x hx => ?_) fun x hx => kb x ⟨hx.1, hx.2.le⟩
    rcases le_total x z with hxz | hxz
    · exact ha.trans (h1.monotoneOn ⟨le_rfl, haz.le⟩ ⟨hx.1, hxz⟩ hx.1)
    · exact h2.antitoneOn ⟨hxz, hx.2.trans tb.le⟩ ⟨htz, tb.le⟩ hx.2

/-- A function with a positive derivative at each zero is not zero at both ends. -/
theorem not_two_zeros {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, g x = 0 → 0 < g' x) (h0 : g 0 = 0) : g 1 ≠ 0 := by
  intro h1
  have key := image_le_of_deriv_right_lt_deriv_boundary (f := fun x => -g x) (f' := fun x => -g' x)
    (B := fun _ => 0) (B' := fun _ => 0) (a := 0) (b := 1)
    (fun x _ => (hg x).neg.continuousAt.continuousWithinAt)
    (fun x _ => (hg x).neg.hasDerivWithinAt) (by simp [h0]) (fun x => hasDerivAt_const x 0)
    fun x hx hx' => by simpa using h x (Ico_subset_Icc_self hx) (neg_eq_zero.1 hx')
  have pos := h 1 ⟨zero_le_one, le_rfl⟩ h1
  have hs := (hasDerivAt_iff_tendsto_slope.1 (hg 1)).mono_left
    (nhdsWithin_mono 1 (show Iio 1 ⊆ {(1 : ℝ)}ᶜ from fun t ht => ne_of_lt ht))
  obtain ⟨t, ht, ht'⟩ := ((hs.eventually_const_lt pos).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  have : -g t ≤ 0 := key ⟨ht'.1.le, ht'.2.le⟩
  rw [slope_def_field, h1, div_pos_iff] at ht
  rcases ht with ht | ht
  · linarith [ht.2, ht'.2]
  · linarith [ht.1]

theorem bal_eq (hc : Continuous f) (q a b : ℝ) : bal f q a b =
    (∫ x in (0 : ℝ)..(1 - q) * a + q * b, f x) - (1 - q) * (∫ x in (0 : ℝ)..a, f x) -
      q * ∫ x in (0 : ℝ)..b, f x := by
  have ii (x y : ℝ) : IntervalIntegrable f volume x y := hc.intervalIntegrable _ _
  rw [bal, ← intervalIntegral.integral_interval_sub_left (ii 0 _) (ii 0 a),
    ← intervalIntegral.integral_interval_sub_left (ii 0 b) (ii 0 _)]
  ring

/-- **The balance does not stay zero.** Case of a maximum. -/
theorem Peak.balance_moves (hc : Continuous f) (ha : a ≤ a') (hb : b ≤ b') (hne : a < a' ∨ b < b')
    (h : Peak f a z b') (haz : a' < z) (hzb : z < b) (hq0 : 0 < q) (hq1 : q < 1)
    (h0 : bal f q a b = 0) : bal f q a' b' ≠ 0 := by
  let l : ℝ → ℝ := fun s => a + s * (a' - a)
  let r : ℝ → ℝ := fun s => b + s * (b' - b)
  let F : ℝ → ℝ := fun y => ∫ x in (0 : ℝ)..y, f x
  have dF (y : ℝ) : HasDerivAt F (f y) y := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have dl (s : ℝ) : HasDerivAt l (a' - a) s :=
    (((hasDerivAt_id s).mul_const (a' - a)).const_add a).congr_deriv (one_mul _)
  have dr (s : ℝ) : HasDerivAt r (b' - b) s :=
    (((hasDerivAt_id s).mul_const (b' - b)).const_add b).congr_deriv (one_mul _)
  have dt (s : ℝ) : HasDerivAt (fun s => (1 - q) * l s + q * r s)
      ((1 - q) * (a' - a) + q * (b' - b)) s := ((dl s).const_mul _).fun_add ((dr s).const_mul _)
  have dg (s : ℝ) : HasDerivAt (fun s => bal f q (l s) (r s))
      ((1 - q) * (a' - a) * (f ((1 - q) * l s + q * r s) - f (l s)) +
        q * (b' - b) * (f ((1 - q) * l s + q * r s) - f (r s))) s := by
    have := (((dF _).comp s (dt s)).fun_sub (((dF _).comp s (dl s)).const_mul (1 - q))).fun_sub
      (((dF _).comp s (dr s)).const_mul q)
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    exact bal_eq hc q (l s) (r s)
  have := not_two_zeros dg (fun s hs h0 => ?_) (by simpa [l, r] using h0)
  · simpa [l, r] using this
  have a0 := sub_nonneg.2 ha
  have b0 := sub_nonneg.2 hb
  have l1 : a ≤ l s := by simp only [l]; nlinarith [mul_nonneg hs.1 a0]
  have l2 : l s < z := by
    have : s * (a' - a) ≤ 1 * (a' - a) := by gcongr; exact hs.2
    simp only [l]; linarith
  have r1 : z < r s := by simp only [r]; nlinarith [mul_nonneg hs.1 b0]
  have r2 : r s ≤ b' := by
    have : s * (b' - b) ≤ 1 * (b' - b) := by gcongr; exact hs.2
    simp only [r]; linarith
  obtain ⟨v1, v2⟩ := Peak.values hc (a := l s) (b := r s)
    ⟨h.1.mono (Icc_subset_Icc l1 le_rfl), h.2.mono (Icc_subset_Icc le_rfl r2)⟩ l2 r1 hq0 hq1 h0
  have q1 : 0 < 1 - q := by linarith
  have w1 := sub_pos.2 v1
  have w2 := sub_pos.2 v2
  rcases hne with hne | hne
  · have := sub_pos.2 hne
    have k1 := mul_pos (mul_pos q1 this) w1
    have k2 := mul_nonneg (mul_nonneg hq0.le b0) w2.le
    linarith
  · have := sub_pos.2 hne
    have k1 := mul_nonneg (mul_nonneg q1.le a0) w1.le
    have k2 := mul_pos (mul_pos hq0 this) w2
    linarith

theorem bal_neg (f : ℝ → ℝ) (q a b : ℝ) : bal (fun x => -f x) q a b = -bal f q a b := by
  simp only [bal, intervalIntegral.integral_neg]; ring

end UniqueKnots
