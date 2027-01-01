import TameRate.Places

/-! # A density near its special places

Let `Scaled f E r K`. Near a pole p the set `zone` has the points x with |x-p| f(x) ≤ t. Without it f has simple bounds
on the points z with |z-x| ≤ |x-p|/2 (`Scaled.env`), and near p (`Scaled.near`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {f : ℝ → ℝ} {E : Finset ℝ} {s : Bool} {p r K t x y z : ℝ} {m : ℕ}

def zone (f : ℝ → ℝ) (E : Finset ℝ) (r K t : ℝ) : Set ℝ := {x | ∃ p ∈ E, ∃ s, PoleAt f s p r K⁻¹ ∧
  x ∈ Ioo (lft s p 0 r) (rgt s p 0 r) ∧ |x-p| * f x ≤ t}

theorem zone_meas (hf : Measurable f) : MeasurableSet (zone f E r K t) := by
  have e : zone f E r K t = ⋃ p ∈ E, ⋃ s, {x | PoleAt f s p r K⁻¹ ∧ x ∈ Ioo (lft s p 0 r) (rgt s p 0 r) ∧
      |x-p| * f x ≤ t} := by ext x; simp [zone]
  rw [e]
  refine E.measurableSet_biUnion fun p _ => MeasurableSet.iUnion fun s => ?_
  refine (MeasurableSet.const _).inter (measurableSet_Ioo.inter (measurableSet_le (f := fun x => |x-p| * f x) ?_ measurable_const))
  exact (measurable_id.sub_const p).abs.mul hf

theorem pt_abs (hy : 0 ≤ y) : |pt s p y - p| = y := by cases s <;> simp [pt, abs_of_nonneg hy]

theorem pt_side (h : pt s p y = pt s' p z) (hy : 0 < y) (hz : 0 < z) : s = s' ∧ y = z := by
  cases s <;> cases s' <;> simp [pt] at h ⊢ <;> linarith

theorem abs_rpow_half (hy : 0 < y) (hz : y/2 ≤ z) : z^(-(1/5):ℝ) ≤ 2*y^(-(1/5):ℝ) := by
  have h2 : (2:ℝ)^(1/5:ℝ) ≤ 2 := by
    nth_rewrite 2 [← Real.rpow_one 2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  calc _ ≤ (y/2)^(-(1/5):ℝ) := Real.rpow_le_rpow_of_nonpos (by linarith) hz (by norm_num)
    _ = 2^(1/5:ℝ) * y^(-(1/5):ℝ) := by
      rw [Real.div_rpow hy.le (by norm_num), Real.rpow_neg (x := 2) (by norm_num)]; field_simp
    _ ≤ _ := by gcongr

namespace Scaled

/-- The side of x. -/
theorem side (h : Scaled f E r K) (hp : p ∈ E) (hx : x ∈ Ioo (0:ℝ) 1) (h0 : 0 < |x-p|) (h1 : |x-p| < r) :
    ∃ s, x = pt s p |x-p| ∧ (¬ PoleAt f s p r K⁻¹ ∧ Mild f s p r K ∨ PoleAt f s p r K⁻¹) := by
  have key {s} (h : Mild f s p r K ∨ PoleAt f s p r K⁻¹) : ¬ PoleAt f s p r K⁻¹ ∧ Mild f s p r K ∨ PoleAt f s p r K⁻¹ := by
    tauto
  have hu := h.unit p hp
  have hr := h.pos
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp h0)) with h2 | h2
  · have h3 : 4*r ≤ |p-0| := h.sep p hp 0 h.zero (by linarith [hx.1])
    rw [sub_zero, abs_of_nonneg hu.1] at h3
    refine ⟨false, by rw [abs_of_neg (by linarith)]; simp [pt], key (h.kind p hp _ ?_ ?_)⟩
    · simp [lft]; linarith
    · simpa [rgt] using hu.2
  · have h3 : 4*r ≤ |p-1| := h.sep p hp 1 h.one (by linarith [hx.2])
    rw [abs_of_nonpos (by linarith [hu.2])] at h3
    refine ⟨true, by rw [abs_of_pos (by linarith)]; simp [pt], key (h.kind p hp _ ?_ ?_)⟩
    · simpa [lft] using hu.1
    · simp [rgt]; linarith

/-- Only the nearest point of E matters. -/
theorem uniq (h : Scaled f E r K) (hp : p ∈ E) (hy : y ∈ Ioo 0 r) (hx : pt s p y ∈ zone f E r K t) :
    PoleAt f s p r K⁻¹ ∧ y * f (pt s p y) ≤ t := by
  obtain ⟨q, hq, s', h1, h2, h3⟩ := hx
  obtain ⟨z, hz, e⟩ := exists_pt h2
  have hpq : p = q := by
    by_contra hne
    have h4 := h.sep p hp q hq hne
    have h5 : |p-q| ≤ |pt s p y - p| + |pt s p y - q| := by
      rw [abs_sub_comm (pt s p y) p]; exact abs_sub_le _ _ _
    rw [e, pt_abs hz.1.le, ← e, pt_abs hy.1.le] at h5
    linarith [hy.2, hz.2, h.pos]
  subst hpq
  obtain ⟨rfl, rfl⟩ := pt_side e hy.1 hz.1
  rw [pt_abs hy.1.le] at h3
  exact ⟨h1, h3⟩

theorem mem_zone (hp : p ∈ E) (h1 : PoleAt f s p r K⁻¹) (hy : y ∈ Ioo 0 r) (h2 : y * f (pt s p y) ≤ t) :
    pt s p y ∈ zone f E r K t := ⟨p, hp, s, h1, pt_mem.mpr hy, by rwa [pt_abs hy.1.le]⟩

/-- On the zone f² is the smaller term in Mₙ. -/
theorem zone_low (h : Scaled f E r K) (ht : 0 ≤ t) (hm : 0 < m) (htm : t ≤ 1/(m:ℝ)) (hx : x ∈ zone f E r K t) :
    f x ^ 2 ≤ K * low f m x := by
  obtain ⟨p, hp, s, h1, h2, h3⟩ := hx
  obtain ⟨y, hy, rfl⟩ := exists_pt h2
  rw [pt_abs hy.1.le] at h3
  have h4 := h1.low_near hy ht htm hm h3
  have hK : 0 < K := zero_lt_one.trans_le h.one_le
  rwa [inv_mul_le_iff₀ hK] at h4

/-- The points z near x. -/
theorem shift (hz : |z - pt s p y| ≤ y/2) : ∃ w, z = pt s p w ∧ y/2 ≤ w ∧ w ≤ 3/2*y := by
  have h1 := abs_le.mp hz
  cases s
  · exact ⟨p-z, by simp [pt], by simp [pt] at h1; linarith, by simp [pt] at h1; linarith⟩
  · exact ⟨z-p, by simp [pt], by simp [pt] at h1; linarith, by simp [pt] at h1; linarith⟩

/-- **Bounds on the points near x.** -/
theorem env (h : Scaled f E r K) (ht : 0 ≤ t) (hm : 0 < m) (htm : t ≤ 1/(m:ℝ)) (hf : ∀ x, 0 ≤ f x) (hp : p ∈ E)
    (hx : x ∈ Ioo (0:ℝ) 1) (h0 : 0 < |x-p|) (h1 : |x-p| < r/2) (hxz : x ∉ zone f E r K t) :
    ∃ F, 0 < F ∧ (∀ z, |z-x| ≤ |x-p|/2 → DifferentiableAt ℝ f z ∧ f z ≤ F ∧ |x-p| * |deriv f z| ≤ F) ∧
      ((∃ z, |z-x| ≤ |x-p|/2 ∧ z ∈ zone f E r K t) → |x-p| *F ≤ 16*t) ∧
      (t*(F^2/|x-p|))^(2/3:ℝ) ≤ 16*K*low f m x + 16*K^2*(t^(2/3:ℝ) * |x-p|^(-(14/15):ℝ)) := by
  have hK := h.one_le
  have hK0 : 0 < K := by linarith
  have hr := h.pos
  obtain ⟨s, e, hk⟩ := h.side hp hx h0 (by linarith)
  set y := |x-p|
  have hyr : y ∈ Ioo 0 r := ⟨h0, by linarith⟩
  have hl := low_nonneg hf m x
  have hw : 0 ≤ t^(2/3:ℝ) * y^(-(14/15):ℝ) := by positivity
  have p16 : (16:ℝ)^(2/3:ℝ) ≤ 16 := by
    nth_rewrite 2 [← Real.rpow_one 16]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rcases hk with ⟨hn, hk⟩ | hk
  · have hY : 0 < y^(-(1/5):ℝ) := by positivity
    refine ⟨4*K*y^(-(1/5):ℝ), by positivity, fun z hz => ?_, ?_, ?_⟩
    · rw [e] at hz
      obtain ⟨w, rfl, w1, w2⟩ := shift hz
      obtain ⟨a1, a2, a3⟩ := hk w ⟨by linarith, by linarith⟩
      have a4 := mul_le_mul_of_nonneg_left (abs_rpow_half h0 w1) hK0.le
      have a5 : y * |deriv f (pt s p w)| ≤ 2 * (w * |deriv f (pt s p w)|) := by
        rw [← mul_assoc]; gcongr; linarith
      have : 0 < K*y^(-(1/5):ℝ) := by positivity
      exact ⟨a1, by linarith, by linarith⟩
    · rintro ⟨z, hz, hz2⟩
      rw [e] at hz
      obtain ⟨w, rfl, w1, w2⟩ := shift hz
      have hw : w ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
      exact absurd (h.uniq hp hw hz2).1 hn
    · have e1 : t*((4*K*y^(-(1/5):ℝ))^2/y) = 16*K^2*(t*y^(-(7/5):ℝ)) := by
        have : y^(-(7/5):ℝ) = y^(-(1/5):ℝ)*y^(-(1/5):ℝ)*y^(-1:ℝ) := by
          rw [← Real.rpow_add h0, ← Real.rpow_add h0]; norm_num
        rw [this, Real.rpow_neg_one]; ring
      have e2 : (16*K^2)^(2/3:ℝ) ≤ 16*K^2 := by
        nth_rewrite 2 [← Real.rpow_one (16*K^2)]
        exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
      rw [e1, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow ht (by positivity), ← Real.rpow_mul h0.le,
        show (-(7/5) * (2/3) : ℝ) = -(14/15) by norm_num]
      have : 0 ≤ 16*K*low f m x := by positivity
      have := mul_le_mul_of_nonneg_right e2 hw
      linarith
  · have hF := hk.fpos y hyr
    rw [← e] at hF
    have hyt : t < y * f x := by
      by_contra! hc
      exact hxz (by rw [e]; exact mem_zone hp hk hyr (by rwa [← e]))
    have cmp {w} (w1 : y/2 ≤ w) (w2 : w ≤ 3/2*y) : f (pt s p w) ≤ 2*f x ∧ f x ≤ 2*f (pt s p w) := by
      rw [e]
      rcases le_total w y with hw | hw
      · exact hk.double (by linarith) hw hyr.2 (by linarith)
      · exact (hk.double h0 hw (by linarith) (by linarith)).symm
    refine ⟨4*f x, by positivity, fun z hz => ?_, ?_, ?_⟩
    · rw [e] at hz
      obtain ⟨w, rfl, w1, w2⟩ := shift hz
      have hw : w ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
      have a3 := (hk.slope w hw).2
      have a5 : y * |deriv f (pt s p w)| ≤ 2 * (w * |deriv f (pt s p w)|) := by
        rw [← mul_assoc]; gcongr; linarith
      have := (cmp w1 w2).1
      exact ⟨hk.diff w hw, by linarith, by linarith⟩
    · rintro ⟨z, hz, hz2⟩
      rw [e] at hz
      obtain ⟨w, rfl, w1, w2⟩ := shift hz
      have hw : w ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
      obtain ⟨-, b2⟩ := h.uniq hp hw hz2
      have b3 := (cmp w1 w2).2
      have b4 : y/2 * (f x/2) ≤ w * f (pt s p w) := mul_le_mul w1 (by linarith) (by linarith) (by linarith)
      nlinarith
    · have h5 := hk.low_far hyr ht htm hm (by rw [← e]; exact hyt.le)
      rw [← e, inv_mul_le_iff₀ hK0] at h5
      have e1 : t*((4*f x)^2/y) = 16*(t*(f x^2/y)) := by ring
      rw [e1, Real.mul_rpow (by norm_num) (by positivity)]
      have h6 : 0 ≤ (t*(f x^2/y))^(2/3:ℝ) := by positivity
      have h7 : 0 ≤ 16*K^2*(t^(2/3:ℝ) * y^(-(14/15):ℝ)) := by positivity
      calc _ ≤ 16 * (t*(f x^2/y))^(2/3:ℝ) := mul_le_mul_of_nonneg_right p16 h6
        _ ≤ 16 * (K * low f m x) := by gcongr
        _ ≤ _ := by linarith

/-- **Near a place.** -/
theorem near (h : Scaled f E r K) (hS : SDens f) (hp : p ∈ E) : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Y : ℝ, 0 < Y ∧
    (∀ m : ℕ, 0 < m → t ≤ 1/(m:ℝ) → t^2/Y ≤ 2*K*(∫ x in (0:ℝ)..1, low f m x) + t^2/r) ∧
    (∀ x ∈ Ioo (0:ℝ) 1, 0 < |x-p| → |x-p| < r → x ∉ zone f E r K t →
      f x ^ 2 ≤ t^2/Y^2 + K^2*|x-p|^(-(2/5):ℝ)) ∧
    ∀ x ∈ Ioo (0:ℝ) 1, 0 < |x-p| → |x-p| < r/2 → x ∈ zone f E r K t → ∃ Y', |x-p| ≤ Y' ∧ Y ≤ Y' ∧
      ∀ z, |z-x| ≤ |x-p|/2 → z ∉ zone f E r K t → f z ≤ t/Y' := by
  have hK := h.one_le
  have hK0 : 0 < K := by linarith
  have hr := h.pos
  have one : ∀ s ∈ (Finset.univ : Finset Bool), ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Y : ℝ, 0 < Y ∧ Y ≤ r ∧
      (∀ m : ℕ, 0 < m → t ≤ 1/(m:ℝ) → t^2/Y ≤ K*(∫ x in (0:ℝ)..1, low f m x) + t^2/r) ∧
      (PoleAt f s p r K⁻¹ → Y ∈ Ioo 0 r ∧ Y * f (pt s p Y) = t) := by
    intro s _
    have hI (m : ℕ) : 0 ≤ ∫ x in (0:ℝ)..1, low f m x := low_int_nonneg hS m zero_le_one
    by_cases hk : PoleAt f s p r K⁻¹
    · filter_upwards [hk.cross hS] with t ⟨Y, hY, e, h1⟩
      refine ⟨Y, hY.1, hY.2.le, fun m hm htm => ?_, fun _ => ⟨hY, e⟩⟩
      have h2 := h1 m hm htm
      rw [inv_mul_le_iff₀ hK0] at h2
      have : 0 ≤ t^2/r := by positivity
      linarith
    · exact Eventually.of_forall fun t => ⟨r, hr, le_rfl, fun m _ _ => by
        have := mul_nonneg hK0.le (hI m); linarith, fun h => absurd h hk⟩
  filter_upwards [(Finset.eventually_all _).mpr one, self_mem_nhdsWithin] with t ht ht0
  have ht0 : 0 < t := ht0
  have ht s := ht s (Finset.mem_univ s)
  choose Y Y0 Yr Y1 Y2 using ht
  set W := min (Y true) (Y false)
  have hW : 0 < W := lt_min (Y0 _) (Y0 _)
  have hWs (s) : W ≤ Y s := by cases s; exacts [min_le_right _ _, min_le_left _ _]
  have hI (m : ℕ) : 0 ≤ ∫ x in (0:ℝ)..1, low f m x := low_int_nonneg hS m zero_le_one
  -- outside the zone, on the side s
  have out {s y} (hk : PoleAt f s p r K⁻¹) (hy : y ∈ Ioo 0 r) (hz : pt s p y ∉ zone f E r K t) :
      f (pt s p y) ≤ t/Y s ∧ Y s ≤ y := by
    obtain ⟨a1, a2⟩ := Y2 s hk
    have a3 : t < y * f (pt s p y) := by
      by_contra! hc; exact hz (mem_zone hp hk hy hc)
    have a4 : Y s ≤ y := by
      by_contra! hc
      have : y * f (pt s p y) ≤ Y s * f (pt s p (Y s)) := hk.up hy a1 hc.le
      linarith
    have a5 : f (pt s p y) ≤ f (pt s p (Y s)) := hk.falls a1 hy a4
    exact ⟨by rw [le_div_iff₀ (Y0 s)]; rw [← a2]; nlinarith [Y0 s], a4⟩
  refine ⟨W, hW, fun m hm htm => ?_, fun x hx h0 h1 hz => ?_, fun x hx h0 h1 hz => ?_⟩
  · have b1 := Y1 true m hm htm
    have b2 := Y1 false m hm htm
    have b3 := mul_nonneg hK0.le (hI m)
    rcases min_choice (Y true) (Y false) with e | e <;> simp only [W, e] <;> linarith
  · obtain ⟨s, e, hk⟩ := h.side hp hx h0 h1
    have c1 : 0 ≤ t^2/W^2 := by positivity
    have c2 : 0 ≤ K^2*|x-p|^(-(2/5):ℝ) := by positivity
    have hf := hS.nonneg x
    rcases hk with ⟨-, hk⟩ | hk
    · have a1 := (hk _ ⟨h0, h1⟩).2.1
      rw [← e] at a1
      have a2 : f x ^ 2 ≤ K^2*|x-p|^(-(2/5):ℝ) := by
        calc _ ≤ (K*|x-p|^(-(1/5):ℝ))^2 := by gcongr
          _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast h0.le]; norm_num
      linarith
    · have a1 := (out hk ⟨h0, h1⟩ (e ▸ hz)).1
      rw [← e] at a1
      have a2 : f x ^ 2 ≤ t^2/W^2 := by
        rw [← div_pow]
        have := div_le_div_of_nonneg_left ht0.le hW (hWs s)
        gcongr; linarith
      linarith
  · obtain ⟨s, e, -⟩ := h.side hp hx h0 (by linarith)
    have mx : |x-p| ∈ Ioo 0 r := ⟨h0, by linarith⟩
    have hz' := hz
    rw [e] at hz'
    obtain ⟨hk, b2⟩ := h.uniq hp mx hz'
    refine ⟨max |x-p| (Y s), le_max_left _ _, (hWs s).trans (le_max_right _ _), fun z hz1 hz2 => ?_⟩
    rw [e] at hz1
    obtain ⟨w, rfl, w1, w2⟩ := shift (hz1.trans (by rw [← e]))
    have hw : w ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
    rcases le_total |x-p| (Y s) with h3 | h3
    · rw [max_eq_right h3]; exact (out hk hw hz2).1
    · rw [max_eq_left h3, le_div_iff₀ h0]
      have h4 : |x-p| ≤ w := by
        by_contra! hc
        have : w * f (pt s p w) ≤ |x-p| * f (pt s p |x-p|) := hk.up hw mx hc.le
        exact hz2 (mem_zone hp hk hw (this.trans b2))
      have h5 : f (pt s p w) ≤ f (pt s p |x-p|) := hk.falls mx hw h4
      nlinarith

/-- For small t the zone is near E. -/
theorem zone_close (h : Scaled f E r K) : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ zone f E r K t, ∃ p ∈ E, |x-p| < r/4 := by
  have hr := h.pos
  have one : ∀ p ∈ E, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ (Finset.univ : Finset Bool), PoleAt f s p r K⁻¹ →
      t < r/4 * f (pt s p (r/4)) := fun p _ => (Finset.eventually_all _).mpr fun s _ => by
    by_cases hk : PoleAt f s p r K⁻¹
    · filter_upwards [Ioo_mem_nhdsGT (mul_pos (by linarith : 0 < r/4) (hk.fpos (r/4) ⟨by linarith, by linarith⟩))]
        with t ht _ using ht.2
    · exact Eventually.of_forall fun _ h => absurd h hk
  filter_upwards [(Finset.eventually_all E).mpr one] with t ht x ⟨p, hp, s, hk, hx, h3⟩
  refine ⟨p, hp, ?_⟩
  obtain ⟨y, hy, rfl⟩ := exists_pt hx
  rw [pt_abs hy.1.le] at h3 ⊢
  by_contra! hc
  have h4 : r/4 * f (pt s p (r/4)) ≤ y * f (pt s p y) := hk.up ⟨by linarith, by linarith⟩ hy hc
  linarith [ht p hp s (Finset.mem_univ s) hk]

end Scaled
end OracleCount.TameRate
