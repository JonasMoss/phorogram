module
public import GridCounts.ConeFit

/-!
# A single path event for all nearby targets

In oracle/notes/ratio-one-general.md, §3, Lemma 1, the reference event must
be chosen before the pilot. Constants below are in the normalized units of
the spike. The drift allowance is uniform near the spike and grows
quadratically in the distant guards. In the cone we use an increment bound
proportional to distance, even for two neighbouring grid sites.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- The cumulative error after removing the tangent at the origin. -/
def targetDrift (f q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in (0:ℝ)..x, q z - f z - (q 0 - f 0)

structure SmallDrift (D : ℝ → ℝ) : Prop where
  zero : D 0 = 0
  inc : ∀ a b : ℝ, |D b - D a| ≤ (1+|a|+|b|)*|b-a|/10^26

variable {S : Set ℝ} {Y D f q : ℝ → ℝ} {t a b : ℝ}

/-- Increment control is enough. The pilot and the true density can have
arbitrarily different heights at the origin. -/
theorem targetDrift_small (hf : Continuous f) (hq : Continuous q)
    (h : ∀ a b : ℝ, |(q b - q a) - (f b - f a)| ≤ |b-a|/10^26) :
    SmallDrift (targetDrift f q) := by
  refine ⟨by simp [targetDrift], ?_⟩
  intro a b
  have hc : Continuous (fun z => q z - f z - (q 0 - f 0)) :=
    (hq.sub hf).sub continuous_const
  unfold targetDrift
  rw [intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hnorm (z : ℝ) (hz : z ∈ uIoc a b) :
      ‖q z - f z - (q 0 - f 0)‖ ≤ (1+|a|+|b|)/10^26 := by
    have hz' : |z| ≤ 1+|a|+|b| := by
      apply abs_le.mpr
      rcases mem_uIoc.mp hz with ⟨hl,hr⟩|⟨hl,hr⟩ <;>
        constructor <;> linarith [le_abs_self a, le_abs_self b, neg_le_abs a,
          neg_le_abs b, abs_nonneg a, abs_nonneg b]
    rw [Real.norm_eq_abs, show q z - f z - (q 0 - f 0) = (q z - q 0) - (f z - f 0) by ring]
    have hb := h 0 z
    rw [sub_zero] at hb
    exact hb.trans (div_le_div_of_nonneg_right hz' (by norm_num))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [Real.norm_eq_abs, div_mul_eq_mul_div] at hi
  exact hi

namespace SmallDrift

private theorem local_bound (h : SmallDrift D) (ha : |a| ≤ 257) (hb : |b| ≤ 257) :
    |D b-D a| ≤ 515*|b-a|/10^26 := by
  exact (h.inc a b).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) (by norm_num))

private theorem small (h : SmallDrift D) (ha : a ∈ Icc (-256) 257) :
    |D a| ≤ 1/10^20 := by
  have hab : |a| ≤ 257 := abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
  have hs := h.local_bound (a := 0) (by norm_num) hab
  rw [h.zero, sub_zero, sub_zero] at hs
  linarith

private theorem near_tip (h : SmallDrift D)
    (ha : |a-1/2| ≤ 1/10^11) (hb : |b-1/2| ≤ 1/10^11) :
    D b - D a ≤ |b-a| := by
  have one {z : ℝ} (hz : |z-1/2| ≤ 1/10^11) : |z| ≤ 257 := by
    rw [abs_le] at hz ⊢
    constructor <;> linarith
  apply (le_abs_self _).trans
  exact (h.local_bound (one ha) (one hb)).trans (by linarith [abs_nonneg (b-a)])

private theorem far (h : SmallDrift D) (ha : |a+128| ≤ 1 ∨ |a-129| ≤ 1) (b : ℝ) :
    |D b-D a| ≤ |b-a| + (b-a)^2/1000 := by
  have ha' : |a| ≤ 130 := by
    rcases ha with hl|hr
    · rw [abs_le] at hl ⊢
      constructor <;> linarith
    · rw [abs_le] at hr ⊢
      constructor <;> linarith
  have ht : 1+|a|+|b| ≤ 261+|b-a| := by linarith [abs_sub_abs_le_abs_sub b a]
  have hm := mul_le_mul_of_nonneg_right ht (abs_nonneg (b-a))
  rw [add_mul, add_mul (261:ℝ), ← sq, sq_abs] at hm
  linarith only [h.inc a b, hm, abs_nonneg (b-a), sq_nonneg (b-a)]

end SmallDrift

/-- All inequalities here involve only the centred reference path Y. In
particular neither the pilot nor the price chooses the site t. The allowed
tip height is between 1.001 and 1.009 times 10⁻⁵. -/
structure SpikeShape (S : Set ℝ) (Y : ℝ → ℝ) (t : ℝ) : Prop where
  site : t ∈ S
  centre : |t-1/2| ≤ 1/10^11
  low : 1001/10^8 ≤ Y t
  high : Y t ≤ 1009/10^8
  buffer : ∀ z ∈ S, z ∈ buffers → |Y z| ≤ 1/10^19
  floor : ∀ z ∈ S, z ∈ Icc (-256) 257 → -(1/10^6) ≤ Y z
  wall : ∀ z ∈ S, 1/10^11 < z → z < 1-1/10^11 → |z-1/2| ≤ 1/10^11 ∨ 6 ≤ Y z

/-- The shape, sharp cone and distant guards together force the tip. -/
structure ReferenceSpike (S : Set ℝ) (Y : ℝ → ℝ) (t : ℝ) : Prop extends SpikeShape S Y t where
  cone : ∀ z ∈ S, |z-1/2| ≤ 1/10^11 → Y t + 300001 * |z-t| ≤ Y z
  guard : ∀ r ∈ S, (|r+128| ≤ 1 ∨ |r-129| ≤ 1) →
    ∀ z ∈ S, |Y z - Y r| ≤ 32 + |z-r|

/-- The same tip and the same guard sites work after every allowed change
of target. No separation assumption is needed between grid sites. -/
theorem ReferenceSpike.stable (e : ReferenceSpike S Y t) (d : SmallDrift D) :
    Spike S (Y-D) t ∧ Guards S (Y-D) := by
  have ht : t ∈ Icc (-256) 257 := by
    have he := abs_le.mp e.centre
    constructor <;> linarith
  have hd := abs_le.mp (d.small ht)
  refine ⟨⟨e.site, e.centre, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [Pi.sub_apply]
    linarith [e.low]
  · simp only [Pi.sub_apply]
    linarith [e.high]
  · intro z hz hb
    have hm : z ∈ Icc (-256) 257 := by
      rcases hb with h|h <;> constructor <;> linarith [h.1,h.2]
    exact (abs_sub (Y z) (D z)).trans (by linarith [e.buffer z hz hb, d.small hm])
  · intro z hz hm
    simp only [Pi.sub_apply]
    linarith [e.floor z hz hm, (abs_le.mp (d.small hm)).2]
  · intro z hz hl hr
    rcases e.wall z hz hl hr with hc|hw
    · exact Or.inl hc
    right
    have hm : z ∈ Icc (-256) 257 := ⟨by linarith, by linarith⟩
    simp only [Pi.sub_apply]
    linarith [(abs_le.mp (d.small hm)).2]
  · intro z hz hc
    simp only [Pi.sub_apply]
    linarith only [e.cone z hz hc, d.near_tip e.centre hc]
  · intro r hr hm z hz
    simp only [Pi.sub_apply]
    rw [show Y z - D z - (Y r - D r) = (Y z-Y r) - (D z-D r) by ring]
    exact (abs_sub _ _).trans (by linarith only [e.guard r hr hm z hz, d.far hm z])

/-- Put both target functions in the same narrow band of slopes. This
implies the geometric path conditions as well as the separate slope
condition used in the cost comparisons. Both slope signs are allowed. -/
theorem ReferenceSpike.targets (e : ReferenceSpike S Y t)
    (hf : Continuous f) (hq : Continuous q) {s : ℝ} (hs : |s| = 1)
    (hf' : ∀ a b : ℝ, |f b - f a - s*(b-a)| ≤ |b-a|/10^27)
    (hq' : ∀ a b : ℝ, |q b - q a - s*(b-a)| ≤ |b-a|/10^27) :
    NearLine q ∧ Spike S (Y-targetDrift f q) t ∧ Guards S (Y-targetDrift f q) := by
  refine ⟨⟨hq, s, hs, fun a b => ?_⟩, e.stable (targetDrift_small hf hq ?_)⟩
  · linarith only [hq' a b, abs_nonneg (b-a)]
  · intro a b
    refine (abs_sub_le (q b-q a) (s*(b-a)) (f b-f a)).trans ?_
    rw [abs_sub_comm (s*(b-a))]
    linarith only [hf' a b, hq' a b, abs_nonneg (b-a)]

private theorem tilt_cost (W : ℝ → ℝ) (c price : ℝ) (x : ℕ → ℝ) (n : ℕ)
    (hi : ∀ i < n, x i < x (i+1)) :
    pathCost (fee (fun z => W z + c*z) q price) x 0 n =
      pathCost (fee W q price) x 0 n +
        ((2*c*W (x n) + c^2*x n) - (2*c*W (x 0) + c^2*x 0)) := by
  let g (i : ℕ) := 2*c*W (x i) + c^2*x i
  have he (i : ℕ) (hi' : i ∈ Finset.Ico 0 n) :
      fee (fun z => W z + c*z) q price (x i) (x (i+1)) =
        fee W q price (x i) (x (i+1)) + (g (i+1)-g i) := by
    have hn := sub_ne_zero.mpr (hi i (Finset.mem_Ico.mp hi').2).ne'
    unfold fee energy g
    field_simp
    ring
  unfold pathCost
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, Finset.sum_Ico_sub g (Nat.zero_le n)]

/-- Removing the affine term in the drift changes all path costs by the
same endpoint correction. The bin price is unchanged. -/
theorem BestPath.center_target {x : ℕ → ℝ} {n : ℕ} {price : ℝ}
    (hx : BestPath S (fee (fun z => Y z - ∫ u in (0:ℝ)..z, q u - f u) q price) x n)
    (hf : Continuous f) (hq : Continuous q) :
    BestPath S (fee (Y - targetDrift f q) q price) x n := by
  let W (z : ℝ) := Y z - ∫ u in (0:ℝ)..z, q u - f u
  let c := q 0 - f 0
  have he : Y - targetDrift f q = fun z => W z + c*z := by
    funext z
    simp only [Pi.sub_apply, targetDrift, W, c]
    have hc : Continuous (fun u => q u - f u) := hq.sub hf
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [he]
  refine ⟨hx.mem, hx.inc, ?_⟩
  intro y m hl hr hm hi
  rw [tilt_cost W c price x n hx.inc, tilt_cost W c price y m hi, hl, hr]
  exact add_le_add_left (hx.best y m hl hr hm hi) _

end OracleCount.GridCone
