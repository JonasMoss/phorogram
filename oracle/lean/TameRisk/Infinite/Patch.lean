module

public import TameRisk.Interface

/-! # The limit of one block at a point with a derivative

`block_limit` is `BlockAt` of `SquareRisk.Lower.Factor` for a density that is only in L², at a point x with a
derivative. Near x the density is bounded. There is a bounded density g that is f near x and has the same mass on
each side. The best bins of a block near x have the same risk for f and for g, since the risk depends only on the
values of f on the block and on the distribution function at its mesh (`blockRisk_eq`). For g the limit is
`RoughRisk.slope_block`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk.Infinite
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk SquareRisk.Lower

variable {f g : ℝ → ℝ} {a b x M : ℝ} {n N m J : ℕ}

theorem BDens_sDens (h : BDens g M) : SDens g where
  meas := h.meas
  nonneg := h.nonneg
  sq a b := by
    refine (intervalIntegrable_const (c := M^2)).mono_fun
      (h.meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖g x ^ 2‖ ≤ ‖M ^ 2‖
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (h.nonneg x) (h.le x) 2
  mass := h.mass

/-- The best loss of a block, for a uniform sample that f transforms. -/
def uniOpt (f : ℝ → ℝ) (U : Fin n → ℝ) (N m J : ℕ) : ℝ := opt (fun i j =>
  n * (bias f (node N m J i) (node N m J j) + massErr (fun _ => 1) U (prim f (node N m J i))
    (prim f (node N m J j)) ^ 2 / (node N m J j - node N m J i))) m

/-- The risk of a block is a mean over a uniform sample. -/
theorem blockRisk_eq (h : SDens f) (hN : 0 < N) (hm : 0 < m) :
    blockRisk f n N m J = ∫ U, uniOpt f U N m J ∂iidLaw (densLaw fun _ => 1) n := by
  have hu := h.unif n
  have hU : Measurable fun U : Fin n → ℝ => uniOpt f U N m J :=
    measurable_opt_of fun i j _ _ => ((((measurable_massErr_left _ n _ _).pow_const
      2).div_const _).const_add _).const_mul _
  rw [← hu.map_eq, integral_map hu.measurable.aemeasurable hU.aestronglyMeasurable, blockRisk]
  refine integral_congr_ae ((h.ae_massErr n).mono fun X hX => ?_)
  refine opt_congr fun i j hij _ => ?_
  rw [h.cost_eq X hN hm J hij, hX]

/-- The risk of a block depends on f only through f on the block and the masses there. -/
theorem blockRisk_congr (hf : SDens f) (hg : SDens g) (hN : 0 < N) (hm : 0 < m)
    (he : ∀ y ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N), g y = f y ∧ prim g y = prim f y) :
    blockRisk f n N m J = blockRisk g n N m J := by
  rw [blockRisk_eq hf hN hm, blockRisk_eq hg hN hm]
  refine integral_congr_ae (ae_of_all _ fun U => opt_congr fun i j hij hj => ?_)
  have hz {i : ℕ} (hi : i ≤ m) : node N m J i ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N) :=
    ⟨node_ge_first _ _ _ _, node_le_last hm hi _ _⟩
  have hi := hz (hij.le.trans hj)
  have hj := hz hj
  have e : bias f (node N m J i) (node N m J j) = bias g (node N m J i) (node N m J j) := by
    unfold bias
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (node_mono _ _ _ hij.le)] at hy
    simp only [(he _ hi).2, (he _ hj).2, (he y ⟨hi.1.trans hy.1, hy.2.trans hj.2⟩).1]
  simp only [e, (he _ hi).2, (he _ hj).2]

/-- f on [a,b], and constant on each side with the same mass. -/
def patch (f : ℝ → ℝ) (a b y : ℝ) : ℝ :=
  if y < a then prim f a / a else if y ≤ b then f y else (1 - prim f b)/(1-b)

theorem patch_eq {y : ℝ} (hy : y ∈ Icc a b) : patch f a b y = f y := by
  rw [patch, ite_eq_right hy.1.not_gt, ite_eq_left hy.2]

/-- If f is bounded on [a,b] then there is a bounded density with the same values and masses there. -/
theorem patch_dens (h : SDens f) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hM : ∀ y ∈ Icc a b, f y ≤ M) :
    (∃ M', BDens (patch f a b) M') ∧ ∀ y ∈ Icc a b, prim (patch f a b) y = prim f y := by
  have hb' : 0 < 1-b := sub_pos.mpr hb
  have h1 : 0 ≤ prim f a := prim_zero.symm.trans_le (h.mono ha.le)
  have h2 : 0 ≤ 1 - prim f b := sub_nonneg.mpr ((h.mono hb.le).trans_eq h.prim_one)
  have hm : Measurable (patch f a b) := Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iic h.meas measurable_const)
  have h0 (y : ℝ) : 0 ≤ patch f a b y := by
    unfold patch; split_ifs
    exacts [div_nonneg h1 ha.le, h.nonneg y, div_nonneg h2 hb'.le]
  have hle (y : ℝ) : patch f a b y ≤ prim f a / a + |M| + (1 - prim f b)/(1-b) := by
    have e1 := div_nonneg h1 ha.le
    have e2 := div_nonneg h2 hb'.le
    have e3 := abs_nonneg M
    unfold patch; split_ifs with c1 c2
    · linarith
    · linarith [hM y ⟨not_lt.mp c1, c2⟩, le_abs_self M]
    · linarith
  have hi (c d : ℝ) : IntervalIntegrable (patch f a b) volume c d := by
    refine (intervalIntegrable_const (c := prim f a / a + |M| + (1 - prim f b)/(1-b))).mono_fun
      hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    refine (Real.norm_of_nonneg (h0 x)).trans_le ?_
    exact (hle x).trans (le_abs_self _)
  have i1 : ∫ y in (0:ℝ)..a, patch f a b y = prim f a := by
    have : ∫ y in (0:ℝ)..a, patch f a b y = ∫ _ in (0:ℝ)..a, prim f a / a := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume a] with y hy hy'
      rw [uIoc_of_le ha.le] at hy'
      rw [patch, ite_eq_left (hy'.2.lt_of_ne hy)]
    rw [this, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel₀ _ ha.ne']
  have i2 : ∀ y ∈ Icc a b, prim (patch f a b) y = prim f y := fun y hy => by
    have e : ∫ t in a..y, patch f a b t = ∫ t in a..y, f t :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hy.1] at ht; exact patch_eq ⟨ht.1, ht.2.trans hy.2⟩
    rw [← h.prim_sub] at e
    have := intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a y)
    rw [i1, e] at this
    change ∫ t in (0:ℝ)..y, patch f a b t = _
    linarith
  have i3 : ∫ y in b..1, patch f a b y = 1 - prim f b := by
    have : ∫ y in b..1, patch f a b y = ∫ _ in b..1, (1 - prim f b)/(1-b) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy => ?_)
      rw [uIoc_of_le hb.le] at hy
      rw [patch, ite_eq_right (hab.trans_lt hy.1).le.not_gt, ite_eq_right hy.1.not_ge]
    rw [this, intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel₀ _ hb'.ne']
  refine ⟨⟨_, hm, h0, hle, ?_⟩, i2⟩
  have e : ∫ y in (0:ℝ)..b, patch f a b y = prim f b := i2 b ⟨hab, le_rfl⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b 1), e, i3]
  ring

/-- **The limit of one block at a point with a derivative**, for a density in L². -/
theorem block_limit (h : SDens f) {T k : ℕ} (hT : 0 < T) (hk : 0 < k) (hx : x ∈ Ioo (0:ℝ) 1)
    (hd : DifferentiableAt ℝ f x) :
    Tendsto (fun n : ℕ => blockRisk f n (blocks T n) (T*k) ⌊(blocks T n:ℝ) * x⌋₊) atTop
      (𝓝 (modelRisk |deriv f x| (f x) (1/k) (T*k))) := by
  obtain ⟨r, hr, hrf⟩ := Metric.eventually_nhds_iff.mp
    ((hd.continuousAt.eventually_lt_const (lt_add_one (f x))).and (Ioo_mem_nhds hx.1 hx.2))
  have hs : 0 < r/2 := half_pos hr
  have hM (y : ℝ) (hy : y ∈ Icc (x-r/2) (x+r/2)) : f y < f x + 1 ∧ y ∈ Ioo (0:ℝ) 1 :=
    hrf (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hab : x-r/2 ≤ x+r/2 := by linarith
  obtain ⟨⟨M, hg⟩, hp⟩ := patch_dens h (hM _ (left_mem_Icc.mpr hab)).2.1 hab
    (hM _ (right_mem_Icc.mpr hab)).2.2 fun y hy => (hM y hy).1.le
  set g := patch f (x-r/2) (x+r/2)
  have hgf : g =ᶠ[𝓝 x] f := by
    filter_upwards [Icc_mem_nhds (show x-r/2 < x by linarith) (show x < x+r/2 by linarith)]
      with y hy using patch_eq hy
  have h1 := slope_block hg hT hk ⟨hx.1.le, hx.2⟩
    (slopeAt_of_hasDerivAt (hd.hasDerivAt.congr_of_eventuallyEq hgf))
  rw [hgf.eq_of_nhds] at h1
  refine h1.congr' ?_
  filter_upwards [(inv_blocks_tendsto hT).eventually_lt_const hs, eventually_gt_atTop 0]
    with n h2 hn
  have hN := blocks_pos hT hn
  refine (blockRisk_congr h (BDens_sDens hg) hN (Nat.mul_pos hT hk) fun y hy => ?_).symm
  have h3 := abs_le.mp ((block_dist hx.1.le hN hy).trans h2.le)
  have h4 : y ∈ Icc (x-r/2) (x+r/2) := ⟨by linarith, by linarith⟩
  exact ⟨patch_eq h4, hp y h4⟩

end OracleCount.TameRisk.Infinite
