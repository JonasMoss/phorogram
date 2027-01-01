module

public import RoughRisk.Pilot.Trees
public import JumpRisk.Tree.Main

/-! # The first estimate for rough densities

The estimate is the one for bounded variation, `lineEst`. The observations lie in (0,1], so only
the unit interval (0,1] counts, and its risk is at most the one of every tree (`piece_risk`). The
trees of `small_trees` give the rate. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk JumpRisk
variable {f g : ℝ → ℝ} {M : ℝ}

/-- Only the values on (0,1] matter. -/
theorem good_congr (hfg : ∀ x ∈ Ioc (0:ℝ) 1, g x = f x) : ∀ {T : Tree} {a w e : ℝ}, 0 ≤ a → 0 ≤ w →
    a + w ≤ 1 → JumpRisk.Good f T a w e → JumpRisk.Good g T a w e
  | .leaf, a, w, e, ha, hw, h1, ⟨c, s, h⟩ => by
      refine ⟨c, s, le_trans (le_of_eq ?_) h⟩
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
      rw [uIoc_of_le (by linarith)] at hx
      rw [hfg x ⟨ha.trans_lt hx.1, hx.2.trans h1⟩]
  | .node _ _, a, w, e, ha, hw, h1, ⟨e₁, e₂, h, hl, hr⟩ =>
      ⟨e₁, e₂, h, good_congr hfg ha (by linarith) (by linarith) hl,
        good_congr hfg (by linarith) (by linarith) (by linarith) hr⟩

/-- A risk below the one of every tree is o(m^(-2/3)). -/
theorem rough_rate (h : BDens f M) (hM : 0 < M) (hg : Graded f)
    (hs : ∀ᵐ x ∂unitVol, ∃ d, SlopeAt f x d) {R : ℕ → ℝ} (h0 : ∀ m, 0 ≤ R m)
    (hR : ∀ᶠ m in atTop, TreeRisk M (onLine f) m (R m)) :
    Tendsto (fun m : ℕ => (m:ℝ) ^ (2/3:ℝ) * R m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro δ hδ
  have hr : Tendsto (fun m : ℕ => (m:ℝ) ^ (1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 800 * (1 + M) * ε ≤ δ / 4 := by
    refine ⟨min 1 (δ / (3200 * (1 + M))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
    field_simp; norm_num
  have hz := size_small.const_mul (800 * M)
  rw [mul_zero] at hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((small_trees h hg hs hr hε).and
    ((eventually_gt_atTop 0).and (hR.and (hz.eventually (ge_mem_nhds
      (by positivity : 0 < δ / 4))))))
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨⟨T, t1, t2⟩, hm0, hT, h2⟩ := hN m hm.le
  obtain ⟨r, r1, r2, r3, r4⟩ := cube_root hm0
  rw [← r1] at t1 t2 h2
  have hr0 : 0 < r := one_pos.trans_le r2
  have t3 : (T.leaves : ℝ) / r ≤ ε := (div_le_iff₀ hr0).mpr t1
  have t4 : (T.leaves : ℝ) ≤ m := by
    rw [r3]
    exact (t1.trans (mul_le_of_le_one_left hr0.le hε1)).trans (le_self_pow₀ r2 three_ne_zero)
  have h3 := hT.scaled r2 r3 t4 (good_congr (g := onLine f) (fun x hx => indicator_of_mem hx _)
    le_rfl zero_le_one (zero_add _).le t2)
  have e1 : r ^ 2 * (1 / r ^ 3 * T.leaves) = T.leaves / r := by field_simp
  rw [e1] at h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (h0 m)), r4]
  have h4 := mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ 800 * (1 + M))
  calc _ ≤ 800 * (1 + M) * (T.leaves / r) + 800 * M * (size m / r) := h3.trans_eq (by ring)
    _ < δ := by linarith

/-- The unit interval (0,1]. -/
theorem unit_box (h : BDens f M) : Box M (moved (densLaw f) 0) (onLine f) where
  meas := h.meas.indicator measurableSet_Ioc
  nonneg := indicator_nonneg fun _ _ => h.nonneg _
  le := indicator_le' (fun x _ => h.le x) fun _ _ => h.M_nonneg
  out _ hx := indicator_of_notMem hx _
  prob := by have := h.prob; exact moved_prob _ 0
  law := by
    have e : moved (densLaw f) 0 = densLaw f := by simp [moved]
    rw [e, densLaw, restrict_withDensity measurableSet_Ioc, Measure.restrict_restrict
      measurableSet_Ioc, inter_self, ← withDensity_indicator measurableSet_Ioc]
    congr 1
    ext x
    by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [onLine, hx, -mem_Ioc]

/-- **The estimate for bounded variation is good for rough densities, too.** -/
theorem rough_pilot {q : Fitter} (hq : q.Good) (h : BDens f M) (hg : Graded f)
    (hs : ∀ᵐ x ∂unitVol, ∃ d, SlopeAt f x d) : PilotRisk f (lineEst hq) := by
  have := h.prob
  have := moved_prob (densLaw f) 0
  have hB := unit_box h
  have hM : 0 < M := by
    have h1 := h.mass_le zero_le_one
    rw [h.prim_sub, h.mass] at h1
    linarith
  let R : ℕ → ℝ := fun m =>
    ∫ p, sqDist (piece hq (size m) m p) (onLine f) ∂threeLaw (moved (densLaw f) 0) m
  have h0 : ∀ m, 0 ≤ R m := fun m => integral_nonneg fun _ => sqDist_nonneg _ _
  have hR : ∀ᶠ m in atTop, TreeRisk M (onLine f) m (R m) := by
    filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop M]
      with m h1 h2 T hT e he
    exact piece_risk hq hB hM (h2.trans (le_two_pow_size m)) h1 (le_two_pow_size m) hT he
  have hl := rough_rate h hM hg hs h0 hR
  have hi : ∀ m, Integrable (fun p => sqDist (piece hq (size m) m p) (onLine f))
      (threeLaw (moved (densLaw f) 0) m) := fun m =>
    loss_integrable (measurable_piece hq _ _) (piece_cand hq) hB.cand
  have e : ∀ n (X : Fin n → ℝ), sqDist (lineEst hq n X) f =
      sqDist (piece hq (size (n/3)) (n/3) (parts 0 X)) (onLine f) := fun n X => by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    have h2 : ⌈x⌉ - 1 = 0 := by
      rw [show ⌈x⌉ = 1 from Int.ceil_eq_iff.mpr (by simpa using hx)]; rfl
    simp only [lineEst, h2, cellEst, Int.cast_zero, sub_zero, onLine, indicator_of_mem hx]
  have hp := fun n => parts_law (P := densLaw f) n 0
  have hr : ∀ n, ∫ X, sqDist (lineEst hq n X) f ∂GeneralPilot.sampleLaw f n = R (n/3) := fun n => by
    have h1 := hi (n/3)
    simp only [e, R]
    rw [← (hp n).map_eq] at h1 ⊢
    exact (integral_map (hp n).aemeasurable h1.aestronglyMeasurable).symm
  refine ⟨fun n => ⟨(linePilot hq n).meas, fun X => ((linePilot hq n).memLp X).restrict _⟩,
    Eventually.of_forall fun n => ?_, ?_⟩
  · simp only [e]
    exact (hp n).integrable_comp_of_integrable (hi (n/3))
  have h3 : Tendsto (fun n : ℕ => n / 3) atTop atTop := Nat.tendsto_div_const_atTop three_ne_zero
  have h4 := (hl.comp h3).const_mul 4
  rw [mul_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (Eventually.of_forall fun n => by rw [hr]; exact mul_nonneg (by positivity) (h0 _)) ?_
  filter_upwards [h3.eventually (eventually_gt_atTop 0)] with n h2
  rw [hr, Function.comp_apply, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h0 _)
  have e4 : (4:ℝ) = 8 ^ (2/3:ℝ) := by
    rw [show (8:ℝ) = 2 ^ (3:ℝ) by norm_num, ← Real.rpow_mul two_pos.le]; norm_num
  rw [e4, ← Real.mul_rpow (by norm_num) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  exact_mod_cast (by omega : n ≤ 8 * (n/3))

/-- **One estimate for bounded variation and for rough densities.** -/
theorem roughPilot : RoughPilot :=
  ⟨lineEst oneTree_good, fun _ hf => unit_pilot (linePilot oneTree_good)
    (fun _ hf => line_pilot oneTree_good hf) hf,
    fun _ _ h hg hs => rough_pilot oneTree_good h hg (hs.mono fun _ hx => ⟨_, hx⟩)⟩

end OracleCount.RoughRisk
