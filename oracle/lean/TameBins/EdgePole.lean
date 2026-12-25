module

public import TameBins.EdgePoleCost
public import TameBins.EdgeDivision
public import TameBins.EdgeSlow
public import TameBins.LongMain
public import TameBins.FlatFew
import Mathlib.Tactic

/-!
# No bin over a pole

`poleKnot`: the statement `PoleKnot`, with `B = 1`. The event is `Long.CalmAt` at the three places
`0`, `q`, `2q`, where `2q = 2^i`: the square of a count error is at most `K (mass + K)`, with
`K = 1536 log n` (`Long.cone_tail`). It depends on `f` and `n` only, and not on the shape of `f`
outside of the arm. If it holds and the mass of `[0,q]` is at least `200 K`, all best histograms
have a knot in `[0,2q]` (`knot_of_calm`), by the cuts of `cuts_gain`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge.Pole
open FreeCuts (Knot below upto)
open Long (CalmAt)
open Profile.Tails.Cut (dev pop dist)

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {X : Fin n → ℝ} {K b q t x : ℝ} {z : Knot} {s : List Knot}

/-! ## Slowly varying `t f(t)` -/

/-- `λ(q)` is at most an eighth of the mass between the pole and `q`. -/
theorem lam_le_mass (hf : Density f) (hs : Slow f (Icc 0 b)) (hq : 0 < q) (hb : q ≤ b) (n : ℕ) :
    8 * lam f n q ≤ mass f n q := by
  have hqI : q ∈ Icc 0 b := ⟨hq.le, hb⟩
  have h1 := Divide.le_mass (n := n) hf hq.le
    (φ := fun x => n * f q * q ^ (7 / 8 : ℝ) * x ^ (-(7 / 8) : ℝ))
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _) fun x hx => by
      rcases hx.1.eq_or_lt with rfl | h0
      · rw [Real.zero_rpow (by norm_num), mul_zero]
        exact mul_nonneg n.cast_nonneg (hf.nonneg _)
      have h2 := hs.fall x ⟨hx.1, hx.2.trans hb⟩ q hqI h0 hx.2
      have h3 : 0 < x ^ (7 / 8 : ℝ) := by positivity
      rw [Real.rpow_neg hx.1, ← div_eq_mul_inv, div_le_iff₀ h3, mul_assoc, mul_assoc]
      gcongr
  rw [intervalIntegral.integral_const_mul, integral_rpow (.inl (by norm_num))] at h1
  norm_num at h1
  have h2 : q ^ (7 / 8 : ℝ) * q ^ (1 / 8 : ℝ) = q := by
    rw [← Real.rpow_add hq]; norm_num
  have h3 : mass f n 0 = 0 := by simp [mass]
  rw [h3, sub_zero] at h1
  calc 8 * lam f n q = n * f q * (q ^ (7 / 8 : ℝ) * q ^ (1 / 8 : ℝ)) * 8 := by rw [h2, lam]; ring
    _ ≤ _ := by linarith

/-- The mean of `n f` to the right of `q` is at most an eighth of the mean between the pole and `q`.
-/
theorem mean_right (hf : Density f) (hs : Slow f (Icc 0 b)) (hq : 0 < q) (hx : q ≤ x) (hb : x ≤ b)
    (n : ℕ) : mass f n x - mass f n q ≤ mass f n q / q / 8 * (x - q) := by
  have h1 : ∫ t in q..x, f t ≤ ∫ _ in q..x, f q :=
    intervalIntegral.integral_mono_on hx hf.integrable.intervalIntegrable (by simp) fun t ht =>
      hs.anti ⟨hq.le, hx.trans hb⟩ ⟨hq.le.trans ht.1, ht.2.trans hb⟩ hq ht.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 := lam_le_mass hf hs hq (hx.trans hb) n
  have h3 : n * f q ≤ mass f n q / q / 8 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    unfold lam at h2; linarith
  rw [mass_sub hf]
  calc _ ≤ (n : ℝ) * ((x - q) * f q) := by gcongr
    _ = n * f q * (x - q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 hx)

/-! ## The event -/

theorem mass_dist (hf : Density f) (n : ℕ) (x y : ℝ) :
    mass f n y - mass f n x = n * dist f y - n * dist f x := by
  rw [mass_sub hf, ← Long.dist_sub hf]; ring

theorem pop_mass (hf : Density f) (h : x ≤ t) : pop f n x t = mass f n t - mass f n x := by
  rw [pop, abs_of_nonneg (sub_nonneg.2 (Profile.Tails.Cut.dist_mono f h)), mass_dist hf]; ring

theorem pop_comm (f : ℝ → ℝ) (n : ℕ) (x t : ℝ) : pop f n x t = pop f n t x := by
  rw [pop, pop, abs_sub_comm]

/-- From a calm place to the right. -/
theorem near_right (h : CalmAt f X K K x) (hf : Density f) (hK : 0 ≤ K)
    (hz : below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) (hx : x ≤ z.1) :
    Near (mass f n) K (x, below X x) z := by
  have h1 := h.knot hf hz
  have h0 := sub_nonneg.2 (mass_mono hf n hx)
  rw [pop_mass hf hx] at h1
  unfold Near
  dsimp only
  have h2 : K * max K (mass f n z.1 - mass f n x) ≤ K * (mass f n z.1 - mass f n x + K) :=
    mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hK
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  rw [mass_dist hf]; ring

/-- From a calm place to the left. -/
theorem near_left (h : CalmAt f X K K x) (hf : Density f) (hK : 0 ≤ K)
    (hz : below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) (hx : z.1 ≤ x) :
    Near (mass f n) K z (x, below X x) := by
  have h1 := h.knot hf hz
  have h0 := sub_nonneg.2 (mass_mono hf n hx)
  rw [pop_comm, pop_mass hf hx] at h1
  unfold Near
  dsimp only
  have h2 : K * max K (mass f n x - mass f n z.1) ≤ K * (mass f n x - mass f n z.1 + K) :=
    mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hK
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  rw [mass_dist hf]; ring

/-! ## The knot -/

/-- **All best histograms have a knot in `[0,2q]`**, for one sample. -/
theorem knot_of_calm (hf : Density f) (hs : Slow f (Icc 0 b)) (hD : IsDomain f D) (hn : 0 < n)
    (hq : 0 < q) (hb : 3 * q ≤ b) (hK : 0 < K) (hV : 200 * K ≤ mass f n q)
    (c0 : CalmAt f X K K 0) (c1 : CalmAt f X K K q) (c2 : CalmAt f X K K (2 * q))
    (h : Gap.IsBest f D X s) : ∃ z ∈ s, z.1 ∈ Icc 0 (2 * q) := by
  by_contra! hno
  have hDb : Icc 0 b ⊆ D := by
    rw [← closure_Ioc (by linarith : (0 : ℝ) ≠ b)]
    refine hD.closed.closure_subset_iff.2 fun x hx => ?_
    by_contra hxD
    exact (hs.pos x ⟨hx.1.le, hx.2⟩ hx.1).ne' (hD.support x hxD)
  have knot {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ b) : (x, below X x) ∈ Gap.knots D X :=
    ⟨hDb ⟨h0, h1⟩, le_rfl, FreeCuts.below_le_upto X x⟩
  have hm0 : mass f n 0 = 0 := by simp [mass]
  -- there are observations between the pole and `q`
  have hpos : below X 0 < below X q := by
    by_contra! h1
    have h2 := near_right c0 hf hK.le (z := (q, below X q)) ⟨le_rfl, FreeCuts.below_le_upto X q⟩ hq.le
    unfold Near at h2
    have h3 : (below X q : ℝ) ≤ below X 0 := by exact_mod_cast h1
    dsimp only at h2
    rw [hm0, sub_zero] at h2
    nlinarith
  obtain ⟨g1, g2, g3, g4, g5⟩ := FlatPiece.core_iff.1 h.1
  obtain ⟨u, m, v, rfl, k1, k2, k3⟩ := FlatPiece.three_parts 0 (2 * q) g2
  obtain rfl : m = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha =>
    hno a (by simp [ha]) (k2 a ha)
  rw [List.nil_append] at *
  have hu : u = [] → ¬ BddBelow D := by
    rintro rfl
    cases v with
    | nil => simp at g1
    | cons a v =>
      refine (g4 a (by simp)).resolve_left fun h1 => ?_
      have h2 := (g3 a (by simp)).2.1
      have h3 := FreeCuts.below_mono X (by linarith [k3 a (by simp)] : q ≤ a.1)
      omega
  have hv : v = [] → ¬ BddAbove D := by
    rintro rfl
    rcases List.eq_nil_or_concat u with rfl | ⟨u, a, rfl⟩
    · simp at g1
    · rw [List.concat_eq_append] at *
      refine (g5 a (by simp)).resolve_left fun h1 => ?_
      have h2 := (g3 a (by simp)).2.2
      have h3 := FreeCuts.upto_le_below X (k1 a (by simp))
      have h4 := FreeCuts.below_le_upto X q
      have h5 := FreeCuts.upto_le X q
      omega
  have cnt (a : Knot) (ha : a ∈ u ++ v) := (g3 a ha).2
  have kq := knot (x := q) hq.le (by linarith)
  have k0 := knot (x := 0) le_rfl (by linarith)
  have kd := knot (x := 2 * q) (by linarith) (by linarith)
  obtain ⟨w₁, w₂, a1, a2, a3⟩ := cuts_gain (V := mass f n) (K := K) (μ := mass f n q / q)
    (z := (q, below X q)) (z₀ := (0, below X 0)) (z₂ := (2 * q, below X (2 * q))) (u := u) (v := v)
    hq hK rfl rfl rfl k1 k3
    (fun a ha b hb => ((List.pairwise_append.1 g2).2.2 a ha b hb).2)
    (near_right c0 hf hK.le kq.2 hq.le) (near_right c1 hf hK.le kd.2 (by dsimp only; linarith))
    (fun a ha => ⟨near_left c1 hf hK.le (cnt a (by simp [ha])) (by linarith [k1 a ha]),
      near_left c0 hf hK.le (cnt a (by simp [ha])) (k1 a ha).le⟩)
    (fun a ha => ⟨near_right c1 hf hK.le (cnt a (by simp [ha])) (by linarith [k3 a ha]),
      near_right c2 hf hK.le (cnt a (by simp [ha])) (k3 a ha).le⟩)
    (by rw [hm0, sub_zero, div_mul_cancel₀ _ hq.ne']) (by rwa [div_mul_cancel₀ _ hq.ne'])
    (mass_mono hf n) (fun x h1 h2 => mean_right hf hs hq (by linarith) (h2.trans hb) n)
  -- the new list is a core
  have i1 : Gap.IsCore D X (u ++ (q, below X q) :: v) := FlatPiece.core_insert h.1 kq
    (fun a ha => (k1 a ha).trans hq) (fun a ha => by dsimp only; linarith [k3 a ha]) hu hv
  have i2 : Gap.IsCore D X (u ++ w₁ ++ (q, below X q) :: v) := by
    rcases a1 with ⟨rfl, -⟩ | rfl
    · simpa using i1
    · rw [List.append_assoc, List.cons_append, List.nil_append]
      refine FlatPiece.core_insert i1 k0 k1 (fun a ha => ?_) hu (by simp)
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hq
      · dsimp only; linarith [k3 a ha]
  have i3 : Gap.IsCore D X (u ++ w₁ ++ (q, below X q) :: (w₂ ++ v)) := by
    rcases a2 with ⟨rfl, -⟩ | rfl
    · simpa using i2
    · have i4 : Gap.IsCore D X ((u ++ w₁ ++ [(q, below X q)]) ++ v) := by simpa using i2
      have := FlatPiece.core_insert i4 kd (fun a ha => ?_) k3 (by simp) hv
      · simpa using this
      · simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with (ha | ha) | rfl
        · dsimp only; linarith [k1 a ha]
        · rcases a1 with ⟨rfl, -⟩ | rfl
          · simp at ha
          · rw [List.mem_singleton.1 ha]; dsimp only; linarith
        · dsimp only; linarith
  have i5 := h.2 _ i3
  rw [loss_eq hf.integrable hn, loss_eq hf.integrable hn,
    div_le_div_iff_of_pos_right (by positivity)] at i5
  linarith

/-! ## The probability -/

/-- The three places are calm, off an event of probability at most `n⁻²`. -/
theorem calm_three : ∀ᶠ n : ℕ in atTop, ∀ f, Density f → ∀ x y z : ℝ,
    (samples f n).real {X | ¬ (CalmAt f X (1536 * Real.log n) (1536 * Real.log n) x ∧
      CalmAt f X (1536 * Real.log n) (1536 * Real.log n) y ∧
      CalmAt f X (1536 * Real.log n) (1536 * Real.log n) z)} ≤ 1 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := Long.cone_tail
  have l1 : ∀ᶠ n : ℕ in atTop, 3 * C * (1 + Real.log n) ≤ n := by
    have h1 : Tendsto (fun x : ℝ => 3 * C * (1 + Real.log x) / x) atTop (𝓝 0) := by
      have h2 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).add
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)
      have h3 := h2.const_mul (3 * C)
      simp only [add_zero, mul_zero] at h3
      refine h3.congr fun x => ?_
      simp only [id]; ring
    filter_upwards [(h1.comp tendsto_natCast_atTop_atTop).eventually_le_const zero_lt_one,
      eventually_gt_atTop 0] with n h2 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simpa [div_le_iff₀ hn'] using h2
  filter_upwards [l1, eventually_ge_atTop 3] with n h1 hn f hf x y z
  have := hf.prob
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; linarith [Real.exp_one_lt_d9]
  set K := 1536 * Real.log n with hKdef
  have hK : 1 ≤ K := by linarith
  have h2 : Real.posLog (n / K) ≤ Real.log n := by
    rw [← Real.posLog_eq_log (by rw [abs_of_pos hn0]; linarith)]
    have h0 : 0 ≤ n / K := div_nonneg hn0.le (by linarith)
    exact Real.posLog_le_posLog (by linarith) (div_le_self hn0.le hK)
  have h3 : Real.exp (-(K / 512)) = 1 / (n : ℝ) ^ 3 := by
    rw [hKdef, show -(1536 * Real.log n / 512) = -(Real.log ((n : ℝ) ^ 3)) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_neg, Real.exp_log (by positivity), one_div]
  have h0 : 0 ≤ Real.posLog (n / K) := Real.posLog_nonneg
  have one (x : ℝ) : (samples f n).real {X | ¬ CalmAt f X K K x} ≤
      C * (1 + Real.log n) * (1 / (n : ℝ) ^ 3) := by
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
      (h f hf x K K (by linarith) le_rfl n)).trans ?_
    rw [h3]; gcongr
  have hsub : {X : Fin n → ℝ | ¬ (CalmAt f X K K x ∧ CalmAt f X K K y ∧ CalmAt f X K K z)} ⊆
      {X | ¬ CalmAt f X K K x} ∪ ({X | ¬ CalmAt f X K K y} ∪ {X | ¬ CalmAt f X K K z}) := by
    intro X hX
    simp only [mem_union, mem_ofPred_eq] at hX ⊢
    tauto
  have : IsProbabilityMeasure (samples f n) := by unfold samples; infer_instance
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ C * (1 + Real.log n) * (1 / (n : ℝ) ^ 3) + (C * (1 + Real.log n) * (1 / (n : ℝ) ^ 3) +
        C * (1 + Real.log n) * (1 / (n : ℝ) ^ 3)) :=
      add_le_add (one x) ((measureReal_union_le _ _).trans (add_le_add (one y) (one z)))
    _ = 3 * C * (1 + Real.log n) * (1 / (n : ℝ) ^ 3) := by ring
    _ ≤ n * (1 / (n : ℝ) ^ 3) := by gcongr
    _ = 1 / (n : ℝ) ^ 2 := by field_simp

end Pole

open Pole in
/-- **No bin over a pole.** -/
theorem poleKnot : PoleKnot := by
  refine ⟨1, one_pos, ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 307200 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [calm_three, hlog, eventually_gt_atTop 0] with n h1 h2 hn f i J hf hs hT
  set K := 1536 * Real.log n with hK
  set q : ℝ := 2 ^ (i - 1) with hq
  have e : (2 : ℝ) ^ i = 2 * q := by rw [hq, ← zpow_one_add₀ two_ne_zero]; congr 1; ring
  have hJ : 2 * (2 * q) ≤ (2 : ℝ) ^ J := by
    rw [← e, ← zpow_one_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by have := hT.1; omega)
  have hq0 : 0 < q := by positivity
  refine ⟨_, ?_, h1 f hf 0 q (2 * q), fun X hX D hD s h => ?_⟩
  · exact ((Long.measurableSet_calmAt hf).inter
      ((Long.measurableSet_calmAt hf).inter (Long.measurableSet_calmAt hf))).compl
  · obtain ⟨c0, c1, c2⟩ := not_not.1 hX
    rw [e]
    refine knot_of_calm hf hs hD hn hq0 (by linarith) (by positivity) ?_ c0 c1 c2 h
    refine le_trans ?_ hT.2.1
    rw [hK, one_mul]
    nlinarith

end TameBins.Edge
