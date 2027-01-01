import Survey.Basic
import Greedy.GrownMatch

/-! # Histogram trees grown from the data

The main statements of oracle/entries/fitted-trees.md. The model of a grown tree is in Greedy/Grown.lean, and
this file uses it unchanged:

* `Grown A gain l T r`: the tree T is grown on the bin from l to r. It always makes a cut with the largest gain
  among those that the rule A allows, until none is allowed. Ties may be broken in any way.
* `floorRule w k`: cuts midway between observations, width at least w and at least k observations on both sides.
  `realRule w`: cuts at every real number, width at least w. `shareRule η`: cuts midway between observations that
  leave the share η of the observations on both sides.
* `lsScore` and `logScore`: least squares and likelihood.
* `BestCart f s A`: the pruning with the least true loss, of a full tree grown with the score s.
* `CartFit f price A`: the full tree, its best pruning, or its pruning with the best score minus price per bin,
  for either score. `PrunedCart A`: any pruning at all of a full tree.

A bound is for all trees with a property Q at once. `RiskLe f n R Q` says that one random variable with mean at
most R is above the loss of all of them, `RiskGe f n R Q` that one with mean at least R is below. `RiskOrder f n
K₁ K₂ R Q` is both, with K₁ R and K₂ R. `LossGe f n R p Q`: with probability at least p all of them have loss at
least R.

Fits with a fixed price and restricted cuts are in `Survey/TreePrices.lean`. -/

open MeasureTheory Set Filter GrownTree GreedyStuck
open scoped Topology
noncomputable section
namespace Survey

variable {f : ℝ → ℝ} {n : ℕ}

theorem smooth_density (h : SmoothDensity f) : Density f := density_iff.mpr h.h1

theorem not_constant (h : SmoothDensity f) (hu : NotUniform f) : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0 := by
  by_contra! hc
  obtain ⟨x, hx, h1⟩ := hu
  have h2 : ∫ x in (0:ℝ)..1, f x = ∫ _ in (0:ℝ)..1, f 0 :=
    intervalIntegral.integral_congr fun y hy => hc y (by rwa [uIcc_of_le zero_le_one] at hy)
  rw [h.mass] at h2
  simp at h2
  exact h1 ((hc x hx).trans h2.symm)

/-- A rule for the cuts with a least size h. For cuts between observations h is the larger of the least width w
and k/n, where k ≥ 1 is the least count. For cuts at every real number h > 0 is the least width. -/
inductive Floor (n : ℕ) : ℝ → (∀ X : List ℝ, Rule X) → Prop
  | between (w : ℝ) (k : ℕ) (hk : 1 ≤ k) : Floor n (max w (k/n)) fun _ => floorRule w k
  | real (w : ℝ) (hw : 0 < w) : Floor n w fun _ => realRule w

/-- Least squares, or likelihood. -/
def IsScore (s : ∀ X : List ℝ, Cut X → Cut X → ℝ) : Prop := (∀ X, s X = lsScore) ∨ ∀ X, s X = logScore

variable {h : ℝ} {A : ∀ X : List ℝ, Rule X} {s : ∀ X : List ℝ, Cut X → Cut X → ℝ}

theorem Floor.pos (hA : Floor n h A) (hn : 0 < n) : 0 < h := by
  cases hA with
  | between w k hk => exact lt_max_of_lt_right (div_pos (by exact_mod_cast hk) (by exact_mod_cast hn))
  | real _ hw => exact hw

theorem Floor.low (hA : Floor n h A) {M : ℝ} (hM : M * ((n:ℝ)^(1/3:ℝ) * h) ≤ 1) (X : List ℝ) :
    LowFloor n M (A X) := by
  cases hA with
  | between w k hk => exact .inl ⟨w, k, hM, rfl⟩
  | real _ hw => exact .inr ⟨_, hM, rfl⟩

theorem IsScore.either (hs : IsScore s) (X : List ℝ) : s X = lsScore ∨ s X = logScore :=
  hs.imp (· X) (· X)

/-- For almost every sample the trees exist, so the statements are not empty. -/
theorem best_exists (hf : Density f) (hA : Floor n h A) (hs : IsScore s) :
    ∀ᵐ Y ∂samples f n, ∃ (l r : Cut (List.ofFn Y)) (T : Tree (List.ofFn Y)),
      Root l r ∧ BestCart f (s _) (A _) l T r := by
  rw [samples_eq]
  filter_upwards [exists_root_ae hf.h1 n] with Y ⟨l, r, hR⟩
  obtain ⟨T, hT⟩ : ∃ T, Grown (A _) (scoreGain (s _)) l T r := by
    cases hA with
    | between w k hk => exact exists_grown_floor (.inr hk) l r
    | real _ hw => exact exists_grown_real hw (hs.either _) l r
  obtain ⟨P, hP⟩ := exists_bestPruning f T l r
  exact ⟨l, r, P, hR, T, hT, hP⟩

/-- **A large least size.** Let the density be positive and C¹ on [0,1], and not uniform. If the least size h
stays above c n^(-1/3), the full tree, its best pruning and its pruning at a fixed price all have a risk of the
order h². -/
theorem large_floor (hf : SmoothDensity f) (hu : NotUniform f) {c price : ℝ} (hc : 0 < c) (hp : 0 ≤ price) :
    ∃ (K₁ K₂ : ℝ) (N : ℕ), 0 < K₁ ∧ ∀ n ≥ N, ∀ h A, Floor n h A → c * (n:ℝ)^(-(1/3):ℝ) ≤ h → h ≤ 1 →
      RiskOrder f n K₁ K₂ (h^2) fun X => CartFit f price (A X) := by
  have hne := not_constant hf hu
  obtain ⟨a, b, N, ha, hb, H⟩ := floor_order hf hne hc hp
  obtain ⟨a', b', N', ha', hb', H'⟩ := real_order hf hne hc hp
  have widen {n : ℕ} {k K R x y : ℝ} {Q : ∀ X : List ℝ, Cut X → Tree X → Cut X → Prop} (hR : 0 ≤ R)
      (hx : x ≤ k) (hy : K ≤ y) (h : RiskOrder f n k K R Q) : RiskOrder f n x y R Q := by
    obtain ⟨⟨B, h1, h2, h3⟩, h4⟩ := h
    exact ⟨⟨B, h1, (mul_le_mul_of_nonneg_right hx hR).trans h2, h3⟩,
      h4.mono (mul_le_mul_of_nonneg_right hy hR) fun _ _ _ _ h => h⟩
  refine ⟨min a a', max b b', max N N', lt_min ha ha', fun n hn h A hA h1 h2 => ?_⟩
  cases hA with
  | between w k hk =>
    exact widen (sq_nonneg _) (min_le_left _ _) (le_max_left _ _) (H n ((le_max_left _ _).trans hn) w k h1 h2)
  | real _ hw =>
    exact widen (sq_nonneg _) (min_le_right _ _) (le_max_right _ _) (H' n ((le_max_right _ _).trans hn) _ h1 h2)

/-- **A small least size cannot be repaired by pruning.** Let n^(1/3) h tend to 0. With probability tending to
one every pruning of every tree has loss at least c (log log M)^(2/3) n^(-2/3), where M is the smaller of n^(1/3)
and 1/(n^(1/3) h). The constant c > 0 depends on f only. -/
theorem small_floor (hf : SmoothDensity f) (hu : NotUniform f) : ∃ c : ℝ, 0 < c ∧
    ∀ (h : ℕ → ℝ) (A : ℕ → ∀ X : List ℝ, Rule X), (∀ᶠ n in atTop, Floor n (h n) (A n)) →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * h n) atTop (𝓝 0) →
      let M (n : ℕ) := min ((n:ℝ)^(1/3:ℝ)) (1/((n:ℝ)^(1/3:ℝ) * h n))
      Tendsto M atTop atTop ∧ ∀ p < 1, ∀ᶠ n : ℕ in atTop,
        LossGe f n (c * Real.log (Real.log (M n))^(2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ)) p
          fun X => PrunedCart (A n X) := by
  obtain ⟨c, hc, H⟩ := low_floor hf (not_constant hf hu)
  refine ⟨c, hc, fun h A hA h0 => ?_⟩
  intro M
  have htop : Tendsto M atTop atTop := by
    -- outside the range where the rule has a floor the value of h does not matter
    let g (n : ℕ) : ℝ := if 0 < h n then h n else 1
    have hg : ∀ᶠ n in atTop, g n = h n := by
      filter_upwards [hA, eventually_gt_atTop 0] with n h1 h2 using ite_eq_left (h1.pos h2)
    refine (freedom_top (h := g) (fun n => ?_) (h0.congr' (hg.mono fun n h1 => by beta_reduce; rw [h1]))).congr'
      (hg.mono fun n h1 => by rw [h1]; rfl)
    simp only [g]; split_ifs with h1
    exacts [h1, one_pos]
  refine ⟨htop, fun p hp => ?_⟩
  obtain ⟨M₀, N, H⟩ := H (1-p) (by linarith)
  filter_upwards [hA, eventually_gt_atTop 0, eventually_ge_atTop N, htop.eventually_ge_atTop M₀]
    with n h1 hn hN hM
  have h2 := H n hN (M n) hM (min_le_left _ _)
  rw [sub_sub_cancel] at h2
  exact h2.mono fun X l P r h3 => ⟨_, h1.low (freedom_mul hn (h1.pos hn)) X, h3⟩

/-- **The rate needs a least size of the order n^(-1/3).** Let h ≤ 1. The best pruning has risk O(n^(-2/3)) if and
only if h lies between two positive multiples of n^(-1/3). This is for each of the two scores, for cuts between
observations and for cuts at every real number. -/
theorem rate_iff (hf : SmoothDensity f) (hu : NotUniform f) (hs : IsScore s) {h : ℕ → ℝ}
    {A : ℕ → ∀ X : List ℝ, Rule X} (hA : ∀ᶠ n in atTop, Floor n (h n) (A n)) (h1 : ∀ᶠ n in atTop, h n ≤ 1) :
    (∃ K : ℝ, ∀ᶠ n : ℕ in atTop, RiskLe f n (K * (n:ℝ)^(-(2/3):ℝ)) fun X => BestCart f (s X) (A n X)) ↔
      ∃ a b : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
        a * (n:ℝ)^(-(1/3):ℝ) ≤ h n ∧ h n ≤ b * (n:ℝ)^(-(1/3):ℝ) := by
  have e {n : ℕ} : ((n:ℝ)^(-(1/3):ℝ))^2 = (n:ℝ)^(-(2/3):ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  constructor
  · rintro ⟨K, hK⟩
    have hd := smooth_density hf
    obtain ⟨c, hc, H⟩ := low_floor hf (not_constant hf hu)
    obtain ⟨M₀, N, H⟩ := H (1/2) (by norm_num)
    have htop : Tendsto (fun x : ℝ => c/2 * Real.log (Real.log x)^(2/3:ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) ((tendsto_rpow_atTop (by norm_num)).comp
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
    obtain ⟨M, hM1, hM0, hMK, hMl⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop M₀).and
      ((htop.eventually_gt_atTop K).and (Real.tendsto_log_atTop.eventually_ge_atTop 1)))).exists
    have hr : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    obtain ⟨K₁, K₂, N', hK₁, H'⟩ := large_floor hf hu one_pos le_rfl
    obtain ⟨C, hC, hCK⟩ : ∃ C : ℝ, 1 ≤ C ∧ K < K₁*C^2 :=
      ((eventually_ge_atTop 1).and (((tendsto_pow_atTop two_ne_zero).const_mul_atTop hK₁).eventually_gt_atTop
        K)).exists
    refine ⟨1/M, C, by positivity, ?_⟩
    filter_upwards [hK, hA, h1, eventually_gt_atTop 0, eventually_ge_atTop N, eventually_ge_atTop N',
      hr.eventually_ge_atTop M] with n hK hA h1 hn hN hN' hnM
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hpos := hA.pos hn
    have h4 : 0 < (n:ℝ)^(-(2/3):ℝ) := by positivity
    have hex := best_exists hd hA hs
    rw [samples_eq] at hex
    constructor <;> by_contra hneg <;> rw [not_le] at hneg
    · have hlow : M * ((n:ℝ)^(1/3:ℝ) * h n) ≤ 1 := by
        rw [Real.rpow_neg hn'.le] at hneg
        calc _ ≤ M * ((n:ℝ)^(1/3:ℝ) * (1/M * ((n:ℝ)^(1/3:ℝ))⁻¹)) := by gcongr
          _ = 1 := by field_simp
      have h2 := (H n hN M hM0 hnM).risk hf.h1 (by have := Real.log_nonneg hMl; positivity)
      have h3 := h2.le_of hK (by
        filter_upwards [hex] with Y ⟨l, r, T, hR, hT⟩
        exact ⟨l, r, T, hR, ⟨_, hA.low hlow _, (hT.fit (hs.either _) 0).pruned⟩, hT⟩)
      linarith [mul_lt_mul_of_pos_right hMK h4]
    · have h2 := (H' n hN' _ _ hA (le_trans (by gcongr) hneg.le) h1).1
      have h3 := h2.le_of hK (by
        filter_upwards [hex] with Y ⟨l, r, T, hR, hT⟩
        exact ⟨l, r, T, hR, hT.fit (hs.either _) 0, hT⟩)
      have h5 : (C * (n:ℝ)^(-(1/3):ℝ))^2 ≤ h n^2 := by gcongr
      rw [mul_pow, e] at h5
      linarith [mul_le_mul_of_nonneg_left h5 hK₁.le, mul_lt_mul_of_pos_right hCK h4]
  · rintro ⟨c, C, hc, h2⟩
    obtain ⟨K₁, K₂, N, -, H⟩ := large_floor hf hu hc le_rfl
    refine ⟨|K₂| * C^2, ?_⟩
    filter_upwards [h2, hA, h1, eventually_ge_atTop N, eventually_gt_atTop 0] with n h2 hA h1 hN hn
    refine (H n hN _ _ hA h2.1 h1).2.mono ?_ fun _ _ _ _ h => h.fit (hs.either _) 0
    have := hA.pos hn
    calc _ ≤ |K₂| * (C * (n:ℝ)^(-(1/3):ℝ))^2 := by gcongr; exacts [le_abs_self _, h2.2]
      _ = _ := by rw [mul_pow, e, mul_assoc]

/-- The four cases of `real_cuts`: a score, least widths w, and the order R of the risk. -/
inductive Order (ε : ℝ) : (∀ X : List ℝ, Cut X → Cut X → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → Prop
  | wide {s w} (hs : IsScore s) (h : ∀ᶠ n : ℕ in atTop, ε * (n:ℝ)^(-(1/3):ℝ) ≤ w n ∧ w n ≤ 1) :
      Order ε s w fun n => w n^2
  | narrow {s w} (hs : IsScore s) (h : ∀ᶠ n : ℕ in atTop, Real.log n^3/n ≤ w n)
      (h0 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 0)) :
      Order ε s w fun n => Real.log (Real.log ((n:ℝ)^(-(1/3):ℝ)/w n))^(2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ)
  | tinySquares {w} (h : ∀ᶠ n : ℕ in atTop, w n ≤ (n:ℝ)^(-(1+ε))) :
      Order ε (fun _ => lsScore) w fun n => min 1 (1/(n^2*w n))^(2/3:ℝ)
  | tinyLikelihood {w} (h : ∀ᶠ n : ℕ in atTop, w n ≤ (n:ℝ)^(-(1+ε))) :
      Order ε (fun _ => logScore) w fun n => min 1 (Real.log (1/(n*w n))/n)^(2/3:ℝ)

/-- **Cuts at every real number: the order of the risk.** Let the density be positive and C¹ on [0,1], with a
derivative that is never zero. The risk of the best pruning has the order R in each of the cases of `Order`:
w² for widths above ε n^(-1/3), then n^(-2/3) (log log (n^(-1/3)/w))^(2/3) down to (log n)³/n, and for widths
below n^(-1-ε) the order (n² w)^(-2/3) for least squares and (log(1/(n w))/n)^(2/3) for likelihood, at most 1. -/
theorem real_cuts (hf : SmoothDensity f) (hs : ∀ x ∈ Icc (0:ℝ) 1, derivWithin f (Icc 0 1) x ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ ∀ s w R, Order ε s w R → (∀ n, 0 < w n) →
      ∀ᶠ n : ℕ in atTop, RiskOrder f n K₁ K₂ (R n) fun X => BestCart f (s X) (realRule (w n)) := by
  obtain ⟨a, a', N, ha, -, H1⟩ := real_order hf (steep_ne hf hs) hε le_rfl
  obtain ⟨b, b', hb, H2⟩ := no_floor_order hf hs
  obtain ⟨c, c', hc, H3⟩ := ls_tiny_order hf hs hε
  obtain ⟨d, d', hd, H4⟩ := log_tiny_order hf hs hε
  have widen {n : ℕ} {k K R : ℝ} {Q : ∀ X : List ℝ, Cut X → Tree X → Cut X → Prop} (hR : 0 ≤ R)
      (hx : min (min a b) (min c d) ≤ k) (hy : K ≤ max (max a' b') (max c' d')) (h : RiskOrder f n k K R Q) :
      RiskOrder f n (min (min a b) (min c d)) (max (max a' b') (max c' d')) R Q := by
    obtain ⟨⟨B, h1, h2, h3⟩, h4⟩ := h
    exact ⟨⟨B, h1, (mul_le_mul_of_nonneg_right hx hR).trans h2, h3⟩,
      h4.mono (mul_le_mul_of_nonneg_right hy hR) fun _ _ _ _ h => h⟩
  refine ⟨_, max (max a' b') (max c' d'), lt_min (lt_min ha hb) (lt_min hc hd), fun s w R hR hw => ?_⟩
  cases hR with
  | wide hs h =>
    filter_upwards [h, eventually_ge_atTop N] with n h hn
    obtain ⟨h1, h2⟩ := H1 n hn (w n) h.1 h.2
    obtain ⟨B, h3, h4, h5⟩ := h1
    refine widen (k := a) (K := a') (sq_nonneg _) (by simp) (by simp) ⟨⟨B, h3, h4, h5.mono fun Y h l r T hR hT => ?_⟩, ?_⟩
    · exact h l r T hR (hT.fit (hs.either _) 0)
    · exact h2.mono le_rfl fun _ _ _ _ h => h.fit (hs.either _) 0
  | narrow hs h h0 =>
    have hM : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ)/w n) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨h0, by filter_upwards [eventually_gt_atTop 0] with n hn
                have : (0:ℝ) < n := by exact_mod_cast hn
                exact mul_pos (Real.rpow_pos_of_pos this _) (hw n)⟩
      refine h1.inv_tendsto_nhdsGT_zero.congr fun n => ?_
      simp only [Pi.inv_apply]
      rw [mul_inv, ← Real.rpow_neg n.cast_nonneg]
      exact (div_eq_mul_inv _ _).symm
    filter_upwards [H2 w hw h h0, (Real.tendsto_log_atTop.comp hM).eventually_ge_atTop 1] with n h h1
    exact widen (mul_nonneg (Real.rpow_nonneg (Real.log_nonneg h1) _) (Real.rpow_nonneg n.cast_nonneg _)) (by simp) (by simp) (h s hs)
  | tinySquares h =>
    filter_upwards [H3 w hw h] with n h
    have := hw n
    exact widen (by positivity) (by simp) (by simp) h
  | tinyLikelihood h =>
    filter_upwards [H4 w hw h, (tiny_zero hε hw h).eventually_le_const one_pos, eventually_gt_atTop 0]
      with n h h1 hn
    have h2 := hw n
    have h3 : (0:ℝ) < n := by exact_mod_cast hn
    have : 0 ≤ Real.log (1/(n*w n)) := Real.log_nonneg ((one_le_div (by positivity)).mpr h1)
    exact widen (by positivity) (by simp) (by simp) h

/-- A tree that is grown with balanced cuts from [0,1], and its best pruning, exist for almost every sample. So
`balanced_counts` is not empty. -/
theorem balanced_exists (hf : Density f) (η : ℝ) : ∀ᵐ Y ∂samples f n, ∃ l r : Cut (List.ofFn Y), Root l r ∧
    ∀ s : Cut (List.ofFn Y) → Cut (List.ofFn Y) → ℝ, ∃ T, Grown (shareRule η) (scoreGain s) l T r ∧
      ∃ P, BestPruning f l P T r := by
  rw [samples_eq]
  filter_upwards [exists_root_ae hf.h1 n] with Y ⟨l, r, hR⟩
  exact ⟨l, r, hR, fun s => (exists_grown_share η l r).imp fun T hT => ⟨hT, exists_bestPruning f T l r⟩⟩

/-- **Balanced cuts need no least size.** Let the density be bounded away from zero, and let every cut leave the
share η of the observations on both sides. Stop each branch at the first bin with at most n^(2/3) observations.
That tree has risk O(n^(-2/3)), and so has the best pruning of the full tree. Such trees exist, see `balanced_exists`. -/
theorem balanced_counts (hf : Density f) (hpos : ∃ κ > 0, ∀ x ∈ Icc (0:ℝ) 1, κ ≤ f x) {η : ℝ} (hη : 0 < η)
    (hη' : η < 1/2) : ∃ (K : ℝ) (N : ℕ), ∀ n ≥ N, RiskLe f n (K * (n:ℝ)^(-(2/3):ℝ)) fun _ l P r =>
      ∃ s, (s = lsScore ∨ s = logScore) ∧ ∃ T, Grown (shareRule η) (scoreGain s) l T r ∧
        (P = T.stopAt ((n:ℝ)^(2/3:ℝ)) l r ∨ BestPruning f l P T r) :=
  balance_rate hf.h1 hpos hη hη'

end Survey
