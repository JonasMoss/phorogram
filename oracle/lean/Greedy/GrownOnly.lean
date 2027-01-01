import Greedy.GrownPoor
import Greedy.GrownExample

/-!
# The rate n^(-2/3) needs a floor

Theorem 2, part 3 (`no_floor`), its part 1 (`usual_rate_iff`) and the lower bound for cuts at every
real number in Theorem 3 (`real_no_floor`) of oracle/entries/fitted-trees.md. A proof on paper is in
oracle/note/cart-width.tex.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {f : ℝ → ℝ}

/-- P is a pruning of a full tree, grown by one of the two scores among the cuts allowed by A. -/
def PrunedCart {X : List ℝ} (A : Rule X) (l : Cut X) (P : Tree X) (r : Cut X) : Prop :=
  ∃ s, (s = lsScore ∨ s = logScore) ∧ ∃ T, Grown A (scoreGain s) l T r ∧ Prunes P T

theorem CartFit.pruned {X : List ℝ} {A : Rule X} {lam : ℝ} {l r : Cut X} {P : Tree X}
    (h : CartFit f lam A l P r) : PrunedCart A l P r := by
  obtain ⟨s, hs, T, hT, rfl | h | h⟩ := h
  exacts [⟨s, hs, _, hT, .refl _⟩, ⟨s, hs, T, hT, h.1⟩, ⟨s, hs, T, hT, h.1⟩]

/-- With probability at least p, all trees on [0,1] with property Q have loss at least R. -/
def LossGe (f : ℝ → ℝ) (n : ℕ) (R p : ℝ) (Q : ∀ X : List ℝ, Cut X → Tree X → Cut X → Prop) :
    Prop :=
  ∃ D : Set (Fin n → ℝ), MeasurableSet D ∧ p ≤ (iidLaw (densLaw f) n).real D ∧
    ∀ᵐ Y ∂iidLaw (densLaw f) n, Y ∈ D → ∀ (l r : Cut (List.ofFn Y)) (T : Tree (List.ofFn Y)),
      Root l r → Q _ l T r → R ≤ treeLoss f l T r

theorem LossGe.risk {n : ℕ} {R p : ℝ} {Q : ∀ X : List ℝ, Cut X → Tree X → Cut X → Prop}
    (hf : H1Density f) (h : LossGe f n R p Q) (hR : 0 ≤ R) : RiskGe f n (p*R) Q := by
  obtain ⟨D, hD, hp, h⟩ := h
  have := hf.dens.prob
  rw [hf.law_ext] at this
  refine ⟨D.indicator fun _ => R, (integrable_const _).indicator hD, ?_, ?_⟩
  · rw [integral_indicator_const _ hD, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hp hR
  · filter_upwards [h] with Y h l r T hroot hT
    by_cases hY : Y ∈ D
    · rw [indicator_of_mem hY]; exact h hY l r T hroot hT
    · rw [indicator_of_notMem hY]; exact treeLoss_nonneg hroot T

/-- `poor_event` for both rules, stated for one n at a time. -/
theorem low_floor (hf : SmoothDensity f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ (M₀ : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n → ∀ M : ℝ, M₀ ≤ M →
      M ≤ (n:ℝ)^(1/3:ℝ) →
        LossGe f n (c * Real.log (Real.log M) ^ (2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ)) (1-ε)
          fun _ l P r => ∃ A, LowFloor n M A ∧ PrunedCart A l P r := by
  obtain ⟨c, hc, H⟩ := poor_event hf hne
  refine ⟨c, hc, fun ε hε => ?_⟩
  obtain ⟨M₀, N, H⟩ := H ε hε
  refine ⟨M₀, N, fun n hn M h1 h2 => ?_⟩
  obtain ⟨D, hD, hp, h⟩ := H n hn M h1 h2
  refine ⟨D, hD, hp, ?_⟩
  filter_upwards [h] with Y h hY l r P hroot
  rintro ⟨A, hA, s, hs, T, hT, hP⟩
  exact h hY A s l r T P hA hs hroot hT hP

theorem LossGe.mono {n : ℕ} {R p : ℝ} {Q Q' : ∀ X : List ℝ, Cut X → Tree X → Cut X → Prop}
    (h : LossGe f n R p Q) (hQ : ∀ X l T r, Q' X l T r → Q X l T r) : LossGe f n R p Q' := by
  obtain ⟨D, hD, hp, h⟩ := h
  exact ⟨D, hD, hp, h.mono fun Y h hY l r T hR hT => h hY l r T hR (hQ _ _ _ _ hT)⟩

/-- The share of the scale n^(-1/3) left free by a floor h: min(n^(1/3), 1/(n^(1/3) h)). -/
def freedom (n : ℕ) (h : ℝ) : ℝ := min ((n:ℝ)^(1/3:ℝ)) (1/((n:ℝ)^(1/3:ℝ)*h))

theorem freedom_top {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n)
    (h0 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * h n) atTop (𝓝 0)) :
    Tendsto (fun n => freedom n (h n)) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 1/((n:ℝ)^(1/3:ℝ) * h n)) atTop atTop := by
    have h3 : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) * h n ∈ Ioi (0:ℝ) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have h4 : (0:ℝ) < n := by exact_mod_cast hn
      exact mul_pos (Real.rpow_pos_of_pos h4 _) (hpos n)
    have h5 := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h0, h3⟩)
    exact h5.congr fun n => (one_div _).symm
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [h1.eventually_ge_atTop b, h2.eventually_ge_atTop b] with n a1 a2
  exact le_min a1 a2

theorem freedom_mul {n : ℕ} {h : ℝ} (hn : 0 < n) (hh : 0 < h) :
    freedom n h * ((n:ℝ)^(1/3:ℝ) * h) ≤ 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : 0 < (n:ℝ)^(1/3:ℝ) * h := by positivity
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) this.le).trans
    (by rw [one_div, inv_mul_cancel₀ this.ne'])

/-- **Theorem 2, part 3.** Let f be a positive, nonconstant C^1 density on [0,1]. Allow cuts at
midpoints of consecutive observations that leave width at least w and at least k ≥ 1 observations on
both sides, and put h = max(w, k/n). If n^(1/3) h tends to 0 and M = min(n^(1/3), 1/(n^(1/3) h)),
then with probability tending to one all prunings of the CART trees at once have loss at least
c (log log M)^(2/3) n^(-2/3), and c depends on f alone. -/
theorem no_floor (hf : SmoothDensity f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (w : ℕ → ℝ) (k : ℕ → ℕ), (∀ n, 1 ≤ k n) →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * max (w n) (k n/n)) atTop (𝓝 0) →
      ∀ p < 1, ∀ᶠ n : ℕ in atTop, LossGe f n
        (c * Real.log (Real.log (freedom n (max (w n) (k n/n)))) ^ (2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ)) p
        fun _ => PrunedCart (floorRule (w n) (k n)) := by
  obtain ⟨c, hc, H⟩ := low_floor hf hne
  refine ⟨c, hc, fun w k hk h0 p hp => ?_⟩
  obtain ⟨M₀, N, H⟩ := H (1-p) (by linarith)
  -- change the value at n = 0, where k/n is 0
  let h (n : ℕ) : ℝ := if n = 0 then 1 else max (w n) (k n/n)
  have hh : ∀ n, 0 < h n := fun n => by
    by_cases hn : n = 0
    · simp [h, hn]
    · simp only [h, hn, ite_false]
      have h1 : (0:ℝ) < k n := by exact_mod_cast hk n
      have h2 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact lt_max_of_lt_right (by positivity)
  have he : ∀ n, 0 < n → h n = max (w n) (k n/n) := fun n hn => by simp [h, hn.ne']
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * h n) atTop (𝓝 0) := h0.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [he n hn])
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop N,
    (freedom_top hh ht).eventually_ge_atTop M₀] with n hn hN hM
  have hf' := freedom_mul hn (hh n)
  rw [he n hn] at hM hf'
  have := H n hN _ hM (min_le_left _ _)
  rw [sub_sub_cancel] at this
  exact this.mono fun X l P r h => ⟨_, .inl ⟨w n, k n, hf', rfl⟩, h⟩

/-- **Lower bound in Theorem 3.** The same for cuts at every real number with least width w > 0. If
w ≥ n^(-2/3), then M = n^(-1/3)/w. For smaller w it is n^(1/3). -/
theorem real_no_floor (hf : SmoothDensity f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℕ → ℝ, (∀ n, 0 < w n) →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 0) →
      ∀ p < 1, ∀ᶠ n : ℕ in atTop, LossGe f n
        (c * Real.log (Real.log (freedom n (w n))) ^ (2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ)) p
        fun _ => PrunedCart (realRule (w n)) := by
  obtain ⟨c, hc, H⟩ := low_floor hf hne
  refine ⟨c, hc, fun w hw h0 p hp => ?_⟩
  obtain ⟨M₀, N, H⟩ := H (1-p) (by linarith)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop N,
    (freedom_top hw h0).eventually_ge_atTop M₀] with n hn hN hM
  have := H n hN _ hM (min_le_left _ _)
  rw [sub_sub_cancel] at this
  exact this.mono fun X l P r h => ⟨_, .inr ⟨w n, freedom_mul hn (hw n), rfl⟩, h⟩

/-- If trees with property Q exist, the lower bounds for them are below the upper bounds. -/
theorem RiskGe.le_of {n : ℕ} {R R' : ℝ} {Q Q' : ∀ X : List ℝ, Cut X → Tree X → Cut X → Prop}
    (h : RiskGe f n R Q) (h' : RiskLe f n R' Q')
    (he : ∀ᵐ Y ∂iidLaw (densLaw f) n, ∃ (l r : Cut (List.ofFn Y)) (T : Tree (List.ofFn Y)),
      Root l r ∧ Q _ l T r ∧ Q' _ l T r) : R ≤ R' := by
  obtain ⟨B, hB, h1, h2⟩ := h
  obtain ⟨B', hB', h1', h2'⟩ := h'
  refine h1.trans (le_trans (integral_mono_ae hB hB' ?_) h1')
  filter_upwards [h2, h2', he] with Y a a' ⟨l, r, T, hR, hQ, hQ'⟩
  exact (a l r T hR hQ).trans (a' l r T hR hQ')

/-- The best pruning of a full tree grown with the score s. -/
def BestCart (f : ℝ → ℝ) {X : List ℝ} (s : Cut X → Cut X → ℝ) (A : Rule X) (l : Cut X) (P : Tree X)
    (r : Cut X) : Prop :=
  ∃ T, Grown A (scoreGain s) l T r ∧ BestPruning f l P T r

theorem BestCart.fit {X : List ℝ} {s : Cut X → Cut X → ℝ} {A : Rule X} {l r : Cut X} {P : Tree X}
    (h : BestCart f s A l P r) (hs : s = lsScore ∨ s = logScore) (lam : ℝ) :
    CartFit f lam A l P r := by
  obtain ⟨T, hT, hP⟩ := h
  exact ⟨s, hs, T, hT, .inr (.inr hP)⟩

/-- **Theorem 2, part 1.** Let f be a positive, nonconstant C^1 density on [0,1]. Allow cuts at
midpoints that leave width at least w and at least k ≥ 1 observations on both sides, where
h = max(w, k/n) ≤ 1, and grow the tree with either score s. The expected loss of the best pruning is
O(n^(-2/3)) if and only if h has the order n^(-1/3). -/
theorem usual_rate_iff (hf : SmoothDensity f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0) (w : ℕ → ℝ)
    (k : ℕ → ℕ) (s : ∀ X : List ℝ, Cut X → Cut X → ℝ)
    (hs : (s = fun _ => lsScore) ∨ s = fun _ => logScore) (hk : ∀ n, 1 ≤ k n)
    (h1 : ∀ᶠ n : ℕ in atTop, max (w n) (k n/n) ≤ 1) :
    (∃ K : ℝ, ∀ᶠ n : ℕ in atTop, RiskLe f n (K * (n:ℝ)^(-(2/3):ℝ)) fun X =>
        BestCart f (s X) (floorRule (w n) (k n))) ↔
      ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^(-(1/3):ℝ) ≤ max (w n) (k n/n) ∧
        max (w n) (k n/n) ≤ C * (n:ℝ)^(-(1/3):ℝ) := by
  have hsX (X : List ℝ) : s X = lsScore ∨ s X = logScore := by
    rcases hs with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  constructor
  · rintro ⟨K, hK⟩
    have hex (n : ℕ) : ∀ᵐ Y ∂iidLaw (densLaw f) n, ∃ (l r : Cut (List.ofFn Y))
        (T : Tree (List.ofFn Y)), Root l r ∧ BestCart f (s _) (floorRule (w n) (k n)) l T r := by
      filter_upwards [exists_root_ae hf.h1 n] with Y ⟨l, r, hR⟩
      obtain ⟨T, hT⟩ := exists_grown_floor (gain := scoreGain (s _)) (.inr (hk n)) (w := w n) l r
      obtain ⟨P, hP⟩ := exists_bestPruning f T l r
      exact ⟨l, r, P, hR, T, hT, hP⟩
    -- the floor is not too small
    obtain ⟨c, hc, H⟩ := low_floor hf hne
    obtain ⟨M₀, N, H⟩ := H (1/2) (by norm_num)
    have htop : Tendsto (fun x : ℝ => c/2 * Real.log (Real.log x)^(2/3:ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) ((tendsto_rpow_atTop (by norm_num)).comp
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
    obtain ⟨M, hM1, hM0, hMK, hMl⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop M₀).and
      ((htop.eventually_gt_atTop K).and
        (Real.tendsto_log_atTop.eventually_ge_atTop 1)))).exists
    have hr : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have low : ∀ᶠ n : ℕ in atTop, 1/M * (n:ℝ)^(-(1/3):ℝ) ≤ max (w n) (k n/n) := by
      filter_upwards [hK, eventually_gt_atTop 0, eventually_ge_atTop N, hr.eventually_ge_atTop M]
        with n hKn hn hN hnM
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      by_contra hneg
      have hlow : M * ((n:ℝ)^(1/3:ℝ) * max (w n) (k n/n)) ≤ 1 := by
        have hr0 : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
        have := (not_le.mp hneg).le
        rw [Real.rpow_neg hn'.le, one_div, ← mul_inv, le_inv_comm₀ (lt_max_of_lt_right
          (div_pos (by exact_mod_cast hk n) hn')) (by positivity), ← one_div,
          le_div_iff₀ (lt_max_of_lt_right (div_pos (by exact_mod_cast hk n) hn'))] at this
        linarith
      have h2 := (H n hN M hM0 hnM).risk hf.h1 (by
        have := Real.log_nonneg hMl
        positivity)
      have h3 := h2.le_of hKn (by
        filter_upwards [hex n] with Y ⟨l, r, T, hR, hT⟩
        exact ⟨l, r, T, hR, ⟨_, .inl ⟨w n, k n, hlow, rfl⟩, (hT.fit (hsX _) 0).pruned⟩, hT⟩)
      have h4 : 0 < (n:ℝ)^(-(2/3):ℝ) := by positivity
      have h5 := mul_lt_mul_of_pos_right hMK h4
      linarith
    -- the floor is not too large
    obtain ⟨K₁, K₂, N', hK₁, -, H'⟩ := floor_order hf hne one_pos (le_refl (0:ℝ))
    obtain ⟨C, hC1, hCK⟩ : ∃ C : ℝ, 1 ≤ C ∧ K < K₁*C^2 := by
      refine ⟨max 1 (|K|/K₁+1), le_max_left _ _, ?_⟩
      set C := max 1 (|K|/K₁+1)
      have a1 : 1 ≤ C := le_max_left _ _
      have a2 : |K|/K₁+1 ≤ C := le_max_right _ _
      have a3 : |K| < K₁*C := by
        rw [mul_comm, ← div_lt_iff₀ hK₁]; linarith
      have a4 : K₁*C ≤ K₁*C^2 := by gcongr; exact le_self_pow₀ a1 two_ne_zero
      linarith [le_abs_self K]
    refine ⟨1/M, C, by positivity, ?_⟩
    filter_upwards [low, hK, h1, eventually_gt_atTop 0, eventually_ge_atTop N'] with n hl hKn h1n
      hn hN
    refine ⟨hl, ?_⟩
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    by_contra hneg
    have hneg := not_le.mp hneg
    have h2 := (H' n hN (w n) (k n) (le_trans (by gcongr) hneg.le) h1n).1
    have h3 := h2.le_of hKn (by
      filter_upwards [hex n] with Y ⟨l, r, T, hR, hT⟩
      exact ⟨l, r, T, hR, hT.fit (hsX _) 0, hT⟩)
    have e : ((n:ℝ)^(-(1/3):ℝ))^2 = (n:ℝ)^(-(2/3):ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    have h4 : 0 < (n:ℝ)^(-(2/3):ℝ) := by positivity
    have h5 : (C * (n:ℝ)^(-(1/3):ℝ))^2 ≤ max (w n) (k n/n)^2 := by gcongr
    rw [mul_pow, e] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 hK₁.le
    have h7 := mul_lt_mul_of_pos_right hCK h4
    linarith
  · rintro ⟨c, C, hc, h⟩
    obtain ⟨K, N, H⟩ := floor_usual_rate hf.h1 hf.lower (C := C) hc (le_refl (0:ℝ))
    refine ⟨K, ?_⟩
    filter_upwards [h, eventually_ge_atTop N] with n h hn
    exact (H n hn (w n) (k n) h.1 h.2).mono le_rfl fun _ _ _ _ h => BestCart.fit h (hsX _) 0

/-- For 1/2 + x a least count of five observations is not enough. With high probability the loss is
at least c (log log n^(1/3))^(2/3) n^(-2/3), however the tree is pruned. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ p < 1, ∀ᶠ n : ℕ in atTop, LossGe line n
    (c * Real.log (Real.log (freedom n (max 0 ((5:ℕ)/n)))) ^ (2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ)) p
    fun _ => PrunedCart (floorRule 0 5) := by
  obtain ⟨c, hc, H⟩ := no_floor line_smooth line_ne
  refine ⟨c, hc, H (fun _ => 0) (fun _ => 5) (fun _ => by norm_num) ?_⟩
  have h1 : Tendsto (fun n : ℕ => 5*(n:ℝ)^(-(2/3):ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 2/3 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul 5
    simpa using this
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [max_eq_right (by positivity)]
  have : (n:ℝ)^(-(2/3):ℝ) = (n:ℝ)^(1/3:ℝ)/n := by
    rw [← Real.rpow_sub_one hn'.ne']; norm_num
  rw [this]; push_cast; ring

end GrownTree
