import Greedy.GrownTinyUp
import Greedy.GrownExample

/-!
# The order of the loss for very small least widths

`ls_tiny_order` and `log_tiny_order` are the last two rows of Theorem 2 of
oracle/entries/fitted-trees.md. They join GrownTinyLow.lean and GrownTinyUp.lean. The minimum with 1
also covers the widths below n^(-2) and e^(-n)/n, where the loss does not tend to zero.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount

variable {f : ℝ → ℝ}

/-- One bin has bounded loss, so the best pruning has. -/
theorem RiskLe.capped (hf : H1Density f) : ∃ G : ℝ, 0 ≤ G ∧ ∀ (n : ℕ), 0 < n →
    ∀ (s : ∀ X : List ℝ, Cut X → Cut X → ℝ) (A : ∀ X : List ℝ, Rule X) (K Δ : ℝ), 0 ≤ K → 0 ≤ Δ →
    RiskLe f n (K*Δ^(2/3:ℝ)) (fun X => BestCart f (s X) (A X)) →
    RiskLe f n ((K+G)*(min 1 Δ)^(2/3:ℝ)) fun X => BestCart f (s X) (A X) := by
  obtain ⟨G, hG, H⟩ := best_risk hf
  refine ⟨G, hG, fun n hn s A K Δ hK hΔ h => ?_⟩
  rcases le_total Δ 1 with h1 | h1
  · rw [min_eq_right h1]
    refine h.mono ?_ fun _ _ _ _ h => h
    have : 0 ≤ Δ^(2/3:ℝ) := by positivity
    nlinarith
  · rw [min_eq_left h1, Real.one_rpow]
    have hprob : IsProbabilityMeasure (densLaw f) := by rw [← hf.law_ext]; exact hf.dens.prob
    refine (H n hn 0 1 le_rfl s A (fun _ => False) measureReal_le_one
      (fun _ h => h.elim)).mono ?_ fun _ _ _ _ h => h
    linarith

theorem BestCart.prunedBy {X : List ℝ} {s : Cut X → Cut X → ℝ} {A : Rule X} {l r : Cut X} {P : Tree X}
    (h : BestCart f s A l P r) : PrunedBy s A l P r := by
  obtain ⟨T, hT, hP⟩ := h
  exact ⟨T, hT, hP.1⟩

theorem steep_ne (hf : SmoothDensity f) (h : ∀ x ∈ Icc (0:ℝ) 1, derivWithin f (Icc 0 1) x ≠ 0) :
    ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0 := by
  obtain ⟨κ, hs⟩ := steep_slopeOn hf.smooth h
  refine ⟨1, by simp, fun e => ?_⟩
  have := hs.pos
  rcases hs.slope with h | h <;>
  · have := h 0 1 le_rfl zero_le_one le_rfl
    rw [e] at this; linarith

theorem tiny_zero {w : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) (hw : ∀ n, 0 < w n)
    (hwn : ∀ᶠ n : ℕ in atTop, w n ≤ (n:ℝ)^(-(1+ε))) :
    Tendsto (fun n : ℕ => n * w n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (hw n).le) ?_ h1
  filter_upwards [hwn, eventually_gt_atTop 0] with n h hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc (n:ℝ)*w n ≤ (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(1+ε)) := by rw [Real.rpow_one]; gcongr
    _ = _ := by rw [← Real.rpow_add hn']; congr 1; ring

/-- **Theorem 2, least squares and very small widths.** Let f be a positive C^1 density on [0,1]
whose derivative has no zero, and let 0 < w ≤ n^(-1-ε). The expected loss of the best pruning has the
order min(1, 1/(n^2 w))^(2/3). -/
theorem ls_tiny_order (hf : SmoothDensity f)
    (h : ∀ x ∈ Icc (0:ℝ) 1, derivWithin f (Icc 0 1) x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ ∀ w : ℕ → ℝ, (∀ n, 0 < w n) → (∀ᶠ n : ℕ in atTop, w n ≤ (n:ℝ)^(-(1+ε))) →
      ∀ᶠ n : ℕ in atTop, RiskOrder f n K₁ K₂ (min 1 (1/(n^2*w n))^(2/3:ℝ))
        fun _ => BestCart f lsScore (realRule (w n)) := by
  obtain ⟨c, hc, L⟩ := ls_tiny hf (steep_ne hf h)
  obtain ⟨K, N, hK, U⟩ := tiny_up hf h hε
  obtain ⟨G, hG, V⟩ := RiskLe.capped hf.h1
  refine ⟨1/2*c, K+G, by positivity, fun w hw hwn => ?_⟩
  filter_upwards [L w hw (tiny_zero hε hw hwn) (1/2) (by norm_num), hwn, eventually_ge_atTop N,
    eventually_gt_atTop 0] with n h1 h2 h3 h4
  have hwp := hw n
  refine ⟨?_, V n h4 (fun _ => lsScore) (fun _ => realRule (w n)) K _ hK (by positivity)
    (U n h3 (w n) hwp h2).1⟩
  rw [mul_assoc]
  exact (h1.mono fun _ _ _ _ h => h.prunedBy).risk hf.h1 (by positivity)

/-- **Theorem 2, likelihood and very small widths.** The same with the order
min(1, log(1/(n w))/n)^(2/3). -/
theorem log_tiny_order (hf : SmoothDensity f)
    (h : ∀ x ∈ Icc (0:ℝ) 1, derivWithin f (Icc 0 1) x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ ∀ w : ℕ → ℝ, (∀ n, 0 < w n) → (∀ᶠ n : ℕ in atTop, w n ≤ (n:ℝ)^(-(1+ε))) →
      ∀ᶠ n : ℕ in atTop, RiskOrder f n K₁ K₂ (min 1 (Real.log (1/(n*w n))/n)^(2/3:ℝ))
        fun _ => BestCart f logScore (realRule (w n)) := by
  obtain ⟨c, hc, L⟩ := log_tiny hf (steep_ne hf h)
  obtain ⟨K, N, hK, U⟩ := tiny_up hf h hε
  obtain ⟨G, hG, V⟩ := RiskLe.capped hf.h1
  refine ⟨1/2*c, K+G, by positivity, fun w hw hwn => ?_⟩
  have h0 := tiny_zero hε hw hwn
  filter_upwards [L w hw h0 (1/2) (by norm_num), hwn, eventually_ge_atTop N,
    eventually_gt_atTop 0, h0.eventually_lt_const one_pos] with n h1 h2 h3 h4 h5
  have hwp := hw n
  have hn' : (0:ℝ) < n := by exact_mod_cast h4
  have hl : 0 ≤ Real.log (1/(n*w n)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; linarith)
  refine ⟨?_, V n h4 (fun _ => logScore) (fun _ => realRule (w n)) K _ hK (by positivity)
    (U n h3 (w n) hwp h2).2⟩
  rw [mul_assoc]
  exact (h1.mono fun _ _ _ _ h => h.prunedBy).risk hf.h1 (by positivity)

theorem line_steep : ∀ x ∈ Icc (0:ℝ) 1, derivWithin line (Icc 0 1) x ≠ 0 := fun x hx => by
  have h : HasDerivAt line 1 x := by unfold line; exact (hasDerivAt_id x).const_add _
  rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
  exact one_ne_zero

/-- For 1/2 + x and least width n^(-3/2), least squares has expected loss of order n^(-1/3). -/
example : ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ ∀ᶠ n : ℕ in atTop, RiskOrder line n K₁ K₂ ((n:ℝ)^(-(1/3):ℝ))
    fun _ => BestCart line lsScore (realRule ((n:ℝ)^(-(3/2):ℝ))) := by
  obtain ⟨K₁, K₂, hK, H⟩ := ls_tiny_order line_smooth line_steep (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨K₁, K₂, hK, ?_⟩
  -- at n = 0 the width is set to 1
  have := H (fun n => if n = 0 then 1 else (n:ℝ)^(-(3/2):ℝ)) (fun n => by
    split_ifs with h
    · exact one_pos
    · have : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
      positivity) (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ite_eq_right hn.ne']; norm_num)
  filter_upwards [this, eventually_gt_atTop 0] with n h hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [ite_eq_right hn.ne'] at h
  have e : 1/((n:ℝ)^2*(n:ℝ)^(-(3/2):ℝ)) = (n:ℝ)^(-(1/2):ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn', one_div, ← Real.rpow_neg hn'.le]; norm_num
  rw [e, min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)),
    ← Real.rpow_mul hn'.le] at h
  norm_num at h ⊢
  exact h

end GrownTree
