import NoFloor.Bound
import Mathlib.Tactic

/-! # Likelihood with a high price needs no least width

The best tree by likelihood, and the best pruning of a grown tree, have the rate n^(-2/3) for
every least width w_n of smaller order than n^(-1/3). The value w_n = 0 is allowed. -/
open Set MeasureTheory Real Filter Topology
noncomputable section
namespace OracleCount.NoFloor
open AllowedBins CutTree GeneralPilot

/-- The two ways to fit by likelihood, for almost every sample: the best tree on the menu, or grow a
tree first and then prune it. "Best" means within 1 of the best score minus price per bin. -/
inductive Fits (f : ℝ → ℝ) (price w : ℝ) {n : ℕ} (S : (Fin n → ℝ) → ℝ × ℝ → Set ℝ)
    (fit : (Fin n → ℝ) → Bins) : Prop
  | best (h : ∀ᵐ X ∂sampleLaw f n,
      NearBest .likelihood price (fun B => B.card) X (treeMenu (S X) w) (fit X)) : Fits f price w S fit
  | pruned (t : (Fin n → ℝ) → CutTree) (ht : ∀ᵐ X ∂sampleLaw f n, Grown (S X) w (t X))
      (h : ∀ᵐ X ∂sampleLaw f n,
        NearBest .likelihood price (fun B => B.card) X (prunings (t X)) (fit X)) : Fits f price w S fit

variable {F : Finset ℝ} {S : ℝ × ℝ → Set ℝ} {n : ℕ} {X : Fin n → ℝ} {η price w : ℝ} {f : ℝ → ℝ}

theorem family_menu (hη : 0 < η) (hη1 : η ≤ 1/2) (hS : ∀ e, (S e).Nonempty ∧ S e ⊆ Icc η (1-η))
    (hT : 1 ≤ (n:ℝ)^(1/3:ℝ)) (hw : w ≤ η*(1/(n:ℝ)^(1/3:ℝ))) :
    Family S η n {t | t.Uses S 0 1 ∧ ∀ e ∈ t.bins 0 1, w ≤ e.2-e.1} := by
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := zero_lt_one.trans_le hT
  refine ⟨fun t ht => ht.1, fun t ht s hs => ⟨hs.uses ht.1, fun e he => ?_⟩, ?_⟩
  · obtain ⟨g, hg, h2, h3⟩ := hs.covers hη (ht.1.balanced fun e => (hS e).2) zero_lt_one e he
    linarith [ht.2 g hg]
  · obtain ⟨t, h1, h2⟩ := exists_even hη hη1 hS (τ := 1/(n:ℝ)^(1/3:ℝ)) (by positivity) zero_lt_one
      (by rw [sub_zero, mul_one_div, div_le_one hT0]; linarith)
    exact ⟨t, ⟨h1, fun e he => hw.trans (h2 e he).1⟩, h2⟩

theorem family_prunings {t : CutTree} (hη : 0 < η) (hη1 : η ≤ 1/2)
    (hS : ∀ e, (S e).Nonempty ∧ S e ⊆ Icc η (1-η)) (hT : 1 ≤ (n:ℝ)^(1/3:ℝ))
    (hw : w ≤ η*(1/(n:ℝ)^(1/3:ℝ))) (ht : Grown S w t) : Family S η n {s | Prunes s t} := by
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := zero_lt_one.trans_le hT
  refine ⟨fun s hs => Prunes.uses hs ht.1, fun s hs u hu => Prunes.trans hu hs, ?_⟩
  refine exists_trim (τ := 1/(n:ℝ)^(1/3:ℝ)) hη (ht.1.balanced fun e => (hS e).2) zero_lt_one
    (by rw [sub_zero, mul_one_div, div_le_one hT0]; linarith) fun e he => ?_
  by_contra! hlt
  obtain ⟨p, hp⟩ := (hS e).1
  have hp' := (hS e).2 hp
  have h0 : 0 < e.2-e.1 := lt_trans (by positivity) hlt
  have h3 : w ≤ η*(e.2-e.1) := hw.trans (mul_le_mul_of_nonneg_left hlt.le hη.le)
  exact ht.2.2 e he p hp ⟨h3.trans (mul_le_mul_of_nonneg_right hp'.1 h0.le),
    h3.trans (mul_le_mul_of_nonneg_right (by linarith [hp'.2]) h0.le)⟩

theorem share (hF : F.Nonempty) (hF1 : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ p ∈ F, η ≤ p ∧ p ≤ 1-η := by
  obtain ⟨q, hq, hmin⟩ := F.exists_min_image (fun p => min p (1-p)) hF
  have h1 := hF1 q hq
  refine ⟨min q (1-q), lt_min h1.1 (by linarith [h1.2]), ?_, fun r hr => ?_⟩
  · rcases le_total q (1/2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  · have h2 := hmin r hr
    exact ⟨h2.trans (min_le_left _ _), by linarith [h2.trans (min_le_right r (1-r))]⟩

/-- **Likelihood with a high price needs no least width.** Let F be a finite set of fractions in
(0,1). The offers may depend on the sample and on the bin, but lie in F. Let the density be
absolutely continuous with a square integrable derivative and lie between m > 0 and M. Then there
is a price, which depends on F, m and M only, such that at every higher price both ways to fit
have mean loss at most C n^(-2/3) and at most C n^(1/3) bins on average. This holds for all least
widths w_n with n^(1/3) w_n → 0, also for w_n = 0. -/
theorem no_floor (hF : F.Nonempty) (hF1 : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) {m M : ℝ} (hm : 0 < m)
    (hM : 0 < M) :
    ∃ price₀ : ℝ, 0 < price₀ ∧ ∀ price ≥ price₀, ∀ f : ℝ → ℝ, H1Density f →
      (∀ x ∈ Icc (0:ℝ) 1, m ≤ f x ∧ f x ≤ M) →
      ∃ C : ℝ, ∀ w : ℕ → ℝ, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 0) →
        ∀ᶠ n : ℕ in atTop, ∀ (S : (Fin n → ℝ) → ℝ × ℝ → Set ℝ) (fit : (Fin n → ℝ) → Bins),
          (∀ X e, (S X e).Nonempty ∧ S X e ⊆ F) → Fits f price (w n) S fit →
          AEStronglyMeasurable (fun X => histLoss f X (fit X)) (sampleLaw f n) →
          AEStronglyMeasurable (fun X => ((fit X).card : ℝ)) (sampleLaw f n) →
          Integrable (fun X => histLoss f X (fit X)) (sampleLaw f n) ∧
          ∫ X, histLoss f X (fit X) ∂sampleLaw f n ≤ C*(n:ℝ)^(-(2/3):ℝ) ∧
          Integrable (fun X => ((fit X).card : ℝ)) (sampleLaw f n) ∧
          ∫ X, ((fit X).card : ℝ) ∂sampleLaw f n ≤ C*(n:ℝ)^(1/3:ℝ) := by
  obtain ⟨η, hη, hη1, hFη⟩ := share hF hF1
  obtain ⟨p, hp, h⟩ := uniform hFη hη hη1 hm hM
  refine ⟨p, hp, fun price hpr f hf hs => ?_⟩
  obtain ⟨C, hC⟩ := h price hpr f hf ⟨fun x hx => (hs x hx).2, fun _ x hx => (hs x hx).1⟩
  refine ⟨C, fun w hw => ?_⟩
  filter_upwards [hC, hw.eventually_le_const hη, eventually_gt_atTop 0] with n ⟨U, hU, hUm, hUb⟩ hw hn
    S fit hS hfit m1 m2
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 1 ≤ (n:ℝ)^(1/3:ℝ) := one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hwT : w n ≤ η*(1/(n:ℝ)^(1/3:ℝ)) := by
    rw [mul_one_div, le_div_iff₀ (zero_lt_one.trans_le hT), mul_comm]; exact hw
  have hSη X e : (S X e).Nonempty ∧ S X e ⊆ Icc η (1-η) :=
    ⟨(hS X e).1, fun p hp => hFη p ((hS X e).2 hp)⟩
  have hb : ∀ᵐ X ∂sampleLaw f n, n*histLoss f X (fit X) + (fit X).card ≤ U X := by
    cases hfit with
    | best h =>
      filter_upwards [hUb, h] with X hX hB
      obtain ⟨⟨t, h1, h2, h3⟩, h4⟩ := hB
      rw [h3] at h4 ⊢
      exact hX (S X) _ t (fun e => (hS X e).2) (family_menu hη hη1 (hSη X) hT hwT)
        ⟨⟨h1, h2⟩, fun s hs => h4 _ ⟨s, hs.1, hs.2, rfl⟩⟩
    | pruned t ht h =>
      filter_upwards [hUb, ht, h] with X hX hG hB
      obtain ⟨⟨s, h1, h3⟩, h4⟩ := hB
      rw [h3] at h4 ⊢
      exact hX (S X) _ s (fun e => (hS X e).2) (family_prunings hη hη1 (hSη X) hT hwT hG)
        ⟨h1, fun u hu => h4 _ ⟨u, hu, rfl⟩⟩
  have hb1 : ∀ᵐ X ∂sampleLaw f n, histLoss f X (fit X) ≤ U X/n := by
    filter_upwards [hb] with X hX
    rw [le_div_iff₀' hn']
    linarith [Nat.cast_nonneg (α := ℝ) (fit X).card]
  have hb2 : ∀ᵐ X ∂sampleLaw f n, ((fit X).card : ℝ) ≤ U X := by
    filter_upwards [hb] with X hX
    linarith [mul_nonneg hn'.le (histLoss_nonneg f X (fit X))]
  have i1 : Integrable (fun X => histLoss f X (fit X)) (sampleLaw f n) :=
    (hU.div_const _).mono' m1 (hb1.mono fun X hX => by
      rwa [Real.norm_of_nonneg (histLoss_nonneg f X _)])
  have i2 : Integrable (fun X => ((fit X).card : ℝ)) (sampleLaw f n) :=
    hU.mono' m2 (hb2.mono fun X hX => by rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)])
  refine ⟨i1, ?_, i2, (integral_mono_ae i2 hU hb2).trans hUm⟩
  refine (integral_mono_ae i1 (hU.div_const _) hb1).trans ?_
  rw [integral_div, div_le_iff₀ hn', mul_assoc, ← rpow_add_one hn'.ne']
  norm_num at hUm ⊢
  exact hUm

end OracleCount.NoFloor
