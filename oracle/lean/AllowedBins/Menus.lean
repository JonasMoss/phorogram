module
public import AllowedBins.Main
public import AllowedBins.Trees
import Mathlib.Tactic

/-! # Trees with balanced cuts

The offered fractions may depend on the sample and on the bin. Both the best tree and the best
pruning of a grown tree have the rate n^(-2/3) at a high enough price per bin. -/
open Set MeasureTheory Real Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open GeneralPilot
namespace CutTree

variable {η l r τ : ℝ} {t u s : CutTree} {S : ℝ × ℝ → Set ℝ}

theorem Prunes.covers (hs : Prunes s t) (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) :
    ∀ e ∈ s.bins l r, ∃ g ∈ t.bins l r, e.1 ≤ g.1 ∧ g.2 ≤ e.2 := by
  induction hs generalizing l r with
  | stop t =>
    intro e he
    simp only [bins, Finset.mem_singleton] at he
    subst he
    obtain ⟨g, hg⟩ := Finset.card_pos.1 (card_pos (t := t) (l := l) (r := r))
    have := (bins_facts hη ht hlr).1 g hg
    exact ⟨g, hg, this.1, this.2.2⟩
  | keep p _ _ h1 h2 =>
    obtain ⟨k1, k2⟩ := cut_in hη ht.1 hlr
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨g, hg, h⟩ := h1 ht.2.1 k1 e he
      exact ⟨g, Finset.mem_union_left _ hg, h⟩
    · obtain ⟨g, hg, h⟩ := h2 ht.2.2 k2 e he
      exact ⟨g, Finset.mem_union_right _ hg, h⟩

/-- Stop at the first bin of width at most τ on every branch. -/
theorem exists_trim (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) (h0 : η*τ ≤ r-l)
    (hle : ∀ e ∈ t.bins l r, e.2-e.1 ≤ τ) :
    ∃ s, Prunes s t ∧ ∀ e ∈ s.bins l r, η*τ ≤ e.2-e.1 ∧ e.2-e.1 ≤ τ := by
  have stop {t : CutTree} {l r : ℝ} (h0 : η*τ ≤ r-l) (h : r-l ≤ τ) : ∃ s, Prunes s t ∧
      ∀ e ∈ s.bins l r, η*τ ≤ e.2-e.1 ∧ e.2-e.1 ≤ τ := by
    refine ⟨leaf, .stop t, fun e he => ?_⟩
    simp only [bins, Finset.mem_singleton] at he
    subst he
    exact ⟨h0, h⟩
  induction t generalizing l r with
  | leaf => exact stop h0 (hle (l,r) (Finset.mem_singleton_self _))
  | node p t u iht ihu =>
    rcases le_or_gt (r-l) τ with h | h
    · exact stop h0 h
    obtain ⟨k1, k2⟩ := cut_in hη ht.1 hlr
    have hw := sub_pos.2 hlr
    have j1 : η*τ ≤ p*(r-l) := by
      calc _ ≤ η*(r-l) := mul_le_mul_of_nonneg_left h.le hη.le
        _ ≤ _ := mul_le_mul_of_nonneg_right ht.1.1 hw.le
    have j2 : η*τ ≤ (1-p)*(r-l) := by
      calc _ ≤ η*(r-l) := mul_le_mul_of_nonneg_left h.le hη.le
        _ ≤ _ := mul_le_mul_of_nonneg_right ht.1.2 hw.le
    obtain ⟨s1, a1, a2⟩ := iht ht.2.1 k1 (by linarith) fun e he =>
      hle e (Finset.mem_union_left _ he)
    obtain ⟨s2, b1, b2⟩ := ihu ht.2.2 k2 (by linarith) fun e he =>
      hle e (Finset.mem_union_right _ he)
    refine ⟨node p s1 s2, .keep p a1 b1, fun e he => ?_⟩
    rcases Finset.mem_union.1 he with he | he
    · exact a2 e he
    · exact b2 e he

/-- A menu with something to offer for each bin has a tree with bins of width between ητ and τ. -/
theorem exists_even (hη : 0 < η) (hη1 : η ≤ 1/2) (hS : ∀ e, (S e).Nonempty ∧ S e ⊆ Icc η (1-η))
    (hτ : 0 < τ) (hlr : l < r) (h0 : η*τ ≤ r-l) :
    ∃ t : CutTree, t.Uses S l r ∧ ∀ e ∈ t.bins l r, η*τ ≤ e.2-e.1 ∧ e.2-e.1 ≤ τ := by
  have key (k : ℕ) : ∀ l r : ℝ, l < r → η*τ ≤ r-l → (1-η)^k*(r-l) ≤ τ →
      ∃ t : CutTree, t.Uses S l r ∧ ∀ e ∈ t.bins l r, η*τ ≤ e.2-e.1 ∧ e.2-e.1 ≤ τ := by
    induction k with
    | zero =>
      intro l r _ h0 h
      refine ⟨leaf, trivial, fun e he => ?_⟩
      simp only [bins, Finset.mem_singleton] at he
      subst he
      exact ⟨h0, by simpa using h⟩
    | succ k ih =>
      intro l r hlr h0 h
      rcases le_or_gt (r-l) τ with h' | h'
      · refine ⟨leaf, trivial, fun e he => ?_⟩
        simp only [bins, Finset.mem_singleton] at he
        subst he
        exact ⟨h0, h'⟩
      obtain ⟨p, hp⟩ := (hS (l,r)).1
      have hp' := (hS (l,r)).2 hp
      have hb : η ≤ p ∧ η ≤ 1-p := ⟨hp'.1, by linarith [hp'.2]⟩
      obtain ⟨k1, k2⟩ := cut_in hη hb hlr
      have hw := sub_pos.2 hlr
      have hq : 0 ≤ 1-η := by linarith
      have hpow : 0 ≤ (1-η)^k := pow_nonneg hq k
      have side (q : ℝ) (hq1 : η ≤ q) (hq2 : q ≤ 1-η) :
          η*τ ≤ q*(r-l) ∧ (1-η)^k*(q*(r-l)) ≤ τ := by
        constructor
        · calc _ ≤ η*(r-l) := mul_le_mul_of_nonneg_left h'.le hη.le
            _ ≤ _ := mul_le_mul_of_nonneg_right hq1 hw.le
        · refine le_trans ?_ h
          rw [pow_succ, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq2 hw.le) hpow
      have c1 := side p hb.1 hp'.2
      have c2 := side (1-p) hb.2 (by linarith [hb.1])
      obtain ⟨t, a1, a2⟩ := ih l (l+p*(r-l)) k1 (by linarith [c1.1])
        (by rw [show l+p*(r-l)-l = p*(r-l) by ring]; exact c1.2)
      obtain ⟨u, b1, b2⟩ := ih (l+p*(r-l)) r k2 (by linarith [c2.1])
        (by rw [show r-(l+p*(r-l)) = (1-p)*(r-l) by ring]; exact c2.2)
      refine ⟨node p t u, ⟨hp, a1, b1⟩, fun e he => ?_⟩
      rcases Finset.mem_union.1 he with he | he
      · exact a2 e he
      · exact b2 e he
  have h1 : Tendsto (fun k : ℕ => (1-η)^k*(r-l)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1-η by linarith)
      (show 1-η < 1 by linarith)).mul_const (r-l)
  obtain ⟨k, hk⟩ := (h1.eventually_le_const hτ).exists
  exact key k l r hlr h0 hk

end CutTree

open CutTree

/-- The bins of all trees whose cuts use offered fractions and whose bins have width at least w. -/
def treeMenu (S : ℝ × ℝ → Set ℝ) (w : ℝ) : Set Bins :=
  {B | ∃ t : CutTree, t.Uses S 0 1 ∧ (∀ e ∈ t.bins 0 1, w ≤ e.2-e.1) ∧ B = t.bins 0 1}

/-- The bins of all prunings of the tree t. -/
def prunings (t : CutTree) : Set Bins := {B | ∃ s, Prunes s t ∧ B = s.bins 0 1}

/-- A **fully grown** tree: it uses offered fractions, its bins have width at least w, and no
further offered cut leaves width at least w on both sides. Nothing is asked of the rule that
chose the cuts, so CART is included. -/
def Grown (S : ℝ × ℝ → Set ℝ) (w : ℝ) (t : CutTree) : Prop :=
  t.Uses S 0 1 ∧ (∀ e ∈ t.bins 0 1, w ≤ e.2-e.1) ∧
    ∀ e ∈ t.bins 0 1, ∀ p ∈ S e, ¬ (w ≤ p*(e.2-e.1) ∧ w ≤ (1-p)*(e.2-e.1))

/-- The two ways to fit: the best tree on the menu, or grow a tree first and then prune it. -/
inductive Fits (s : Score) (price w : ℝ) {n : ℕ} (S : (Fin n → ℝ) → ℝ × ℝ → Set ℝ)
    (fit : (Fin n → ℝ) → Bins) : Prop
  | best (h : ∀ X, NearBest s price (fun B => B.card) X (treeMenu (S X) w) (fit X)) : Fits s price w S fit
  | pruned (t : (Fin n → ℝ) → CutTree) (ht : ∀ X, Grown (S X) w (t X))
      (h : ∀ X, NearBest s price (fun B => B.card) X (prunings (t X)) (fit X)) : Fits s price w S fit

/-- **Balanced cuts and a high enough price per bin.** Let every offered cut leave at least the
share η of its bin on both sides. The offers may depend on the sample and on the bin. Let the least
width w_n be at least a log n / n and of smaller order than n^(-1/3). Then the best tree, and the
best pruning of any fully grown tree, have mean loss O(n^(-2/3)) and O(n^(1/3)) bins on average. -/
theorem balanced_rate (s : Score) {η a m M : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2) (ha : 0 < a)
    (hm : 0 < m) (hM : 0 < M) :
    ∃ price₀ : ℝ, 0 < price₀ ∧ ∀ price ≥ price₀, ∀ f : ℝ → ℝ, H1Density f → Suits s m M f →
      ∃ C : ℝ, ∀ w : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, a*log n/n ≤ w n) →
        Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 0) →
        ∀ᶠ n : ℕ in atTop, ∀ (S : (Fin n → ℝ) → ℝ × ℝ → Set ℝ) (fit : (Fin n → ℝ) → Bins),
          (∀ X e, (S X e).Nonempty ∧ S X e ⊆ Icc η (1-η)) → Fits s price (w n) S fit →
          AEStronglyMeasurable (fun X => histLoss f X (fit X)) (sampleLaw f n) →
          AEStronglyMeasurable (fun X => ((fit X).card : ℝ)) (sampleLaw f n) →
          Integrable (fun X => histLoss f X (fit X)) (sampleLaw f n) ∧
          ∫ X, histLoss f X (fit X) ∂sampleLaw f n ≤ C*(n:ℝ)^(-(2/3):ℝ) ∧
          Integrable (fun X => ((fit X).card : ℝ)) (sampleLaw f n) ∧
          ∫ X, ((fit X).card : ℝ) ∂sampleLaw f n ≤ C*(n:ℝ)^(1/3:ℝ) := by
  have hη2 : η ≤ 1 := by linarith
  have hΛ : 0 ≤ log (1/η) := log_nonneg (by rw [one_div]; exact (one_le_inv₀ hη).2 hη2)
  obtain ⟨p, hp, h⟩ := price_rate s (β := 1+4*log (1/η)) ha (by positivity) hm hM
  refine ⟨p, hp, fun price hpr f hf hs => ?_⟩
  obtain ⟨C, hC⟩ := h price hpr (1/η) (by positivity) f hf hs
  refine ⟨C, fun w hw1 hw2 => ?_⟩
  filter_upwards [hC, hw1, hw2.eventually_le_const hη, eventually_gt_atTop 0] with n hC hw1 hw2 hn
    S fit hS hfit m1 m2
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT1 : 1 ≤ T := one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have hwT : w n ≤ η*(1/T) := by rw [mul_one_div, le_div_iff₀ hT0, mul_comm]; exact hw2
  have hηT : η*(1/T) ≤ 1 := by
    rw [mul_one_div, div_le_one hT0]; linarith
  -- balanced trees with bins of width at least w are allowed
  have hall (t : CutTree) (ht : t.Balanced η) (hwt : ∀ e ∈ t.bins 0 1, w n ≤ e.2-e.1) :
      FreePartition (t.bins 0 1) ∧ (∀ e ∈ t.bins 0 1, a*log n/n ≤ e.2-e.1) ∧
      (t.bins 0 1).card + variation (t.bins 0 1) ≤ (1+4*log (1/η))*((t.bins 0 1).card:ℝ) := by
    refine ⟨bins_free hη ht, fun e he => hw1.trans (hwt e he), ?_⟩
    have := variation_le hη hη2 ht
    linarith
  have hgood (t : CutTree) (ht : t.Balanced η)
      (hwt : ∀ e ∈ t.bins 0 1, η*(1/T) ≤ e.2-e.1 ∧ e.2-e.1 ≤ 1/T) :
      ((t.bins 0 1).card:ℝ) ≤ 1/η*T ∧ ∀ e ∈ t.bins 0 1, e.2-e.1 ≤ 1/η/T := by
    constructor
    · have h1 := wide_card (bins_free hη ht) subset_rfl fun e he => (hwt e he).1
      rw [← le_div_iff₀ (by positivity)] at h1
      refine h1.trans_eq ?_
      field_simp
    · intro e he
      refine (hwt e he).2.trans (div_le_div_of_nonneg_right ?_ hT0.le)
      rw [one_div]; exact (one_le_inv₀ hη).2 hη2
  cases hfit with
  | best hfit =>
    refine hC (fun _ B => B.card) (fun X => treeMenu (S X) (w n)) fit ?_ ?_ hfit m1 m2
    · rintro X _ ⟨t, h1, h2, rfl⟩
      exact hall t (h1.balanced fun e => (hS X e).2) h2
    · intro X
      obtain ⟨t, h1, h2⟩ := exists_even hη hη1 (hS X) (τ := 1/T) (by positivity) zero_lt_one
        (by rw [sub_zero]; exact hηT)
      exact ⟨_, ⟨t, h1, fun e he => hwT.trans (h2 e he).1, rfl⟩,
        hgood t (h1.balanced fun e => (hS X e).2) h2⟩
  | pruned t ht hfit =>
    have hbal X := (ht X).1.balanced fun e => (hS X e).2
    refine hC (fun _ B => B.card) (fun X => prunings (t X)) fit ?_ ?_ hfit m1 m2
    · rintro X _ ⟨s, h1, rfl⟩
      refine hall s (h1.balanced (hbal X)) fun e he => ?_
      obtain ⟨g, hg, h2, h3⟩ := h1.covers hη (hbal X) zero_lt_one e he
      linarith [(ht X).2.1 g hg]
    · intro X
      obtain ⟨s, h1, h2⟩ := exists_trim (τ := 1/T) hη (hbal X) zero_lt_one
        (by rw [sub_zero]; exact hηT) fun e he => by
          by_contra! hlt
          obtain ⟨p, hp⟩ := (hS X e).1
          have hp' := (hS X e).2 hp
          have h0 : 0 < e.2-e.1 := lt_trans (by positivity) hlt
          have h3 : w n ≤ η*(e.2-e.1) := hwT.trans (mul_le_mul_of_nonneg_left hlt.le hη.le)
          exact (ht X).2.2 e he p hp ⟨h3.trans (mul_le_mul_of_nonneg_right hp'.1 h0.le),
            h3.trans (mul_le_mul_of_nonneg_right (by linarith [hp'.2]) h0.le)⟩
      exact ⟨_, ⟨s, h1, rfl⟩, hgood s (h1.balanced (hbal X)) h2⟩

/-- **A finite menu of fractions**, the same for every bin: the case of `balanced_rate` in which
the offers are fixed before the data. -/
theorem finite_menu_rate (s : Score) {F : Finset ℝ} (hF : F.Nonempty) (hF1 : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1)
    {a m M : ℝ} (ha : 0 < a) (hm : 0 < m) (hM : 0 < M) :
    ∃ price₀ : ℝ, 0 < price₀ ∧ ∀ price ≥ price₀, ∀ f : ℝ → ℝ, H1Density f → Suits s m M f →
      ∃ C : ℝ, ∀ w : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, a*log n/n ≤ w n) →
        Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 0) →
        ∀ᶠ n : ℕ in atTop, ∀ fit : (Fin n → ℝ) → Bins,
          Fits s price (w n) (fun _ _ => (F : Set ℝ)) fit →
          AEStronglyMeasurable (fun X => histLoss f X (fit X)) (sampleLaw f n) →
          AEStronglyMeasurable (fun X => ((fit X).card : ℝ)) (sampleLaw f n) →
          Integrable (fun X => histLoss f X (fit X)) (sampleLaw f n) ∧
          ∫ X, histLoss f X (fit X) ∂sampleLaw f n ≤ C*(n:ℝ)^(-(2/3):ℝ) ∧
          Integrable (fun X => ((fit X).card : ℝ)) (sampleLaw f n) ∧
          ∫ X, ((fit X).card : ℝ) ∂sampleLaw f n ≤ C*(n:ℝ)^(1/3:ℝ) := by
  -- the least share that a cut of the menu leaves on one side
  obtain ⟨q, hq, hmin⟩ := F.exists_min_image (fun p => min p (1-p)) hF
  have h1 := hF1 q hq
  have hη : 0 < min q (1-q) := lt_min h1.1 (by linarith [h1.2])
  have hη1 : min q (1-q) ≤ 1/2 := by
    rcases le_total q (1/2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  obtain ⟨p, hp, h⟩ := balanced_rate s hη hη1 ha hm hM
  refine ⟨p, hp, fun price hpr f hf hs => ?_⟩
  obtain ⟨C, hC⟩ := h price hpr f hf hs
  refine ⟨C, fun w hw1 hw2 => ?_⟩
  filter_upwards [hC w hw1 hw2] with n hn fit hfit m1 m2
  refine hn (fun _ _ => (F : Set ℝ)) fit (fun X e => ⟨hF, fun r hr => ?_⟩) hfit m1 m2
  have h2 := hmin r hr
  exact ⟨h2.trans (min_le_left _ _), by linarith [h2.trans (min_le_right r (1-r))]⟩

end OracleCount.AllowedBins
