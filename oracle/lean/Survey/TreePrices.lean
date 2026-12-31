import Survey.Prices
import AllowedBins.Main
import AllowedBins.Menus
import AllowedBins.SparseMain
import NoFloor.Main

/-! # A fixed price per bin

The other statements of oracle/entries/fitted-trees.md, and section 5 of oracle/entries/width-and-price.md. A price
that does not grow with n is enough if the menu of partitions is restricted.

* `similar_neighbours`: menus in which neighbouring bins have similar widths.
* `high_price`: trees with balanced cuts, and trees with cuts at finitely many fractions.
* `low_width`: with least squares the least width cannot be much below log n/n. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
open OracleCount OracleCount.GeneralPilot OracleCount.AllowedBins
variable {n : ℕ} {f : ℝ → ℝ} {B : Bins}

/-- Least squares, or likelihood. -/
abbrev Score := AllowedBins.Score

/-- The value of a histogram: n ∫ H² for least squares, 2 ∑ log H(X_i) for likelihood. -/
def Score.of : Score → Sample n → Bins → ℝ
  | .squares, X, B => n * ∫ x in (0:ℝ)..1, hist X B x^2
  | .likelihood, X, B => 2 * ∑ i, Real.log (hist X B (X i))

/-- B is on the menu, and its score minus price per bin is within one unit of the best on the menu. -/
def Near (s : Score) (price : ℝ) (X : Sample n) (menu : Set Bins) (B : Bins) : Prop :=
  B ∈ menu ∧ ∀ D ∈ menu, s.of X D - price * D.card ≤ s.of X B - price * B.card + 1

/-- The loss has mean at most A n^(-2/3), and the number of bins has mean at most A n^(1/3). -/
structure Good (f : ℝ → ℝ) (A : ℝ) (B : Sample n → Bins) : Prop where
  loss_mean : Integrable (fun X => loss f (hist X (B X))) (samples f n)
  loss_le : ∫ X, loss f (hist X (B X)) ∂samples f n ≤ A * (n:ℝ)^(-(2/3):ℝ)
  card_mean : Integrable (fun X => ((B X).card : ℝ)) (samples f n)
  card_le : ∫ X, ((B X).card : ℝ) ∂samples f n ≤ A * (n:ℝ)^(1/3:ℝ)

/-- The loss and the number of bins are measurable. -/
structure Observed (f : ℝ → ℝ) (B : Sample n → Bins) : Prop where
  loss : AEStronglyMeasurable (fun X => Survey.loss f (hist X (B X))) (samples f n)
  card : AEStronglyMeasurable (fun X => ((B X).card : ℝ)) (samples f n)

/-! ## Links -/

theorem of_eq (s : Score) (X : Sample n) (D : Bins) : s.of X D = s.value X D := by
  cases s <;> simp only [Score.of, AllowedBins.Score.value, hist_eq]

theorem near_eq {s : Score} {price : ℝ} {X : Sample n} {menu : Set Bins} :
    Near s price X menu B ↔ NearBest s price (fun B => B.card) X menu B := by
  simp only [Near, NearBest, of_eq]

theorem Observed.congr {B D : Sample n → Bins} (h : Observed f B) (e : B =ᵐ[samples f n] D) : Observed f D :=
  ⟨h.loss.congr (e.mono fun X h => by simp only [h]), h.card.congr (e.mono fun X h => by simp only [h])⟩

theorem Good.congr {A : ℝ} {B D : Sample n → Bins} (h : Good f A B) (e : B =ᵐ[samples f n] D) : Good f A D := by
  have e1 : (fun X => loss f (hist X (B X))) =ᵐ[samples f n] fun X => loss f (hist X (D X)) :=
    e.mono fun X h => by simp only [h]
  have e2 : (fun X => ((B X).card : ℝ)) =ᵐ[samples f n] fun X => ((D X).card : ℝ) :=
    e.mono fun X h => by simp only [h]
  exact ⟨h.1.congr e1, integral_congr_ae e1 ▸ h.2, h.3.congr e2, integral_congr_ae e2 ▸ h.4⟩

theorem hist_bound {w : ℝ} (hw : 0 < w) (hB : B ∈ wideBins w) (X : Sample n) (x : ℝ) :
    0 ≤ hist X B x ∧ hist X B x ≤ B.card / w := by
  have h (e) (he : e ∈ B) : 0 ≤ (count X e : ℝ) / (n * (e.2-e.1)) ∧ (count X e : ℝ) / (n * (e.2-e.1)) ≤ 1/w := by
    have h1 := hB.2 e he
    have h2 : 0 < e.2 - e.1 := hw.trans_le h1
    refine ⟨by positivity, ?_⟩
    rw [← div_div]
    have h3 : (count X e : ℝ)/n ≤ 1 := by rw [count_eq]; exact mass_le_one X _ _
    calc _ ≤ 1/(e.2-e.1) := by gcongr
      _ ≤ _ := by gcongr
  refine ⟨Finset.sum_nonneg fun e he => indicator_nonneg (fun _ _ => (h e he).1) _, ?_⟩
  rw [div_eq_mul_one_div, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun e he => ?_
  exact indicator_le' (fun _ _ => (h e he).2) (fun _ _ => by positivity) _

/-- With a positive least width nearly best partitions exist on every menu. -/
theorem near_exists (s : Score) {price w : ℝ} (hp : 0 ≤ price) (hw : 0 < w) (X : Sample n) {menu : Set Bins}
    (hm : menu ⊆ wideBins w) (hne : menu.Nonempty) : ∃ B, Near s price X menu B := by
  have hbound : ∃ K, ∀ D ∈ menu, s.of X D - price * D.card ≤ K := by
    refine ⟨max (n * (1/w/w)^2) (2 * ∑ _i : Fin n, 1/w/w), fun D hD => ?_⟩
    have hD := hm hD
    have h1 (x) : 0 ≤ hist X D x ∧ hist X D x ≤ 1/w/w := by
      refine (hist_bound hw hD X x).imp_right fun h => h.trans ?_
      gcongr
      rw [le_div_iff₀ hw]
      exact AllowedBins.wide_card (isPartition_iff.mp hD.1) subset_rfl hD.2
    have h2 : 0 ≤ price * D.card := by positivity
    cases s with
    | squares =>
      refine le_trans ?_ (le_max_left _ _)
      have h3 : ∫ x in (0:ℝ)..1, hist X D x^2 ≤ (1/w/w)^2 := by
        have h4 : ‖∫ x in (0:ℝ)..1, hist X D x^2‖ ≤ (1/w/w)^2 * |(1:ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (h1 x).1 (h1 x).2 2
        rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h4
        exact (le_abs_self _).trans h4
      have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)
      change (n:ℝ) * _ - _ ≤ _
      linarith
    | likelihood =>
      refine le_trans ?_ (le_max_right _ _)
      have h3 : ∑ i, Real.log (hist X D (X i)) ≤ ∑ _i : Fin n, 1/w/w :=
        Finset.sum_le_sum fun i _ => (Real.log_le_self (h1 _).1).trans (h1 _).2
      change 2 * _ - _ ≤ _
      linarith
  obtain ⟨K, hK⟩ := hbound
  have : Nonempty menu := hne.to_subtype
  have hb : BddAbove (range fun D : menu => s.of X D.1 - price * D.1.card) :=
    ⟨K, by rintro _ ⟨D, rfl⟩; exact hK D D.2⟩
  obtain ⟨B, h1⟩ := exists_lt_of_lt_ciSup (sub_one_lt (⨆ D : menu, s.of X D.1 - price * D.1.card))
  exact ⟨B, B.2, fun D hD => by linarith [le_ciSup hb ⟨D, hD⟩]⟩

/-! ## Similar neighbours -/

/-- The sum of |log(h'/h)| over neighbouring bins, where h and h' are their widths. -/
def logVariation (B : Bins) : ℝ :=
  ∑ e ∈ B, ∑ g ∈ B with g.1 = e.2, |Real.log ((g.2-g.1)/(e.2-e.1))|

/-- **With similar neighbours a fixed price is enough.** For every sample let `menu` be a set of partitions with
bins of width at least a log n/n, in which the log variation is at most β times the number of bins. Let one of
them have at most b n^(1/3) bins, all of width at most b n^(-1/3). There is a price that depends on a, β and
the bounds of f only. At that price per bin, and at every higher one, each nearly best member of the menu has
mean loss O(n^(-2/3)) and O(n^(1/3)) bins on average. The density is bounded by M, and for likelihood it is at
least m > 0. -/
theorem similar_neighbours (s : Score) {a β m M : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) (hm : 0 < m) (hM : 0 < M) :
    ∃ price₀ : ℝ, 0 < price₀ ∧ ∀ price ≥ price₀, ∀ b : ℝ, 0 < b → ∀ f : ℝ → ℝ, Density f →
      (∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) → (s = .likelihood → ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) →
      ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (menu : Sample n → Set Bins) (B : Sample n → Bins),
        (∀ X, menu X ⊆ wideBins (a*Real.log n/n)) → (∀ X, ∀ D ∈ menu X, logVariation D ≤ β * D.card) →
        (∀ X, ∃ D ∈ menu X, D.card ≤ b*(n:ℝ)^(1/3:ℝ) ∧ ∀ e ∈ D, e.2-e.1 ≤ b/(n:ℝ)^(1/3:ℝ)) →
        (∀ X, Near s price X (menu X) (B X)) → Observed f B → Good f A B := by
  obtain ⟨p, hp, h⟩ := AllowedBins.price_rate s ha (show 0 < 1+β by linarith) hm hM
  refine ⟨p, hp, fun price h1 b hb f hf h2 h3 => ?_⟩
  obtain ⟨A, hA⟩ := h price h1 b hb f hf.h1 ⟨h2, h3⟩
  refine ⟨A, hA.mono fun n hn menu B k1 k2 k3 k4 ⟨k5, k6⟩ => ?_⟩
  have k7 := hn (fun _ D => D.card) menu B (fun X D hD => ?_) k3 (fun X => near_eq.mp (k4 X))
    (by simpa only [loss_hist, samples_eq] using k5) (by simpa only [samples_eq] using k6)
  · obtain ⟨j1, j2, j3, j4⟩ := k7
    constructor <;> simpa only [loss_hist, samples_eq]
  · refine ⟨isPartition_iff.mp (k1 X hD).1, (k1 X hD).2, ?_⟩
    have := k2 X D hD
    change _ + logVariation D ≤ _
    linarith

/-! ## Trees -/

/-- A fit for trees whose cuts are offered. A cut is a fraction of the width of its bin, and S X e is the set of
fractions offered for the bin e at the sample X. All bins have width at least w. Either the fit is nearly best
among all trees with offered cuts, or it is nearly best among the prunings of one tree T X that was grown until no
offered cut was left. Any rule may choose the cuts of T X. -/
inductive TreeFit (s : Score) (f : ℝ → ℝ) (price w : ℝ) (S : Sample n → ℝ × ℝ → Set ℝ) (B : Sample n → Bins) :
    Prop
  | best (h : ∀ᵐ X ∂samples f n, Near s price X (treeMenu (S X) w) (B X)) : TreeFit s f price w S B
  | pruned (T : Sample n → CutTree) (hT : ∀ᵐ X ∂samples f n, Grown (S X) w (T X))
      (h : ∀ᵐ X ∂samples f n, Near s price X (prunings (T X)) (B X)) : TreeFit s f price w S B

/-- What is offered: at least one cut in every bin, and either all cuts leave the share η of the width on both
sides and w is at least a log n/n, or the score is likelihood and all cuts are at fractions in a finite set F. -/
structure Offer (s : Score) (η a : ℝ) (F : Finset ℝ) (w : ℝ) (S : Sample n → ℝ × ℝ → Set ℝ) : Prop where
  some : ∀ X e, (S X e).Nonempty
  fair : (a*Real.log n/n ≤ w ∧ ∀ X e, S X e ⊆ Icc η (1-η)) ∨ (s = .likelihood ∧ ∀ X e, S X e ⊆ F)

/-- The case of balanced cuts, for almost every sample. -/
theorem balanced_ae (s : Score) {η a m M : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2) (ha : 0 < a) (hm : 0 < m)
    (hM : 0 < M) : ∃ price₀ : ℝ, 0 < price₀ ∧ ∀ price ≥ price₀, ∀ f : ℝ → ℝ, Density f →
      (∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) → (s = .likelihood → ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) →
      ∃ A : ℝ, ∀ w : ℕ → ℝ, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 0) →
        ∀ᶠ n : ℕ in atTop, a*Real.log n/n ≤ w n → ∀ (S : Sample n → ℝ × ℝ → Set ℝ) (B : Sample n → Bins),
          (∀ X e, (S X e).Nonempty ∧ S X e ⊆ Icc η (1-η)) → TreeFit s f price (w n) S B → Observed f B →
          Good f A B := by
  classical
  obtain ⟨p, hp, h⟩ := balanced_rate s hη hη' ha hm hM
  refine ⟨p, hp, fun price h1 f hf h2 h3 => ?_⟩
  obtain ⟨A, hA⟩ := h price h1 f hf.h1 ⟨h2, h3⟩
  refine ⟨A, fun w h0 => ?_⟩
  -- where w is below a log n/n it is raised to that value
  have hlog : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * (a*Real.log n/n)) atTop (𝓝 0) := by
    have h4 := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul a
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have e : (n:ℝ) = (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(2/3:ℝ) := by rw [← Real.rpow_add hn']; norm_num
    simp only [Function.comp]
    nth_rewrite 5 [e]
    field_simp
  have h4 := hA (fun n => max (w n) (a*Real.log n/n)) (.of_forall fun n => le_max_right _ _) (by
    have h5 := h0.max hlog
    rw [max_self] at h5
    refine h5.congr fun n => ?_
    rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg n.cast_nonneg _)])
  have hsmall : ∀ᶠ n in atTop, w n ≤ 1 := by
    filter_upwards [h0.eventually_le_const one_pos, eventually_gt_atTop 0] with n h5 hn
    by_contra! h6
    have : 1 ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    nlinarith
  filter_upwards [h4, hsmall, eventually_ge_atTop 2] with n h4 hw1 hn hw S B hS hfit hB
  have hw0 : 0 < w n := lt_of_lt_of_le (by
    have : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    positivity) hw
  rw [max_eq_left hw] at h4
  have hprob : IsProbabilityMeasure (samples f n) := by
    have := hf.h1.prob
    rw [samples_eq]; infer_instance
  -- the rule may be changed on a null set
  have finish (S' : Sample n → ℝ × ℝ → Set ℝ) (D : Sample n → Bins) (e : B =ᵐ[samples f n] D)
      (hS' : ∀ X e, (S' X e).Nonempty ∧ S' X e ⊆ Icc η (1-η)) (hD : Fits s price (w n) S' D) : Good f A B := by
    have h5 := hB.congr e
    obtain ⟨j1, j2, j3, j4⟩ := h4 S' D hS' hD (by simpa only [loss_hist, samples_eq] using h5.loss)
      (by simpa only [samples_eq] using h5.card)
    have h6 : Good f A D := by constructor <;> simpa only [loss_hist, samples_eq]
    exact h6.congr e.symm
  have hp0 : 0 ≤ price := hp.le.trans h1
  cases hfit with
  | best h5 =>
    have hex X : ∃ D, Near s price X (treeMenu (S X) (w n)) D := by
      refine near_exists s hp0 hw0 X ?_ ⟨_, .leaf, trivial, fun e he => ?_, rfl⟩
      · rintro _ ⟨t, j1, j2, rfl⟩
        exact ⟨isPartition_iff.mpr (CutTree.bins_free hη (j1.balanced fun e => (hS X e).2)), j2⟩
      · simp only [CutTree.bins, Finset.mem_singleton] at he
        subst he; simpa using hw1
    choose D hD using hex
    refine finish S (fun X => if Near s price X (treeMenu (S X) (w n)) (B X) then B X else D X)
      (h5.mono fun X h => (ite_eq_left h).symm) hS (.best fun X => near_eq.mp ?_)
    split_ifs with h
    exacts [h, hD X]
  | pruned T hT h5 =>
    obtain ⟨X₀, hX₀⟩ := hT.exists
    let good X := Grown (S X) (w n) (T X)
    let S' X := if good X then S X else S X₀
    let T' X := if good X then T X else T X₀
    have hS' X e : (S' X e).Nonempty ∧ S' X e ⊆ Icc η (1-η) := by
      simp only [S']; split_ifs
      exacts [hS X e, hS X₀ e]
    have hT' X : Grown (S' X) (w n) (T' X) := by
      by_cases h : good X
      · simp only [S', T', h, ite_true]; exact h
      · simp only [S', T', h, ite_false]; exact hX₀
    have hex X : ∃ D, Near s price X (prunings (T' X)) D := by
      have hb := (hT' X).1.balanced fun e => (hS' X e).2
      refine near_exists s hp0 hw0 X ?_ ⟨_, .leaf, .stop _, rfl⟩
      rintro _ ⟨t, j1, rfl⟩
      refine ⟨isPartition_iff.mpr (CutTree.bins_free hη (j1.balanced hb)), fun e he => ?_⟩
      obtain ⟨g, hg, k1, k2⟩ := j1.covers hη hb zero_lt_one e he
      linarith [(hT' X).2.1 g hg]
    choose D hD using hex
    refine finish S' (fun X => if Near s price X (prunings (T' X)) (B X) then B X else D X) ?_ hS'
      (.pruned T' hT' fun X => near_eq.mp ?_)
    · filter_upwards [hT, h5] with X j1 j2
      have : T' X = T X := ite_eq_left j1
      rw [this]; exact (ite_eq_left j2).symm
    · split_ifs with h
      exacts [h, hD X]

/-- **Trees with a high fixed price.** Let the cuts be offered as in `Offer`, and let w be of smaller order than
n^(-1/3). For likelihood with finitely many fractions the best tree may have w = 0. A grown tree does not exist
at w = 0, because every bin can still be cut, so there the part on prunings says nothing. There is a price that depends on η, a, F and the
bounds of f only. At that price per bin, and at every higher one, the best tree and the best pruning of a grown
tree have mean loss O(n^(-2/3)) and O(n^(1/3)) bins on average. The density is bounded by M, and for likelihood
it is at least m > 0. -/
theorem high_price (s : Score) {η a m M : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2) (ha : 0 < a) (F : Finset ℝ)
    (hF : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hM : 0 < M) :
    ∃ price₀ : ℝ, 0 < price₀ ∧ ∀ price ≥ price₀, ∀ f : ℝ → ℝ, Density f →
      (∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) → (s = .likelihood → ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) →
      ∃ A : ℝ, ∀ w : ℕ → ℝ, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 0) →
        ∀ᶠ n : ℕ in atTop, ∀ (S : Sample n → ℝ × ℝ → Set ℝ) (B : Sample n → Bins),
          Offer s η a F (w n) S → TreeFit s f price (w n) S B → Observed f B → Good f A B := by
  obtain ⟨p, hp, h⟩ := balanced_ae s hη hη' ha hm hM
  have mono {n : ℕ} {f : ℝ → ℝ} {A A' : ℝ} {B : Sample n → Bins} (h : Good f A B) (hA : A ≤ A') : Good f A' B :=
    ⟨h.1, h.2.trans (by gcongr), h.3, h.4.trans (by gcongr)⟩
  by_cases hs : s = .likelihood ∧ F.Nonempty
  · obtain ⟨rfl, hne⟩ := hs
    obtain ⟨q, hq, h'⟩ := NoFloor.no_floor hne hF hm hM
    refine ⟨max p q, lt_max_of_lt_left hp, fun price h1 f hf h2 h3 => ?_⟩
    obtain ⟨A, hA⟩ := h price ((le_max_left _ _).trans h1) f hf h2 h3
    obtain ⟨A', hA'⟩ := h' price ((le_max_right _ _).trans h1) f hf.h1 fun x hx => ⟨h3 rfl x hx, h2 x hx⟩
    refine ⟨max A A', fun w h0 => ?_⟩
    filter_upwards [hA w h0, hA' w h0] with n k1 k2 S B hS hB hO
    obtain ⟨j1, j2⟩ | ⟨-, j2⟩ := hS.fair
    · exact mono (k1 j1 S B (fun X e => ⟨hS.some X e, j2 X e⟩) hB hO) (le_max_left _ _)
    · have hfit : NoFloor.Fits f price (w n) S B := by
        cases hB with
        | best j => exact .best (by simpa only [samples_eq, near_eq] using j)
        | pruned T jT j =>
          exact .pruned T (by simpa only [samples_eq] using jT) (by simpa only [samples_eq, near_eq] using j)
      obtain ⟨i1, i2, i3, i4⟩ := k2 S B (fun X e => ⟨hS.some X e, j2 X e⟩) hfit
        (by simpa only [loss_hist, samples_eq] using hO.loss) (by simpa only [samples_eq] using hO.card)
      have : Good f A' B := by constructor <;> simpa only [loss_hist, samples_eq]
      exact mono this (le_max_right _ _)
  · refine ⟨p, hp, fun price h1 f hf h2 h3 => ?_⟩
    obtain ⟨A, hA⟩ := h price h1 f hf h2 h3
    refine ⟨A, fun w h0 => ?_⟩
    filter_upwards [hA w h0] with n k1 S B hS hB hO
    obtain ⟨j1, j2⟩ | ⟨j1, j2⟩ := hS.fair
    · exact k1 j1 S B (fun X e => ⟨hS.some X e, j2 X e⟩) hB hO
    · obtain ⟨x, hx⟩ := hS.some (fun _ => 0) (0,1)
      exact absurd ⟨j1, x, j2 _ _ hx⟩ hs

/-- **Least squares needs widths of the order log n/n.** Let the density be at least m > 0, let every bin have an
offered cut and let all offered cuts leave the share η of the width on both sides. Let w = o(log n/n), and fix any
price and any δ > 0. For large n, with probability at least 1 - 1/n, the loss is at least n^(-δ). This holds for
all offers and all fits at once, whether the best tree or the best pruning of a grown tree. -/
theorem low_width (hf : Density f) {m η price δ : ℝ} (hm : 0 < m) (hfm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x)
    (hη : 0 < η) (hη' : η ≤ 1/2) (hp : 0 ≤ price) (hδ : 0 < δ) {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => n * w n / Real.log n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∃ E : Set (Sample n), MeasurableSet E ∧ 1 - 1/n ≤ (samples f n).real E ∧
      ∀ X ∈ E, ∀ S : ℝ × ℝ → Set ℝ, (∀ e, (S e).Nonempty ∧ S e ⊆ Icc η (1-η)) → ∀ B : Bins,
        (Near .squares price X (treeMenu S (w n)) B ∨
          ∃ T, Grown S (w n) T ∧ Near .squares price X (prunings T) B) →
        (n:ℝ)^(-δ) ≤ loss f (hist X B) := by
  filter_upwards [sparse_fails hf.h1 hm hfm hη hη' .perBin hp hδ hw] with n ⟨E, h1, h2, h3⟩
  refine ⟨E, h1, by rwa [samples_eq], fun X hX S hS B hB => ?_⟩
  rw [loss_hist]
  simp only [near_eq] at hB
  exact h3 X hX S hS B hB

end Survey
