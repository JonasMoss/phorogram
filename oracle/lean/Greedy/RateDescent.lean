import Greedy.RateBin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The descent: loss of a greedy tree against increments of monotone functions

`OneCut f κ` says that in every bin the best noiseless cut takes the share κ of the bias. Under this
condition compare the chosen cut with the best noiseless one. If the chosen cut takes less than half of
that share, or splitting stops, then the noise at the noiseless cut pays for all the bias, and we stop
the analysis. Otherwise the bias falls by a fixed factor.

So sort the bins by their bias, in geometric levels. The bins of one level that are cut are disjoint.
If at each level a cut that is far from the ends of its bin adds noise of at most the increment of a
monotone function A over the bin, then the total cost of the level is at most the increment over [0,1].
This replaces the count of bins in the paper proof. The result is `descent`.
-/

open MeasureTheory Set
noncomputable section
namespace GreedyStuck

variable {X : List ℝ} {f : ℝ → ℝ}

/-- In every bin some cut takes the share κ of the bias. Only f is involved, not the sample. -/
def OneCut (f : ℝ → ℝ) (κ : ℝ) : Prop :=
  ∀ a c, 0 ≤ a → a < c → c ≤ 1 → ∃ u, a < u ∧ u < c ∧ κ * bias f a c ≤ drop f a c u

/-- A cut at distance more than σ from both ends of a bin adds noise of at most the increment of A
over the bin. -/
def Pays (f : ℝ → ℝ) (X : List ℝ) (σ : ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ l r c : Cut X, 0 ≤ l.x → r.x ≤ 1 → l.x < c.x → c.x < r.x → σ < c.x - l.x → σ < r.x - c.x →
    rise f l r c ≤ A r.x - A l.x

/-- One bin. Either the bias is paid by the noise at a far cut, so the analysis can stop, or the rule
makes a cut that takes the share κ/2 of the bias. -/
theorem Greedy.one_step {pick : Rule X} (hg : Greedy f pick) (hf : Continuous f) {κ : ℝ}
    (hκ : 0 < κ) (hO : OneCut f κ) {l r : Cut X} (h0 : 0 ≤ l.x) (hlr : l.x < r.x) (h1 : r.x ≤ 1) :
    (∃ c : Cut X, l.x < c.x ∧ c.x < r.x ∧ κ * bias f l.x r.x ≤ drop f l.x r.x c.x ∧
      κ/2 * bias f l.x r.x ≤ rise f l r c) ∨
    ∃ c, pick l r = some c ∧ l.x < c.x ∧ c.x < r.x ∧
      κ/2 * bias f l.x r.x ≤ drop f l.x r.x c.x := by
  obtain ⟨u, hu1, hu2, hu⟩ := hO l.x r.x h0 hlr h1
  have hD := mul_nonneg hκ.le (bias_nonneg (f := f) hlr.le)
  have eu := loss_one hf (l := l) (r := r) (c := cutAt X u) hu1 hu2
  change _ = _ - drop f l.x r.x u + _ at eu
  cases hc : pick l r with
  | none =>
    refine .inl ⟨cutAt X u, hu1, hu2, hu, ?_⟩
    have := hg.stop l r h0 hlr h1 hc (cutAt X u) hu1 hu2
    linarith
  | some c =>
    obtain ⟨⟨h2, h3⟩, -, h4⟩ := hg.cut l r c h0 hlr h1 hc
    by_cases h5 : κ/2 * bias f l.x r.x ≤ drop f l.x r.x c.x
    · exact .inr ⟨c, rfl, h2, h3, h5⟩
    · refine .inl ⟨cutAt X u, hu1, hu2, hu, ?_⟩
      have h6 := h4 (cutAt X u) hu1 hu2
      have h7 := loss_one hf (l := l) (r := r) h2 h3
      have h8 := rise_nonneg (f := f) h2 h3
      linarith

/-- The cost of one level: noise, and a small amount per unit of width. -/
def level (κ e : ℝ) (σ : ℕ → ℝ) (A : ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  2/κ * A m x + e / σ m * x

theorem descent {pick : Rule X} (hg : Greedy f pick) (hf : Continuous f) {L κ q e : ℝ} {M : ℕ}
    {σ : ℕ → ℝ} {A : ℕ → ℝ → ℝ} (hL0 : 0 < L) (hL : ∀ x y, |f x - f y| ≤ L * |x - y|)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hO : OneCut f κ) (hq : 1 - κ/2 ≤ q)
    (he : 0 ≤ e) (hM : L^2 * q^M ≤ e) (hσ : ∀ m, 0 < σ m)
    (hσq : ∀ m < M, ∀ s, 0 < s → (κ/2)^3 * q^(m+1) < 512 * s^3 → σ m < s)
    (hA : ∀ m < M, Pays f X (σ m) (A m)) (hmono : ∀ m < M, Monotone (A m))
    (i : ℕ) : ∀ m, m + i = M → ∀ d, i ≤ d → ∀ l r : Cut X, 0 ≤ l.x → l.x < r.x → r.x ≤ 1 →
      bias f l.x r.x ≤ L^2 * q^m →
      loss f l (cuts pick d l r) r ≤ err f l r ^ 2 / (r.x - l.x) + e +
        ∑ j ∈ Finset.Ico m M, (level κ e σ A j r.x - level κ e σ A j l.x) := by
  have hq0 : 0 < q := by linarith
  have hinc (j : ℕ) (hj : j < M) {x y : ℝ} (hxy : x ≤ y) : 0 ≤ level κ e σ A j y - level κ e σ A j x := by
    have h1 := mul_nonneg (by positivity : 0 ≤ 2/κ) (sub_nonneg.mpr (hmono j hj hxy))
    have h2 := mul_nonneg (div_nonneg he (hσ j).le) (sub_nonneg.mpr hxy)
    unfold level; linarith
  have hroot (d : ℕ) (l r : Cut X) (h0 : 0 ≤ l.x) (hlr : l.x < r.x) (h1 : r.x ≤ 1) :
      loss f l (cuts pick d l r) r ≤ bias f l.x r.x + err f l r ^ 2 / (r.x - l.x) :=
    (hg.antitone hf h0 hlr h1 (Nat.zero_le d)).trans_eq (loss_nil hf hlr)
  induction i with
  | zero =>
    intro m hm d _ l r h0 hlr h1 hb
    obtain rfl : m = M := hm
    rw [Finset.Ico_self, Finset.sum_empty]
    linarith [hroot d l r h0 hlr h1]
  | succ i ih =>
    intro m hm d hd l r h0 hlr h1 hb
    have hmM : m < M := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hmM]
    by_cases hsmall : bias f l.x r.x ≤ L^2 * q^(m+1)
    · linarith [ih (m+1) (by omega) d (by omega) l r h0 hlr h1 hsmall, hinc m hmM hlr.le]
    have hbig := not_le.mp hsmall
    have hB : 0 < bias f l.x r.x := lt_of_le_of_lt (by positivity) hbig
    -- a cut that takes the share κ/2 is far from the ends
    have hfar (c : Cut X) (h2 : l.x < c.x) (h3 : c.x < r.x)
        (h4 : κ/2 * bias f l.x r.x ≤ drop f l.x r.x c.x) :
        σ m < c.x - l.x ∧ σ m < r.x - c.x := by
      have h5 := far_from_ends hL hL0 hf h2 h3 (half_pos hκ) h4
      rw [← lt_min_iff]
      refine hσq m hmM _ (lt_min (sub_pos.mpr h2) (sub_pos.mpr h3)) ?_
      refine lt_of_mul_lt_mul_left ?_ (sq_nonneg L)
      calc L^2 * ((κ/2)^3 * q^(m+1)) = (κ/2)^3 * (L^2 * q^(m+1)) := by ring
        _ < (κ/2)^3 * bias f l.x r.x := mul_lt_mul_of_pos_left hbig (by positivity)
        _ ≤ _ := h5
        _ = _ := by ring
    have hw := sub_pos.mpr hlr
    have hrest : 0 ≤ ∑ j ∈ Finset.Ico (m+1) M, (level κ e σ A j r.x - level κ e σ A j l.x) :=
      Finset.sum_nonneg fun j hj => hinc j (Finset.mem_Ico.mp hj).2 hlr.le
    rcases hg.one_step hf hκ hO h0 hlr h1 with ⟨c, h2, h3, h4, h5⟩ | ⟨c, hc, h2, h3, h4⟩
    · obtain ⟨h6, h7⟩ := hfar c h2 h3 (by linarith [mul_pos hκ hB])
      have h8 := h5.trans (hA m hmM l r c h0 h1 h2 h3 h6 h7)
      have h9 : bias f l.x r.x ≤ 2/κ * (A m r.x - A m l.x) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; linarith
      have h10 := mul_nonneg (div_nonneg he (hσ m).le) hw.le
      have h11 := hroot d l r h0 hlr h1
      have : level κ e σ A m r.x - level κ e σ A m l.x =
          2/κ * (A m r.x - A m l.x) + e/σ m * (r.x - l.x) := by unfold level; ring
      linarith
    · obtain ⟨h6, h7⟩ := hfar c h2 h3 h4
      have h8 := hA m hmM l r c h0 h1 h2 h3 h6 h7
      obtain ⟨d, rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
      have hs := bias_split hf h2 h3
      have h9 : (1 - κ/2) * bias f l.x r.x ≤ L^2 * q^(m+1) := calc
        _ ≤ q * (L^2 * q^m) := mul_le_mul hq hb hB.le hq0.le
        _ = _ := by ring
      have b1 := bias_nonneg (f := f) h2.le
      have b2 := bias_nonneg (f := f) h3.le
      have e1 := ih (m+1) (by omega) d (by omega) l c h0 h2 (h3.le.trans h1) (by linarith)
      have e2 := ih (m+1) (by omega) d (by omega) c r (h0.trans h2.le) h3 h1 (by linarith)
      rw [hg.loss_succ hf d h0 hlr h1 hc]
      have e3 := noise_split hf h2 h3
      have e4 : ∑ j ∈ Finset.Ico (m+1) M, (level κ e σ A j r.x - level κ e σ A j l.x) =
          (∑ j ∈ Finset.Ico (m+1) M, (level κ e σ A j c.x - level κ e σ A j l.x)) +
          ∑ j ∈ Finset.Ico (m+1) M, (level κ e σ A j r.x - level κ e σ A j c.x) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      have e5 : rise f l r c + e ≤ level κ e σ A m r.x - level κ e σ A m l.x := by
        have k1 : A m r.x - A m l.x ≤ 2/κ * (A m r.x - A m l.x) :=
          le_mul_of_one_le_left (sub_nonneg.mpr (hmono m hmM hlr.le))
            ((one_le_div hκ).mpr (by linarith))
        have k2 : e ≤ e/σ m * (r.x - l.x) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (hσ m)]
          exact mul_le_mul_of_nonneg_left (by linarith) he
        have : level κ e σ A m r.x - level κ e σ A m l.x =
          2/κ * (A m r.x - A m l.x) + e/σ m * (r.x - l.x) := by unfold level; ring
        linarith
      linarith

end GreedyStuck
