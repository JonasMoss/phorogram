module

public import TameBins.LinksExist
import Mathlib.Tactic

/-!
# A lower bound for all histograms of a sample in a short window

All observations lie in a short window `[α, β]`. Then the loss of every histogram is at least `T` if
this holds for histograms with one or two occupied bins that start at 0. The proof goes through the
list of knots once, from right to left. No histogram has to be changed.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TieBins
open TameBins
open FreeCuts (Knot loss binLoss height below upto)

variable {n : ℕ} {f F : ℝ → ℝ} {X : Fin n → ℝ} {α β T : ℝ}

/-- The loss of a bin from `a` to `b` with the share `r` of the observations. -/
def cost (F : ℝ → ℝ) (r a b : ℝ) : ℝ := r * (r - 2 * (F b - F a)) / (b - a)

/-- `F` is the distribution function of `f` on [0,1], and its chords get flatter to the right. -/
structure Dist (f F : ℝ → ℝ) : Prop where
  zero : F 0 = 0
  one : F 1 = 1
  integral : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → ∫ x in a..b, f x = F b - F a
  chord : ∀ a x y, 0 ≤ a → a ≤ x → x ≤ y → y ≤ 1 → (F y - F x) * (y - a) ≤ (F y - F a) * (y - x)

theorem binLoss_eq (hF : Dist f F) (hn : 0 < n) {p q : Knot} (h0 : 0 ≤ p.1) (h : p.1 < q.1)
    (h1 : q.1 ≤ 1) : binLoss f n p q = cost F (((q.2 : ℝ) - p.2) / n) p.1 q.1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have := (sub_pos.2 h).ne'
  rw [binLoss, height, cost, hF.integral _ _ h0 h.le h1]
  field_simp

/-- A longer bin to the left costs less. -/
theorem cost_left (hF : Dist f F) {r a x y : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hax : a ≤ x)
    (hxy : x < y) (hy : y ≤ 1) : cost F r a y ≤ cost F r x y := by
  have h1 := sub_pos.2 hxy
  have h2 := sub_pos.2 (hax.trans_lt hxy)
  rw [cost, cost, div_le_div_iff₀ h2 h1]
  nlinarith [hF.chord a x y ha hax hxy.le hy, mul_nonneg (mul_nonneg hr hr) (sub_nonneg.2 hax)]

/-- A cut costs something if the left part is not higher than the right part. -/
theorem cost_split (hF : Dist f F) {r s b y : ℝ} (hb : 0 < b) (hby : b < y)
    (hy : y ≤ 1) (h : r * (y - b) ≤ s * b) :
    cost F (r + s) 0 y ≤ cost F r 0 b + cost F s b y := by
  have h1 := sub_pos.2 hby
  have h2 := hF.chord 0 b y le_rfl hb.le hby.le hy
  have h3 := hb.trans hby
  rw [hF.zero] at h2
  have e : cost F r 0 b + cost F s b y - cost F (r + s) 0 y =
      (s * b - r * (y - b)) * (s * b - r * (y - b) + 2 * (F b * y - F y * b)) /
        (b * (y - b) * y) := by
    simp only [cost, hF.zero]
    field_simp
    ring
  have h4 : 0 ≤ cost F r 0 b + cost F s b y - cost F (r + s) 0 y := by
    rw [e]
    refine div_nonneg (mul_nonneg (sub_nonneg.2 h) ?_) (by positivity)
    nlinarith
  linarith

/-- **The lower bound.** -/
theorem le_loss (hF : Dist f F) (hn : 0 < n) (hα : 0 < α) (hX : ∀ i, X i ∈ Icc α β)
    (hαβ : n * β ≤ (n + 1) * α)
    (h1 : ∀ i : ℕ, 0 < i → i < n → ∀ b ∈ Icc α β, ∀ y, b < y → y ≤ 1 →
      T ≤ cost F (i / n) 0 b + cost F (((n : ℝ) - i) / n) b y)
    (h2 : ∀ y ∈ Icc α 1, T ≤ cost F 1 0 y) {s : List Knot} (hs : IsHist (Icc 0 1) X s) :
    T ≤ loss f n s := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- places of the knots
  have k1 (p : Knot) (hp : p ∈ s) (h : 0 < p.2) : α ≤ p.1 := by
    have h3 : 0 < upto X p.1 := h.trans_le (hs.count p hp).2
    obtain ⟨i, hi⟩ := Finset.card_pos.1 h3
    exact (hX i).1.trans (Finset.mem_filter.1 hi).2
  have k2 (p : Knot) (hp : p ∈ s) (h : p.2 < n) : p.1 ≤ β := by
    by_contra! hc
    have : below X p.1 = n := by
      rw [below, Finset.filter_true_of_mem fun i _ => (hX i).2.trans_lt hc]; simp
    have := (hs.count p hp).1
    omega
  -- one step for each bin
  have key (t : List Knot) : ∀ p : Knot, (∀ q ∈ p :: t, q ∈ s) → Steps (p :: t) →
      ((p :: t).getLast (by simp)).2 = n →
      (p.2 = n → 0 ≤ loss f n (p :: t)) ∧
      (0 < p.2 → p.2 < n → ∀ b, α ≤ b → b ≤ p.1 →
        T - cost F (p.2 / n) 0 b ≤ loss f n (p :: t)) ∧
      (p.2 = 0 → T ≤ loss f n (p :: t)) := by
    induction t with
    | nil =>
      intro p _ _ hl
      have hl : p.2 = n := hl
      exact ⟨fun _ => by simp [loss], fun _ h => by omega, fun h => by omega⟩
    | cons q t ih =>
      intro p hm hc hl
      obtain ⟨⟨c1, c2⟩, c3⟩ := List.isChain_cons_cons.1 hc
      rw [List.getLast_cons (by simp)] at hl
      obtain ⟨i1, i2, i3⟩ := ih q (fun r hr => hm r (List.mem_cons_of_mem _ hr)) c3 hl
      have hps := hm p (by simp)
      have hqs := hm q (by simp)
      have hp0 := (hs.place p hps).1
      have hq1 := (hs.place q hqs).2
      have hqn : q.2 ≤ n := (hs.count q hqs).2.trans (FreeCuts.upto_le X _)
      have hloss : loss f n (p :: q :: t) =
        cost F (((q.2 : ℝ) - p.2) / n) p.1 q.1 + loss f n (q :: t) := by
        rw [loss, binLoss_eq hF hn hp0 c1 hq1]
      have same (h : p.2 = q.2) : loss f n (p :: q :: t) = loss f n (q :: t) := by
        rw [hloss, h]; simp [cost]
      refine ⟨fun h => ?_, fun h h' b hb hbp => ?_, fun h => ?_⟩
      · rw [same (by omega)]; exact i1 (by omega)
      · rcases c2.eq_or_lt with e | e
        · rw [same e, e]; exact i2 (by omega) (by omega) b hb (hbp.trans c1.le)
        have g1 : (0 : ℝ) ≤ ((q.2 : ℝ) - p.2) / n :=
          div_nonneg (sub_nonneg.2 (by exact_mod_cast c2)) hn'.le
        have g2 := cost_left hF g1 (hα.le.trans hb) hbp c1 hq1
        rw [hloss]
        rcases hqn.eq_or_lt with e' | e'
        · have g3 := h1 p.2 h h' b ⟨hb, hbp.trans (k2 p hps h')⟩ q.1 (hbp.trans_lt c1) hq1
          rw [e'] at g2 ⊢
          linarith [i1 e']
        · have g3 := i2 (by omega) e' q.1 (k1 q hqs (by omega)) le_rfl
          have g4 : (p.2 : ℝ) / n * (q.1 - b) ≤ ((q.2 : ℝ) - p.2) / n * b := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn']
            have g5 := k2 q hqs e'
            have g6 : (p.2 : ℝ) + 1 ≤ q.2 := by exact_mod_cast e
            have g7 : (p.2 : ℝ) ≤ n := by exact_mod_cast h'.le
            have g8 : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
            have g9 : (n : ℝ) * (q.1 - b) ≤ b := by nlinarith
            have g10 : 0 ≤ q.1 - b := by linarith
            nlinarith
          have g5 := cost_split hF (hα.trans_le hb) (hbp.trans_lt c1) hq1 g4
          rw [show (p.2 : ℝ) / n + ((q.2 : ℝ) - p.2) / n = q.2 / n by ring] at g5
          linarith
      · rcases c2.eq_or_lt with e | e
        · rw [same e]; exact i3 (by omega)
        have g1 : (0 : ℝ) ≤ (q.2 : ℝ) / n := by positivity
        have g2 := cost_left hF g1 le_rfl hp0 c1 hq1
        have hqα := k1 q hqs (by omega)
        rw [hloss, h, Nat.cast_zero, sub_zero]
        rcases hqn.eq_or_lt with e' | e'
        · have g3 := h2 q.1 ⟨hqα, hq1⟩
          rw [e', div_self hn'.ne'] at g2 ⊢
          linarith [i1 e']
        · linarith [i2 (by omega) e' q.1 hqα le_rfl]
  obtain ⟨p, t, rfl, h3, h4⟩ := hs.exists_cons
  exact (key t p (fun q hq => hq) hs.chain h4).2.2 h3

end TieBins
