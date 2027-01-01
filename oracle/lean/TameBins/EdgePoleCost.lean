module

public import TameBins.EdgeInterface
import Mathlib.Tactic

/-!
# Two or three cuts at a pole

The part without probability of Lemma 7 of `oracle/notes/tame-variance-soft.md`. A best list has no knot in
`[0,2q]`. Then a bin of height `h` lies over `[0,2q]` (`h = 0` for an infinite bin, or for no bin).
Make a cut at `q`, one at `0` if the bin goes on to the left for at least `q`, and one at `2q` if it
goes on to `3q`. All pieces have length at least `q`.

A piece of length `d` with the mean `m` of `V` has the price `d h² - 2 h m d` in the old bin, and
`price_piece` compares the new price with it: up to noise the difference is `-(q/2) (m - h)²`. The
old prices add up, so there is nothing to say about variances between several pieces. The mean next
to the pole is at least `μ/2`, and to the right of `q` it is at most `μ/8`. Both can not be close to
`h` (`cuts_gain`).
-/

open Set
noncomputable section
@[expose] public section
namespace TameBins.Edge.Pole
open FreeCuts (Knot)

variable {V : ℝ → ℝ} {K q h m μ : ℝ} {p r z z₀ z₂ a b : Knot} {u v : List Knot}

/-- The count between two knots is close to the mass. -/
def Near (V : ℝ → ℝ) (K : ℝ) (p r : Knot) : Prop :=
  ((r.2 : ℝ) - p.2 - (V r.1 - V p.1)) ^ 2 ≤ K * (V r.1 - V p.1 + K)

/-- What the piece from `p` to `r` costs in a bin of height `h`. -/
def old (V : ℝ → ℝ) (h : ℝ) (p r : Knot) : ℝ := (r.1 - p.1) * h ^ 2 - 2 * h * (V r.1 - V p.1)

theorem price_piece (hq : 0 < q) (hd : q ≤ r.1 - p.1) (hN : Near V K p r)
    (hm : V r.1 - V p.1 = m * (r.1 - p.1)) :
    price V p r ≤ old V h p r - q / 2 * (m - h) ^ 2 + K * h + 2 * (K ^ 2 / q) := by
  unfold Near at hN
  unfold price old
  rw [hm] at hN ⊢
  set d := r.1 - p.1
  set N := (r.2 : ℝ) - p.2
  have hd0 : 0 < d := hq.trans_le hd
  have h1 : N * (N - 2 * (m * d)) / d ≤ K * m + K ^ 2 / d - m ^ 2 * d := by
    rw [div_le_iff₀ hd0]
    have : (K * m + K ^ 2 / d - m ^ 2 * d) * d = K * (m * d + K) - (m * d) ^ 2 := by field_simp
    rw [this]; linarith
  have h2 : K ^ 2 / d ≤ K ^ 2 / q := by gcongr
  have h3 : K * (m - h) ≤ q / 2 * (m - h) ^ 2 + K ^ 2 / q := by
    have h4 : q / 2 * (m - h) ^ 2 + K ^ 2 / q - K * (m - h) =
        ((q * (m - h) - K) ^ 2 + K ^ 2) / (2 * q) := by field_simp; ring
    have h5 : 0 ≤ ((q * (m - h) - K) ^ 2 + K ^ 2) / (2 * q) := by positivity
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (m - h))]

theorem price_piece' (hq : 0 < q) (hd : q ≤ r.1 - p.1) (hN : Near V K p r) :
    price V p r ≤ old V h p r + K * h + 2 * (K ^ 2 / q) := by
  have hd0 : r.1 - p.1 ≠ 0 := (hq.trans_le hd).ne'
  have h1 := price_piece (h := h) hq hd hN (div_mul_cancel₀ (V r.1 - V p.1) hd0).symm
  have h2 : 0 ≤ q / 2 * ((V r.1 - V p.1) / (r.1 - p.1) - h) ^ 2 := by positivity
  linarith

theorem old_add (V : ℝ → ℝ) (h : ℝ) (p z r : Knot) : old V h p z + old V h z r = old V h p r := by
  unfold old; ring

theorem total_append (V : ℝ → ℝ) (z : Knot) (v : List Knot) :
    ∀ u, total V (u ++ z :: v) = total V (u ++ [z]) + total V (z :: v)
  | [] => by simp [total]
  | [a] => by simp [total]
  | a :: b :: u => by
    have := total_append V z v (b :: u)
    simp only [List.cons_append] at this
    simp only [List.cons_append, total, this]; ring

/-- The old cost to the right of `z`. -/
def oldRight (V : ℝ → ℝ) (h : ℝ) (z : Knot) : List Knot → ℝ
  | [] => 0
  | b :: _ => old V h z b

/-- **To the right of `q`**, with a cut at `2q` or without it. -/
theorem right_part (hq : 0 < q) (hK : 0 ≤ K) (hh : 0 ≤ h) (hz : z.1 = q) (hz₂ : z₂.1 = 2 * q)
    (hv : ∀ b ∈ v, 2 * q < b.1) (hv0 : v = [] → h = 0) (h1 : Near V K z z₂)
    (h2 : ∀ b ∈ v, Near V K z b ∧ Near V K z₂ b)
    (hV : ∀ x, 2 * q ≤ x → x ≤ 3 * q → V x - V q ≤ μ / 8 * (x - q)) :
    ∃ w, (w = [] ∧ v ≠ [] ∨ w = [z₂]) ∧ ∃ m ≤ μ / 8, total V (z :: (w ++ v)) ≤
      total V v + oldRight V h z v - q / 2 * (m - h) ^ 2 + 2 * (K * h) + 4 * (K ^ 2 / q) := by
  have hKq : 0 ≤ K ^ 2 / q := by positivity
  have hKh : 0 ≤ K * h := by positivity
  -- the mean of a piece that starts at `q`
  have mean (b : Knot) (hb : 2 * q ≤ b.1) (hb' : b.1 ≤ 3 * q) :
      ∃ m ≤ μ / 8, V b.1 - V z.1 = m * (b.1 - z.1) := by
    have h3 : 0 < b.1 - z.1 := by linarith
    refine ⟨(V b.1 - V z.1) / (b.1 - z.1), ?_, (div_mul_cancel₀ _ h3.ne').symm⟩
    rw [div_le_iff₀ h3, hz]; exact hV _ hb hb'
  obtain ⟨m, hm, e⟩ := mean z₂ hz₂.ge (by linarith)
  have g1 := price_piece (h := h) hq (by linarith) h1 e
  cases v with
  | nil =>
    refine ⟨[z₂], .inr rfl, m, hm, ?_⟩
    obtain rfl := hv0 rfl
    simp only [List.append_nil, total, oldRight]
    have : old V 0 z z₂ = 0 := by simp [old]
    linarith
  | cons b v =>
    have hb := hv b (by simp)
    obtain ⟨n1, n2⟩ := h2 b (by simp)
    rcases le_total b.1 (3 * q) with h3 | h3
    · obtain ⟨m, hm, e⟩ := mean b hb.le h3
      have g2 := price_piece (h := h) hq (by linarith) n1 e
      refine ⟨[], .inl ⟨rfl, by simp⟩, m, hm, ?_⟩
      simp only [List.nil_append, total, oldRight]
      linarith
    · have g2 := price_piece' (h := h) hq (by linarith) n2
      refine ⟨[z₂], .inr rfl, m, hm, ?_⟩
      have := old_add V h z z₂ b
      simp only [List.cons_append, List.nil_append, total, oldRight]
      linarith

/-- The old cost to the left of `z`. -/
def oldLeft (V : ℝ → ℝ) (h : ℝ) (z : Knot) (u : List Knot) : ℝ :=
  (u.getLast?.map fun a => old V h a z).getD 0

/-- **To the left of `q`**, with a cut at the pole or without it. -/
theorem left_part (hq : 0 < q) (hK : 0 ≤ K) (hh : 0 ≤ h) (hz : z.1 = q) (hz₀ : z₀.1 = 0)
    (hu : ∀ a ∈ u, a.1 < 0) (hu0 : u = [] → h = 0) (h1 : Near V K z₀ z)
    (h2 : ∀ a ∈ u, Near V K a z ∧ Near V K a z₀) (hV0 : V q - V 0 = μ * q) (hμ : 0 ≤ μ)
    (hV : Monotone V) :
    ∃ w, (w = [] ∧ u ≠ [] ∨ w = [z₀]) ∧ ∃ m ≥ μ / 2, total V (u ++ w ++ [z]) ≤
      total V u + oldLeft V h z u - q / 2 * (m - h) ^ 2 + 2 * (K * h) + 4 * (K ^ 2 / q) := by
  have hKq : 0 ≤ K ^ 2 / q := by positivity
  have hKh : 0 ≤ K * h := by positivity
  have g1 := price_piece (h := h) (m := μ) hq (by linarith) h1 (by rw [hz, hz₀, hV0, sub_zero])
  rcases List.eq_nil_or_concat u with rfl | ⟨u, a, rfl⟩
  · refine ⟨[z₀], .inr rfl, μ, by linarith, ?_⟩
    obtain rfl := hu0 rfl
    have : old V 0 z₀ z = 0 := by simp [old]
    simp only [List.nil_append, List.cons_append, total, oldLeft, List.getLast?_nil, Option.map_none,
      Option.getD_none]
    linarith
  · rw [List.concat_eq_append] at *
    have ha := hu a (by simp)
    obtain ⟨n1, n2⟩ := h2 a (by simp)
    have e0 : oldLeft V h z (u ++ [a]) = old V h a z := by simp [oldLeft]
    rw [e0]
    rcases le_total (-a.1) q with h3 | h3
    · have hd : 0 < z.1 - a.1 := by linarith
      have g2 := price_piece (h := h) hq (by linarith) n1
        (div_mul_cancel₀ (V z.1 - V a.1) hd.ne').symm
      refine ⟨[], .inl ⟨rfl, by simp⟩, (V z.1 - V a.1) / (z.1 - a.1), ?_, ?_⟩
      · rw [ge_iff_le, le_div_iff₀ hd, hz]
        have := hV ha.le
        nlinarith
      · rw [List.append_nil, List.append_assoc, List.cons_append, List.nil_append, total_append]
        simp only [total]
        linarith
    · have g2 := price_piece' (h := h) hq (by linarith) n2
      refine ⟨[z₀], .inr rfl, μ, by linarith, ?_⟩
      have := old_add V h a z₀ z
      rw [List.append_assoc, List.append_assoc, List.cons_append, List.nil_append, List.cons_append,
        List.nil_append, total_append]
      simp only [total]
      linarith

/-- **The cuts gain.** -/
theorem cuts_gain (hq : 0 < q) (hK : 0 < K) (hz : z.1 = q) (hz₀ : z₀.1 = 0) (hz₂ : z₂.1 = 2 * q)
    (hu : ∀ a ∈ u, a.1 < 0) (hv : ∀ b ∈ v, 2 * q < b.1) (huv : ∀ a ∈ u, ∀ b ∈ v, a.2 ≤ b.2)
    (n1 : Near V K z₀ z) (n2 : Near V K z z₂) (n3 : ∀ a ∈ u, Near V K a z ∧ Near V K a z₀)
    (n4 : ∀ b ∈ v, Near V K z b ∧ Near V K z₂ b) (hV0 : V q - V 0 = μ * q)
    (hμ : 200 * K ≤ μ * q) (hV : Monotone V)
    (hV2 : ∀ x, 2 * q ≤ x → x ≤ 3 * q → V x - V q ≤ μ / 8 * (x - q)) :
    ∃ w₁ w₂, (w₁ = [] ∧ u ≠ [] ∨ w₁ = [z₀]) ∧ (w₂ = [] ∧ v ≠ [] ∨ w₂ = [z₂]) ∧
      total V (u ++ w₁ ++ z :: (w₂ ++ v)) < total V (u ++ v) := by
  have hμ0 : 0 < μ := by
    by_contra! h; nlinarith
  obtain ⟨h, hh, hu0, hv0, e⟩ : ∃ h : ℝ, 0 ≤ h ∧ (u = [] → h = 0) ∧ (v = [] → h = 0) ∧
      total V (u ++ v) = total V u + total V v + (oldLeft V h z u + oldRight V h z v) := by
    rcases List.eq_nil_or_concat u with rfl | ⟨u, a, rfl⟩
    · refine ⟨0, le_rfl, fun _ => rfl, fun _ => rfl, ?_⟩
      cases v <;> simp [total, oldLeft, oldRight, old]
    rw [List.concat_eq_append] at *
    cases v with
    | nil => exact ⟨0, le_rfl, fun _ => rfl, fun _ => rfl, by simp [total, oldLeft, oldRight, old]⟩
    | cons b v =>
      have ha := hu a (by simp)
      have hb := hv b (by simp)
      have hab : (a.2 : ℝ) ≤ b.2 := by exact_mod_cast huv a (by simp) b (by simp)
      have hd : 0 < b.1 - a.1 := by linarith
      refine ⟨((b.2 : ℝ) - a.2) / (b.1 - a.1), div_nonneg (by linarith) hd.le, by simp, by simp, ?_⟩
      have e0 (h : ℝ) : oldLeft V h z (u ++ [a]) = old V h a z := by simp [oldLeft]
      rw [e0, oldRight, old_add, List.append_assoc, List.cons_append, List.nil_append, total_append,
        total, price, old]
      field_simp
      ring
  obtain ⟨w₁, a1, m₁, a2, a3⟩ := left_part hq hK.le hh hz hz₀ hu hu0 n1 n3 hV0 hμ0.le hV
  obtain ⟨w₂, b1, m₂, b2, b3⟩ := right_part hq hK.le hh hz hz₂ hv hv0 n2 n4 hV2
  refine ⟨w₁, w₂, a1, b1, ?_⟩
  rw [total_append, e]
  suffices 4 * (K * h) + 8 * (K ^ 2 / q) < q / 2 * ((m₁ - h) ^ 2 + (m₂ - h) ^ 2) by linarith
  have e1 : 4 * (K * h) + 8 * (K ^ 2 / q) = (4 * K * (h * q) + 8 * K ^ 2) / q := by field_simp
  have e2 : q / 2 * ((m₁ - h) ^ 2 + (m₂ - h) ^ 2) =
      ((m₁ * q - h * q) ^ 2 + (m₂ * q - h * q) ^ 2) / 2 / q := by field_simp
  rw [e1, e2]
  gcongr
  have c1 : μ * q / 2 ≤ m₁ * q := by nlinarith
  have c2 : m₂ * q ≤ μ * q / 8 := by nlinarith
  have c3 : 0 ≤ h * q := by positivity
  generalize m₁ * q = x₁ at *
  generalize m₂ * q = x₂ at *
  generalize h * q = y at *
  generalize μ * q = M at *
  rcases le_total y (5 / 16 * M) with h5 | h5
  · nlinarith [sq_nonneg (x₂ - y), mul_self_le_mul_self (by linarith : 0 ≤ 3 / 16 * M)
      (by linarith : 3 / 16 * M ≤ x₁ - y)]
  · nlinarith [sq_nonneg (x₁ - y), mul_self_le_mul_self (by linarith : 0 ≤ 3 / 5 * y)
      (by linarith : 3 / 5 * y ≤ y - x₂)]

end TameBins.Edge.Pole
