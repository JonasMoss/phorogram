module

public import FreeCuts.Excess

/-!
# Optimal histograms of a density close to 1

If `|f - 1| ≤ ε` on [0,1], every knot `(t, i)` of an optimal histogram satisfies `|i/n - t| ≤ 2ε`.
The number of occupied bins is the number of different counts at the knots, minus one.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {p q z : Knot} {s u v : List Knot} {ε : ℝ}

theorem mass_close (hf : IsDensity f) (h : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ ε) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |(∫ x in a..b, f x) - (b - a)| ≤ ε * (b - a) := by
  have h1 : (∫ x in a..b, f x) - (b - a) = ∫ x in a..b, (f x - 1) := by
    rw [intervalIntegral.integral_sub hf.integrable.intervalIntegrable (by simp)]; simp
  rw [h1]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := ε)
    (f := fun x => f x - 1) (fun x hx => by
      rw [uIoc_of_le hab] at hx
      exact h x ⟨ha.trans hx.1.le, hx.2.trans hb⟩)
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at this

/-- `∫ (H - 1)²` for the histogram `H`. -/
def energy (n : ℕ) : List Knot → ℝ
  | p :: q :: s => (dev n q - dev n p) ^ 2 / (q.1 - p.1) + energy n (q :: s)
  | _ => 0

/-- The order of the knots. -/
abbrev Ordered (s : List Knot) : Prop := s.IsChain fun p q => p.1 < q.1 ∧ p.2 ≤ q.2

theorem chain_bounds (s : List Knot) (p : Knot) (hs : Ordered (p :: s)) :
    ∀ z ∈ p :: s, (p.1 ≤ z.1 ∧ z.1 ≤ ((p :: s).getLast (by simp)).1) ∧
      p.2 ≤ z.2 ∧ z.2 ≤ ((p :: s).getLast (by simp)).2 := by
  induction s generalizing p with
  | nil => simp
  | cons q s ih =>
    rw [Ordered, List.isChain_cons_cons] at hs
    have h := ih q hs.2
    rw [List.getLast_cons (by simp : q :: s ≠ [])]
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · have := h q (by simp)
      exact ⟨⟨le_rfl, hs.1.1.le.trans this.1.2⟩, le_rfl, hs.1.2.trans this.2.2⟩
    · have := h z hz
      exact ⟨⟨hs.1.1.le.trans this.1.1, this.1.2⟩, hs.1.2.trans this.2.1, this.2.2⟩

theorem IsPartition.shape (h : IsPartition X s) :
    ∃ t, s = (0, 0) :: t ∧ Ordered ((0, 0) :: t) ∧
      ((0, 0) :: t : List Knot).getLast (by simp) = (1, n) := by
  obtain ⟨p, t, rfl⟩ : ∃ p t, s = p :: t := by
    cases s with
    | nil => simpa using h.first
    | cons p t => exact ⟨p, t, rfl⟩
  have h0 : p = (0, 0) := by simpa using h.first
  subst h0
  refine ⟨t, rfl, h.chain, ?_⟩
  have := h.last; rw [List.getLast?_eq_some_getLast (by simp)] at this; simpa using this

theorem IsPartition.knot_bounds (h : IsPartition X s) (hz : z ∈ s) : 0 ≤ z.1 ∧ z.1 ≤ 1 := by
  obtain ⟨t, rfl, hc, hl⟩ := h.shape
  have := (chain_bounds t _ hc z hz).1
  rwa [hl] at this

theorem energy_nonneg (s : List Knot) (p : Knot) (hs : Ordered (p :: s)) :
    0 ≤ energy n (p :: s) := by
  induction s generalizing p with
  | nil => simp [energy]
  | cons q s ih =>
    rw [Ordered, List.isChain_cons_cons] at hs
    have : 0 < q.1 - p.1 := sub_pos.2 hs.1.1
    have := ih q hs.2
    rw [energy]; positivity

theorem excess_ge (hf : IsDensity f) (h : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ ε)
    (s : List Knot) (p : Knot) (hs : Ordered (p :: s)) (h0 : 0 ≤ p.1)
    (h1 : ((p :: s).getLast (by simp)).1 ≤ 1) :
    energy n (p :: s) / 2 - 2 * ε ^ 2 * (((p :: s).getLast (by simp)).1 - p.1) ≤
      excess f n (p :: s) := by
  induction s generalizing p with
  | nil => simp [energy, excess]
  | cons q s ih =>
    have hb := chain_bounds _ _ hs q (by simp)
    rw [Ordered, List.isChain_cons_cons] at hs
    rw [List.getLast_cons (by simp : q :: s ≠ [])] at h1 hb ⊢
    have i := ih q hs.2 (h0.trans hs.1.1.le) h1
    have m := mass_close hf h h0 hs.1.1.le (hb.1.2.trans h1)
    have hh : 0 < q.1 - p.1 := sub_pos.2 hs.1.1
    have key : (dev n q - dev n p) ^ 2 / (q.1 - p.1) / 2 - 2 * ε ^ 2 * (q.1 - p.1) ≤
        binExcess f n p q := by
      unfold binExcess
      generalize (∫ x in p.1..q.1, f x) - (q.1 - p.1) = I at *
      generalize dev n q - dev n p = d
      generalize q.1 - p.1 = k at *
      rw [le_div_iff₀ hh]
      have : (d ^ 2 / k / 2 - 2 * ε ^ 2 * k) * k = d ^ 2 / 2 - 2 * (ε * k) ^ 2 := by
        field_simp
      rw [this]
      have : I ^ 2 ≤ (ε * k) ^ 2 := sq_le_sq' (abs_le.1 m).1 (abs_le.1 m).2
      nlinarith [sq_nonneg (d - 2 * I)]
    rw [energy, excess]; linarith

theorem dev_sq_le (s : List Knot) (p : Knot) (hs : Ordered (p :: s)) :
    ∀ z ∈ p :: s, (dev n z - dev n p) ^ 2 ≤
      energy n (p :: s) * (((p :: s).getLast (by simp)).1 - p.1) := by
  induction s generalizing p with
  | nil => simp [energy]
  | cons q s ih =>
    have hb := chain_bounds _ _ hs q (by simp)
    have he := energy_nonneg (n := n) _ _ hs
    rw [Ordered, List.isChain_cons_cons] at hs
    rw [List.getLast_cons (by simp : q :: s ≠ [])] at hb ⊢
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · simpa using mul_nonneg he (sub_nonneg.2 (hb.1.1.trans hb.1.2))
    · have i := ih q hs.2 z hz
      have e0 := energy_nonneg (n := n) _ _ hs.2
      have hh : 0 < q.1 - p.1 := sub_pos.2 hs.1.1
      rw [energy]
      have e1 : dev n z - dev n p = (dev n z - dev n q) + (dev n q - dev n p) := by ring
      have e2 : ((q :: s).getLast (by simp)).1 - p.1 =
        (((q :: s).getLast (by simp)).1 - q.1) + (q.1 - p.1) := by ring
      have hL : 0 ≤ ((q :: s).getLast (by simp)).1 - q.1 := sub_nonneg.2 hb.1.2
      rw [e1, e2]
      generalize ((q :: s).getLast (by simp)).1 - q.1 = L at *
      generalize energy n (q :: s) = E at *
      generalize dev n z - dev n q = a at *
      generalize dev n q - dev n p = d at *
      generalize q.1 - p.1 = k at *
      have hd : d ^ 2 = d ^ 2 / k * k := by field_simp
      have hG : 0 ≤ d ^ 2 / k := by positivity
      generalize d ^ 2 / k = G at *
      have h2 : (2 * (a * d)) ^ 2 ≤ (E * k + G * L) ^ 2 := by
        have : a ^ 2 * d ^ 2 ≤ (E * L) * (G * k) := by
          rw [hd]; exact mul_le_mul_of_nonneg_right i (by positivity)
        nlinarith [sq_nonneg (E * k - G * L)]
      have h3 := abs_le_of_sq_le_sq' h2 (by positivity)
      nlinarith [h3.2]

theorem excess_single (hn : 0 < n) : excess f n [(0, 0), (1, n)] = 0 := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp [excess, binExcess, dev, this]

theorem isPartition_single (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) : IsPartition X [(0, 0), (1, n)] := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · refine ⟨le_of_eq ?_, Nat.zero_le _⟩
    simp only [below, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ => not_lt.2 (hX i).1
  · refine ⟨(below_le_upto X 1).trans (upto_le X 1), le_of_eq ?_⟩
    rw [upto, Finset.filter_true_of_mem fun i _ => (hX i).2]; simp

/-- The knots of an optimal histogram are close to the diagonal. -/
theorem IsOptimal.dev_le (h : IsOptimal f X s) (hn : 0 < n) (hf : IsDensity f)
    (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) (hε : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ ε) (hz : z ∈ s) :
    |dev n z| ≤ 2 * ε := by
  have h1 := h.2 _ (isPartition_single hX)
  rw [h.1.loss_eq hn hf, (isPartition_single hX).loss_eq hn hf, excess_single hn] at h1
  have e0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 (by simp))
  obtain ⟨t, rfl, hc, hl⟩ := h.1.shape
  have h2 := excess_ge (n := n) hf hε t _ hc le_rfl (by rw [hl])
  have h3 := dev_sq_le (n := n) t _ hc z hz
  rw [hl] at h2 h3
  have d0 : dev n (0, 0) = 0 := by simp [dev]
  rw [d0] at h3
  simp only [sub_zero, mul_one] at h2 h3
  exact abs_le_of_sq_le_sq (by nlinarith) (by positivity)

/-! ## Counts at the knots -/

/-- The counts at the knots. -/
def counts (s : List Knot) : Finset ℕ := (s.map Prod.snd).toFinset

theorem mem_counts {i : ℕ} : i ∈ counts s ↔ ∃ z ∈ s, z.2 = i := by simp [counts]

theorem bins_succ (s : List Knot) (p : Knot) (hs : Ordered (p :: s)) :
    bins (p :: s) + 1 = (counts (p :: s)).card := by
  induction s generalizing p with
  | nil => simp [bins, counts]
  | cons q s ih =>
    rw [Ordered, List.isChain_cons_cons] at hs
    have i := ih q hs.2
    have e : counts (p :: q :: s) = insert p.2 (counts (q :: s)) := by simp [counts]
    rw [e, bins]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem]
      · omega
      · rw [mem_counts]; rintro ⟨z, hz, hz2⟩
        have := (chain_bounds _ _ hs.2 z hz).2.1; omega
    · rw [Finset.insert_eq_of_mem]
      · omega
      · exact mem_counts.2 ⟨q, by simp, by have := hs.1.2; omega⟩

/-- A count that does not occur at a knot is passed inside a bin. -/
theorem exists_bin_of_missing (s : List Knot) (p : Knot) (hs : Ordered (p :: s)) {i : ℕ}
    (h0 : p.2 < i) (h1 : i < ((p :: s).getLast (by simp)).2) (hi : i ∉ counts (p :: s)) :
    ∃ u a b v, p :: s = u ++ a :: b :: v ∧ a.2 < i ∧ i < b.2 := by
  induction s generalizing p with
  | nil => simp at h1; omega
  | cons q s ih =>
    rw [Ordered, List.isChain_cons_cons] at hs
    rw [List.getLast_cons (by simp : q :: s ≠ [])] at h1
    rcases lt_trichotomy q.2 i with h | h | h
    · obtain ⟨u, a, b, v, e, h2⟩ := ih q hs.2 h h1 (fun hc => hi (by
        rw [mem_counts] at hc ⊢; obtain ⟨z, hz, e⟩ := hc; exact ⟨z, by simp [hz], e⟩))
      exact ⟨p :: u, a, b, v, by rw [e]; rfl, h2⟩
    · exact absurd (mem_counts.2 ⟨q, by simp, h⟩) hi
    · exact ⟨[], p, q, s, rfl, h0, h⟩

/-- If no observation is as close to `c` as `t`, the counts at `t` are those at `c`. -/
theorem count_near {t c : ℝ} (h : ∀ i, |t - c| < |X i - c|) :
    below X t = below X c ∧ upto X t = below X c := by
  have h1 : ∀ i, (X i < t ↔ X i < c) ∧ (X i ≤ t ↔ X i < c) := by
    intro i
    have := h i
    have a := abs_lt.1 this
    rcases lt_abs.1 this with h2 | h2
    · have b := neg_abs_le (t - c)
      have b' := le_abs_self (t - c)
      constructor <;> constructor <;> intro h3 <;> linarith
    · have b := neg_abs_le (t - c)
      have b' := le_abs_self (t - c)
      constructor <;> constructor <;> intro h3 <;> linarith
  constructor
  · unfold below; congr 1; ext i; simp [(h1 i).1]
  · unfold below upto; congr 1; ext i; simp [(h1 i).2]

end FreeCuts
