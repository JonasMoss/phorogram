module

public import CantorBins.SmoothRow
public import CantorBins.Tools
public import TameBins.GapExist
import Mathlib.Tactic

/-!
# Best histograms of a density with a small slope

Let the density `g` on [0,1] have the slope at most 1/100. For every sample all heights of a best
histogram are close to 1 (`Top.flat`, `Top.low`): neighbouring heights differ by at most twice the
difference of the means of `g`, as otherwise it is better to join the two bins (`Top.join`). So
there is no empty bin (`Top.strict`), and the first and the last knot are 0 and 1 (`Top.ends`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace CantorBins.Bumps
open TameBins
open FreeCuts (Knot below upto loss binLoss height)

variable {n : ℕ} {X : Fin n → ℝ} {g g' : ℝ → ℝ} {δ : ℝ} {s s' u v : List Knot} {p q z : Knot}
  {T T' : ℕ → ℝ} {m m' : ℕ → ℕ} {r r' : ℕ}

/-- A histogram on [0,1] with the least loss. -/
def Top (g : ℝ → ℝ) (X : Fin n → ℝ) (s : List Knot) : Prop :=
  IsHist (Icc 0 1) X s ∧ ∀ s', IsHist (Icc 0 1) X s' → loss g n s ≤ loss g n s'

theorem Top.mem_best (h : Top g X s) : contents s ∈ best g (Icc 0 1) X := fun _ hε =>
  ⟨s, ⟨h.1, fun s' hs' => (h.2 s' hs').trans (le_add_of_nonneg_right hε.le)⟩, rfl⟩

/-- On [0,1] every best list is attained. -/
theorem exists_top (hg : Density g) (hn : 0 < n) {c : List ℕ} (hc : c ∈ best g (Icc 0 1) X) :
    ∃ s, Top g X s ∧ contents s = c := by
  obtain ⟨s, h, rfl⟩ := Gap.exists_core hg isClosed_Icc hn hc
  obtain ⟨p, t, rfl, h1, h2⟩ := h.1.exists_cons
  have h3 : IsHist (Icc 0 1) X (p :: t) :=
    (h1.mono fun h => h bddAbove_Icc).hist (h2.resolve_right fun h => h bddBelow_Icc)
  exact ⟨_, ⟨h3, fun s' hs' => h.2 s' (Gap.core_of_hist hs').1⟩, (Gap.core_of_hist h3).2.symm⟩

/-! ### Rows of knots -/

/-- The knots `(T 0, m 0), …, (T r, m r)`. -/
def row (T : ℕ → ℝ) (m : ℕ → ℕ) : ℕ → List Knot
  | 0 => [(T 0, m 0)]
  | r + 1 => (T 0, m 0) :: row (fun i => T (i + 1)) (fun i => m (i + 1)) r

theorem row_cons (T : ℕ → ℝ) (m : ℕ → ℕ) (r : ℕ) : ∃ t, row T m r = (T 0, m 0) :: t := by
  cases r <;> exact ⟨_, rfl⟩

theorem exists_row : ∀ (s : List Knot) (p : Knot), ∃ T m r, p :: s = row T m r := by
  intro s
  induction s with
  | nil => exact fun p => ⟨fun _ => p.1, fun _ => p.2, 0, rfl⟩
  | cons q s ih =>
    intro p
    obtain ⟨T, m, r, h⟩ := ih q
    refine ⟨fun i => i.casesOn p.1 T, fun i => i.casesOn p.2 m, r + 1, ?_⟩
    rw [h]; rfl

theorem mem_row : z ∈ row T m r ↔ ∃ i ≤ r, z = (T i, m i) := by
  induction r generalizing T m with
  | zero => simp [row]
  | succ r ih =>
    rw [row, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      exacts [⟨0, Nat.zero_le _, h⟩, ⟨i + 1, by omega, h⟩]
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => exact .inl h
      | succ i => exact .inr ⟨i, by omega, h⟩

theorem chain_row {R : Knot → Knot → Prop} :
    (row T m r).IsChain R ↔ ∀ i < r, R (T i, m i) (T (i + 1), m (i + 1)) := by
  induction r generalizing T m with
  | zero => simp [row]
  | succ r ih =>
    obtain ⟨t, ht⟩ := row_cons (fun i => T (i + 1)) (fun i => m (i + 1)) r
    rw [row, ht, List.isChain_cons_cons, ← ht, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero => exact h1
      | succ i => exact h2 i (by omega)
    · exact fun h => ⟨h 0 (by omega), fun i hi => h (i + 1) (by omega)⟩

theorem last_row : (row T m r).getLast? = some (T r, m r) := by
  induction r generalizing T m with
  | zero => rfl
  | succ r ih =>
    obtain ⟨t, ht⟩ := row_cons (fun i => T (i + 1)) (fun i => m (i + 1)) r
    rw [row, ht, List.getLast?_cons_cons, ← ht, ih]

theorem loss_row : loss g n (row T m r) =
    ∑ i ∈ Finset.range r, binLoss g n (T i, m i) (T (i + 1), m (i + 1)) := by
  induction r generalizing T m with
  | zero => rfl
  | succ r ih =>
    obtain ⟨t, ht⟩ := row_cons (fun i => T (i + 1)) (fun i => m (i + 1)) r
    rw [row, ht, loss, ← ht, ih, Finset.sum_range_succ', add_comm]

theorem hist_row : IsHist (Icc 0 1) X (row T m r) ↔ m 0 = 0 ∧ m r = n ∧
    (∀ i < r, T i < T (i + 1) ∧ m i ≤ m (i + 1)) ∧
    ∀ i ≤ r, T i ∈ Icc (0 : ℝ) 1 ∧ below X (T i) ≤ m i ∧ m i ≤ upto X (T i) := by
  obtain ⟨t, ht⟩ := row_cons T m r
  constructor
  · intro h
    refine ⟨?_, ?_, chain_row.1 h.chain, fun i hi => ⟨h.place _ (mem_row.2 ⟨i, hi, rfl⟩),
      h.count _ (mem_row.2 ⟨i, hi, rfl⟩)⟩⟩
    · obtain ⟨p, h1, h2⟩ := h.first
      rw [ht, List.head?_cons, Option.some_inj] at h1; rw [← h1] at h2; exact h2
    · obtain ⟨p, h1, h2⟩ := h.last
      rw [last_row, Option.some_inj] at h1; rw [← h1] at h2; exact h2
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨chain_row.2 h3, ⟨_, by rw [ht]; rfl, h1⟩, ⟨_, last_row, h2⟩, ?_, ?_⟩ <;> intro z hz <;>
      obtain ⟨i, hi, rfl⟩ := mem_row.1 hz
    exacts [(h4 i hi).1, (h4 i hi).2]

theorem split_row {i : ℕ} (hi : i + 2 ≤ r) : ∃ u v, row T m r =
    u ++ (T i, m i) :: (T (i + 1), m (i + 1)) :: (T (i + 2), m (i + 2)) :: v := by
  induction i generalizing T m r with
  | zero =>
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    obtain ⟨t, ht⟩ := row_cons (fun i => T (i + 1 + 1)) (fun i => m (i + 1 + 1)) r
    exact ⟨[], t, by rw [row, row, ht]; rfl⟩
  | succ i ih =>
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    obtain ⟨u, v, h⟩ := ih (T := fun i => T (i + 1)) (m := fun i => m (i + 1)) (r := r) (by omega)
    exact ⟨(T 0, m 0) :: u, v, by rw [row, h]; rfl⟩

/-- Strict rows with the same contents have the same counts. -/
theorem counts_eq (h0 : m 0 = m' 0) (h : ∀ i < r, m i < m (i + 1))
    (h' : ∀ i < r', m' i < m' (i + 1))
    (hc : contents (row T m r) = contents (row T' m' r')) : r = r' ∧ ∀ i ≤ r, m i = m' i := by
  have step {T : ℕ → ℝ} {m : ℕ → ℕ} {r : ℕ} (h : m 0 < m 1) : contents (row T m (r + 1)) =
      (m 1 - m 0) :: contents (row (fun i => T (i + 1)) (fun i => m (i + 1)) r) := by
    obtain ⟨t, ht⟩ := row_cons (fun i => T (i + 1)) (fun i => m (i + 1)) r
    rw [row, ht, contents]; simp [h]
  induction r generalizing T m T' m' r' with
  | zero =>
    cases r' with
    | zero => exact ⟨rfl, fun i hi => by rw [Nat.le_zero.1 hi, h0]⟩
    | succ r' => rw [step (h' 0 (by omega))] at hc; simp [row, contents] at hc
  | succ r ih =>
    cases r' with
    | zero => rw [step (h 0 (by omega))] at hc; simp [row, contents] at hc
    | succ r' =>
      have k := h 0 (by omega)
      have k' := h' 0 (by omega)
      rw [step k, step k', List.cons.injEq] at hc
      obtain ⟨e1, e2⟩ := ih (m := fun i => m (i + 1)) (m' := fun i => m' (i + 1)) (r' := r')
        (by simp only [zero_add] at *; omega) (fun i hi => h (i + 1) (by omega))
        (fun i hi => h' (i + 1) (by omega)) hc.2
      refine ⟨by rw [e1], fun i hi => ?_⟩
      cases i with
      | zero => exact h0
      | succ i => exact e2 i (by omega)

/-! ### Heights -/

/-- The share of the observations in bin `i`. -/
def part (n : ℕ) (m : ℕ → ℕ) (i : ℕ) : ℝ := ((m (i + 1) : ℝ) - m i) / n

/-- **It does not pay to join two bins**, so their heights are close. -/
theorem Top.join (h : Top g X (row T m r)) (hg : Integrable g) {i : ℕ} (hi : i + 2 ≤ r) :
    |part n m (i + 1) / (T (i + 2) - T (i + 1)) - part n m i / (T (i + 1) - T i)| ≤
      2 * |mean g (T (i + 1)) (T (i + 2)) - mean g (T i) (T (i + 1))| := by
  obtain ⟨h0, hn, h1, h2⟩ := hist_row.1 h.1
  obtain ⟨u, v, e⟩ := split_row (T := T) (m := m) hi
  have l1 : 0 < T (i + 1) - T i := sub_pos.2 (h1 i (by omega)).1
  have l2 : 0 < T (i + 2) - T (i + 1) := sub_pos.2 (h1 (i + 1) (by omega)).1
  have hs : IsHist (Icc 0 1) X (u ++ (T i, m i) :: (T (i + 2), m (i + 2)) :: v) := by
    have k := h.1
    rw [e] at k
    refine ⟨?_, ?_, ?_, fun z hz => k.place z ?_, fun z hz => k.count z ?_⟩
    · have c := k.chain
      rw [List.isChain_append_cons_cons, List.isChain_cons_cons] at c
      rw [List.isChain_append_cons_cons]
      exact ⟨c.1, ⟨c.2.1.1.trans c.2.2.1.1, c.2.1.2.trans c.2.2.1.2⟩, c.2.2.2⟩
    · simpa [List.head?_append] using k.first
    · simpa [List.getLast?_append] using k.last
    all_goals simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
  have k := h.2 _ hs
  rw [e, FreeCuts.loss_insert, Gap.bin_eq _ _ _ _ (h1 i (by omega)).1,
    Gap.bin_eq _ _ _ _ (h1 (i + 1) (by omega)).1, Gap.bin_eq _ _ _ _
      ((h1 i (by omega)).1.trans (h1 (i + 1) (by omega)).1)] at k
  have ii (a b : ℝ) : IntervalIntegrable g volume a b := hg.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii (T i) (T (i + 1)))
    (ii (T (i + 1)) (T (i + 2)))] at k
  simp only at k
  set h₁ := T (i + 1) - T i with e1
  set h₂ := T (i + 2) - T (i + 1) with e2
  rw [show T (i + 2) - T i = h₁ + h₂ by rw [e1, e2]; ring,
    show ((m (i + 2) : ℝ) - m i) / n = part n m i + part n m (i + 1) by unfold part; ring,
    show ((m (i + 2) : ℝ) - m (i + 1)) / n = part n m (i + 1) from rfl,
    show ((m (i + 1) : ℝ) - m i) / n = part n m i from rfl] at k
  simp only [mean, ← e1, ← e2]
  generalize part n m i = x₁ at *
  generalize part n m (i + 1) = x₂ at *
  generalize (∫ x in T i..T (i + 1), g x) = G₁ at *
  generalize (∫ x in T (i + 1)..T (i + 2), g x) = G₂ at *
  set d := x₂ / h₂ - x₁ / h₁ with hd
  set D := G₂ / h₂ - G₁ / h₁ with hD
  have key : h₁⁻¹ * (x₁ * (x₁ - 2 * G₁)) + h₂⁻¹ * (x₂ * (x₂ - 2 * G₂)) -
      (h₁ + h₂)⁻¹ * ((x₁ + x₂) * (x₁ + x₂ - 2 * (G₁ + G₂))) =
      h₁ * h₂ / (h₁ + h₂) * (d * (d - 2 * D)) := by
    rw [hd, hD]; field_simp; ring
  have k2 : h₁ * h₂ / (h₁ + h₂) * (d * (d - 2 * D)) ≤ 0 := by rw [← key]; linarith
  have k3 : d * (d - 2 * D) ≤ 0 := by
    by_contra! hc
    exact absurd k2 (not_le.2 (by positivity))
  have k4 : |d| * |d| ≤ |d| * (2 * |D|) := by
    rw [abs_mul_abs_self]
    have := le_abs_self (d * D)
    rw [abs_mul] at this
    linarith
  rcases (abs_nonneg d).eq_or_lt with h5 | h5
  · rw [← h5]; positivity
  · exact le_of_mul_le_mul_left k4 h5

/-- The sum of the jumps of the height is small. -/
theorem Top.jumps (h : Top g X (row T m r)) (hg : Mild g) : ∑ i ∈ Finset.range (r - 1),
    |part n m (i + 1) / (T (i + 2) - T (i + 1)) - part n m i / (T (i + 1) - T i)| ≤ 1 / 20 := by
  obtain ⟨h0, hn, h1, h2⟩ := hist_row.1 h.1
  have b (i : ℕ) (hi : i ∈ Finset.range (r - 1)) :
      |part n m (i + 1) / (T (i + 2) - T (i + 1)) - part n m i / (T (i + 1) - T i)| ≤
        1 / 50 * ((T (i + 2) - T (i + 1)) + (T (i + 1) - T i)) := by
    have hi := Finset.mem_range.1 hi
    refine (h.join hg.integrable (by omega)).trans ?_
    have m0 := (h2 i (by omega)).1
    have m1 := (h2 (i + 1) (by omega)).1
    have m2 := (h2 (i + 2) (by omega)).1
    have l1 := (h1 i (by omega)).1
    have l2 : T (i + 1) < T (i + 2) := (h1 (i + 1) (by omega)).1
    have k1 : |mean g (T i) (T (i + 1)) - g (T (i + 1))| ≤ 1 / 100 * (T (i + 1) - T i) :=
      mean_near hg.integrable l1 fun x hx =>
        (hg.slope x ⟨m0.1.trans hx.1, hx.2.trans m1.2⟩ _ m1).trans (by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx.2)]; linarith [hx.1])
    have k2 : |mean g (T (i + 1)) (T (i + 2)) - g (T (i + 1))| ≤
        1 / 100 * (T (i + 2) - T (i + 1)) :=
      mean_near hg.integrable l2 fun x hx =>
        (hg.slope x ⟨m1.1.trans hx.1, hx.2.trans m2.2⟩ _ m1).trans (by
          rw [abs_of_nonneg (sub_nonneg.2 hx.1)]; linarith [hx.2])
    have k3 := abs_sub_le (mean g (T (i + 1)) (T (i + 2))) (g (T (i + 1)))
      (mean g (T i) (T (i + 1)))
    rw [abs_sub_comm (g _)] at k3
    linarith
  refine (Finset.sum_le_sum b).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub (fun i => T (i + 1)),
    Finset.sum_range_sub]
  have a1 := (h2 (r - 1 + 1 - 1) (by omega)).1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · norm_num
  · have e : r - 1 + 1 = r := by omega
    rw [e] at a1 ⊢
    have a2 := (h2 r le_rfl).1
    have a3 := (h2 0 (by omega)).1
    have a4 := (h2 (0 + 1) (by omega)).1
    linarith [a1.2, a2.2, a3.1, a4.1]

/-- All heights are close to each other. -/
theorem Top.flat (h : Top g X (row T m r)) (hg : Mild g) {i j : ℕ} (hi : i < r) (hj : j < r) :
    |part n m i / (T (i + 1) - T i) - part n m j / (T (j + 1) - T j)| ≤ 1 / 20 := by
  set H : ℕ → ℝ := fun i => part n m i / (T (i + 1) - T i)
  have key {i j : ℕ} (hij : i ≤ j) (hj : j < r) : |H i - H j| ≤ 1 / 20 := by
    have k := dist_le_Ico_sum_dist H hij
    rw [Real.dist_eq] at k
    refine k.trans (le_trans ?_ (h.jumps hg))
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (r - 1)) (fun x hx => ?_)
      fun _ _ _ => dist_nonneg).trans (Finset.sum_le_sum fun x _ => ?_)
    · have := Finset.mem_Ico.1 hx
      exact Finset.mem_range.2 (by omega)
    · rw [dist_comm, Real.dist_eq]
  rcases le_total i j with hij | hij
  · exact key hij hj
  · have := key hij hi
    rwa [abs_sub_comm] at this

theorem sum_part (hn : 0 < n) (h0 : m 0 = 0) (h1 : m r = n) :
    ∑ i ∈ Finset.range r, part n m i = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [part]
  rw [← Finset.sum_div, Finset.sum_range_sub fun i => (m i : ℝ), h0, h1]
  simp [hn']

theorem Top.low (h : Top g X (row T m r)) (hg : Mild g) (hn : 0 < n) {i : ℕ} (hi : i < r) :
    9 / 10 ≤ part n m i / (T (i + 1) - T i) := by
  obtain ⟨h0, h1, h2, h3⟩ := hist_row.1 h.1
  by_contra! hlt
  have k : ∑ j ∈ Finset.range r, part n m j < ∑ j ∈ Finset.range r, (T (j + 1) - T j) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_range.2 hi⟩ fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    have k := (abs_le.1 (h.flat hg hi hj)).1
    have k2 : part n m j / (T (j + 1) - T j) < 1 := by linarith
    rwa [div_lt_one (sub_pos.2 (h2 j hj).1)] at k2
  rw [sum_part hn h0 h1, Finset.sum_range_sub] at k
  linarith [(h3 r le_rfl).1.2, (h3 0 (Nat.zero_le _)).1.1]

theorem Top.strict (h : Top g X (row T m r)) (hg : Mild g) (hn : 0 < n) {i : ℕ} (hi : i < r) :
    m i < m (i + 1) := by
  refine lt_of_le_of_ne ((hist_row.1 h.1).2.2.1 i hi).2 fun e => ?_
  have := h.low hg hn hi
  rw [part, ← e, sub_self, zero_div, zero_div] at this
  norm_num at this

/-- The first knot is 0 and the last one is 1. -/
theorem Top.ends (h : Top g X (row T m r)) (hg : Mild g) (hn : 0 < n) : T 0 = 0 ∧ T r = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := hist_row.1 h.1
  constructor
  · by_contra hne
    have hlt : 0 < T 0 := lt_of_le_of_ne (h3 0 (Nat.zero_le _)).1.1 (Ne.symm hne)
    obtain ⟨t, ht⟩ := row_cons T m r
    have k := h
    rw [ht] at k
    obtain ⟨k1, k2, -⟩ := k.1.cons (f := g) (a := 0) (by simp) hlt
    have k3 : Top g X (row (fun i => i.casesOn 0 T) (fun i => i.casesOn 0 m) (r + 1)) := by
      have e : row (fun i => i.casesOn 0 T) (fun i => i.casesOn 0 m) (r + 1) =
          (0, 0) :: (T 0, m 0) :: t := by rw [← ht]; rfl
      rw [e]
      exact ⟨k1, fun s' hs' => k2.trans_le (k.2 s' hs')⟩
    have := k3.strict hg hn (i := 0) (by omega)
    simp [h0] at this
  · by_contra hne
    have hlt : T r < 1 := lt_of_le_of_ne (h3 r le_rfl).1.2 hne
    obtain ⟨k1, k2, -⟩ := h.1.snoc (f := g) last_row (b := 1) (by simp) hlt
    have e : row T m r ++ [(1, n)] =
        row (fun i => if i ≤ r then T i else 1) (fun i => if i ≤ r then m i else n) (r + 1) := by
      have key : ∀ (r : ℕ) (T : ℕ → ℝ) (m : ℕ → ℕ), row T m r ++ [(1, n)] =
          row (fun i => if i ≤ r then T i else 1) (fun i => if i ≤ r then m i else n) (r + 1) := by
        intro r
        induction r with
        | zero => intro T m; simp [row]
        | succ r ih => intro T m; rw [row, List.cons_append, ih]; simp [row]
      exact key r T m
    have k3 : Top g X (row (fun i => if i ≤ r then T i else 1) (fun i => if i ≤ r then m i else n)
        (r + 1)) := by
      rw [← e]; exact ⟨k1, fun s' hs' => k2.trans_le (h.2 s' hs')⟩
    have := k3.strict hg hn (i := r) (by omega)
    simp [h1] at this

/-- A best histogram is a row in the sense of `Row`. -/
theorem Top.isRow (h : Top g X (row T m r)) (hg : Mild g) (hn : 0 < n) : Row T (part n m) r := by
  obtain ⟨h0, h1, h2, h3⟩ := hist_row.1 h.1
  obtain ⟨e0, e1⟩ := h.ends hg hn
  refine ⟨e0, e1, fun i hi => (h2 i hi).1, fun i hi => h.low hg hn hi, fun i hi => ?_,
    (h.jumps hg).trans (by norm_num)⟩
  by_contra! hlt
  have k : ∑ j ∈ Finset.range r, (T (j + 1) - T j) < ∑ j ∈ Finset.range r, part n m j := by
    refine Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_range.2 hi⟩ fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    have k := (abs_le.1 (h.flat hg hi hj)).2
    have k2 : 1 < part n m j / (T (j + 1) - T j) := by linarith
    rwa [one_lt_div (sub_pos.2 (h2 j hj).1)] at k2
  rw [sum_part hn h0 h1, Finset.sum_range_sub, e0, e1] at k
  norm_num at k

end CantorBins.Bumps
