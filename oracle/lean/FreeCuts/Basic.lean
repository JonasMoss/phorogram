module

public import Mathlib

/-!
# Free cuts: definitions

A histogram of a sample `X` on [0,1] is given by its knots. A *knot* is a pair `(t, i)`: a place
`t` and the number `i` of observations to the left of the cut. An observation exactly at `t` may be
counted on either side. A partition is a list of knots from `(0, 0)` to `(1, n)`.

The loss of a histogram `H` is `∫ H² - 2 ∫ H f`, which is `∫ (H - f)² - ∫ f²`. A partition is
optimal if no other partition has a smaller loss. `mMin` and `mMax` are the least and the greatest
number of occupied bins of optimal partitions.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

/-- A place and the number of observations to its left. -/
abbrev Knot := ℝ × ℕ

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {p q z : Knot} {s s' u v : List Knot}

/-- Number of observations strictly to the left of `t`. -/
def below (X : Fin n → ℝ) (t : ℝ) : ℕ := (Finset.univ.filter fun i => X i < t).card

/-- Number of observations at `t` or to the left of it. -/
def upto (X : Fin n → ℝ) (t : ℝ) : ℕ := (Finset.univ.filter fun i => X i ≤ t).card

/-- Height of the histogram on the bin between two knots. -/
def height (n : ℕ) (p q : Knot) : ℝ := ((q.2 : ℝ) - p.2) / (n * (q.1 - p.1))

/-- `∫ H² - 2 ∫ H f` over the bin between two knots. -/
def binLoss (f : ℝ → ℝ) (n : ℕ) (p q : Knot) : ℝ :=
  height n p q ^ 2 * (q.1 - p.1) - 2 * height n p q * ∫ x in p.1..q.1, f x

/-- `∫ H² - 2 ∫ H f`, summed over the bins. -/
def loss (f : ℝ → ℝ) (n : ℕ) : List Knot → ℝ
  | p :: q :: s => binLoss f n p q + loss f n (q :: s)
  | _ => 0

/-- Number of occupied bins. -/
def bins : List Knot → ℕ
  | p :: q :: s => (if p.2 < q.2 then 1 else 0) + bins (q :: s)
  | _ => 0

/-- The knots of a histogram of the sample `X` on [0,1]. -/
structure IsPartition (X : Fin n → ℝ) (s : List Knot) : Prop where
  chain : s.IsChain fun p q => p.1 < q.1 ∧ p.2 ≤ q.2
  first : s.head? = some (0, 0)
  last : s.getLast? = some (1, n)
  count : ∀ p ∈ s, below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1

/-- No histogram of the sample `X` is closer to `f` in mean square. -/
def IsOptimal (f : ℝ → ℝ) (X : Fin n → ℝ) (s : List Knot) : Prop :=
  IsPartition X s ∧ ∀ s', IsPartition X s' → loss f n s ≤ loss f n s'

/-- The least number of occupied bins of an optimal histogram. -/
def mMin (f : ℝ → ℝ) (X : Fin n → ℝ) : ℕ := sInf {m | ∃ s, IsOptimal f X s ∧ bins s = m}

/-- The greatest number of occupied bins of an optimal histogram. -/
def mMax (f : ℝ → ℝ) (X : Fin n → ℝ) : ℕ := sSup {m | ∃ s, IsOptimal f X s ∧ bins s = m}

/-- `n` independent observations with density `f`. -/
def sampleLaw (f : ℝ → ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => volume.withDensity fun x => ENNReal.ofReal (f x)

/-- `f` is a density on [0,1]: nonnegative, zero outside, with integral one. -/
structure IsDensity (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  outside : ∀ x, x ∉ Icc (0 : ℝ) 1 → f x = 0
  integrable : Integrable f
  total : ∫ x in (0 : ℝ)..1, f x = 1

/-- The knots at which a cut is free: the bins on both sides are occupied and have equal height. -/
def freeKnots (n : ℕ) : List Knot → ℕ
  | p :: q :: r :: s => (if p.2 < q.2 ∧ q.2 < r.2 ∧ height n p q = height n q r then 1 else 0) +
      freeKnots n (q :: r :: s)
  | _ => 0

/-! ## Joining and cutting -/

theorem loss_append (u : List Knot) (p : Knot) (v : List Knot) :
    loss f n (u ++ p :: v) = loss f n (u ++ [p]) + loss f n (p :: v) := by
  induction u with
  | nil => simp [loss]
  | cons a u ih =>
    cases u with
    | nil => cases v <;> simp [loss]
    | cons b u =>
      simp only [List.cons_append, loss] at ih ⊢
      rw [ih]; ring

theorem bins_append (u : List Knot) (p : Knot) (v : List Knot) :
    bins (u ++ p :: v) = bins (u ++ [p]) + bins (p :: v) := by
  induction u with
  | nil => simp [bins]
  | cons a u ih =>
    cases u with
    | nil => cases v <;> simp [bins]
    | cons b u =>
      simp only [List.cons_append, bins] at ih ⊢
      rw [ih]; ring

/-- A cut at `z` changes the loss only in its bin. -/
theorem loss_insert (u v : List Knot) (p z q : Knot) :
    loss f n (u ++ p :: z :: q :: v) =
      loss f n (u ++ p :: q :: v) + (binLoss f n p z + binLoss f n z q - binLoss f n p q) := by
  rw [loss_append u p (z :: q :: v), loss_append u p (q :: v)]; simp only [loss]; ring

theorem bins_insert (u v : List Knot) (p z q : Knot) :
    bins (u ++ p :: z :: q :: v) + (if p.2 < q.2 then 1 else 0) =
      bins (u ++ p :: q :: v) + ((if p.2 < z.2 then 1 else 0) + if z.2 < q.2 then 1 else 0) := by
  rw [bins_append u p (z :: q :: v), bins_append u p (q :: v)]; simp only [bins]; omega

theorem below_le_upto (X : Fin n → ℝ) (t : ℝ) : below X t ≤ upto X t :=
  Finset.card_le_card fun _ h => by simp at h ⊢; exact h.le

theorem below_mono (X : Fin n → ℝ) {t t' : ℝ} (h : t ≤ t') : below X t ≤ below X t' :=
  Finset.card_le_card fun _ => by simp; exact fun hi => hi.trans_le h

theorem upto_le_below (X : Fin n → ℝ) {t t' : ℝ} (h : t < t') : upto X t ≤ below X t' :=
  Finset.card_le_card fun _ => by simp; exact fun hi => hi.trans_lt h

theorem upto_le (X : Fin n → ℝ) (t : ℝ) : upto X t ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- A partition stays a partition if a knot is added. -/
theorem IsPartition.insert (h : IsPartition X (u ++ p :: q :: v)) (h1 : p.1 < z.1)
    (h2 : z.1 < q.1) (h3 : below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) :
    IsPartition X (u ++ p :: z :: q :: v) := by
  have hp := h.count p (by simp)
  have hq := h.count q (by simp)
  have hpz : p.2 ≤ z.2 := hp.2.trans ((upto_le_below X h1).trans h3.1)
  have hzq : z.2 ≤ q.2 := h3.2.trans ((upto_le_below X h2).trans hq.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc := h.chain
    rw [List.isChain_append] at hc ⊢
    simp only [List.isChain_cons_cons] at hc ⊢
    refine ⟨hc.1, ⟨⟨h1, hpz⟩, ⟨h2, hzq⟩, hc.2.1.2⟩, ?_⟩
    simpa using hc.2.2
  · have := h.first; cases u <;> simpa using this
  · have := h.last; simpa using this
  · intro a ha
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with ha | rfl | rfl | ha
    · exact h.count a (by simp [ha])
    · exact hp
    · exact h3
    · exact h.count a (by simp only [List.mem_append, List.mem_cons]; tauto)

/-- A partition stays a partition if a knot is removed. -/
theorem IsPartition.remove (h : IsPartition X (u ++ p :: z :: q :: v)) :
    IsPartition X (u ++ p :: q :: v) := by
  refine ⟨?_, ?_, ?_, fun a ha => h.count a ?_⟩
  · have hc := h.chain
    rw [List.isChain_append] at hc ⊢
    simp only [List.isChain_cons_cons] at hc ⊢
    refine ⟨hc.1, ⟨⟨hc.2.1.1.1.trans hc.2.1.2.1.1, hc.2.1.1.2.trans hc.2.1.2.1.2⟩, hc.2.1.2.2⟩, ?_⟩
    simpa using hc.2.2
  · have := h.first; cases u <;> simpa using this
  · have := h.last; simpa using this
  · simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto

/-! ## Counts of optimal partitions -/

theorem bins_add_le (s : List Knot) (p : Knot)
    (hs : (p :: s).IsChain fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) :
    bins (p :: s) + p.2 ≤ ((p :: s).getLast (by simp)).2 := by
  induction s generalizing p with
  | nil => simp [bins]
  | cons q s ih =>
    rw [List.isChain_cons_cons] at hs
    have h := ih q hs.2
    have := hs.1.2
    rw [List.getLast_cons (by simp : q :: s ≠ []), bins]
    split_ifs <;> omega

theorem IsPartition.bins_le (h : IsPartition X s) : bins s ≤ n := by
  cases s with
  | nil => simp [bins]
  | cons p t =>
    have h1 : (p :: t).getLast (by simp) = (1, n) := by
      have := h.last; rw [List.getLast?_eq_some_getLast (by simp)] at this; simpa using this
    have := bins_add_le t p h.chain
    rw [h1] at this; simp only at this; omega

theorem bddAbove_bins (f : ℝ → ℝ) (X : Fin n → ℝ) :
    BddAbove {m | ∃ s, IsOptimal f X s ∧ bins s = m} :=
  ⟨n, by rintro _ ⟨s, hs, rfl⟩; exact hs.1.bins_le⟩

theorem IsOptimal.le_mMax (h : IsOptimal f X s) : bins s ≤ mMax f X :=
  le_csSup (bddAbove_bins f X) ⟨s, h, rfl⟩

theorem IsOptimal.mMin_le (h : IsOptimal f X s) : mMin f X ≤ bins s :=
  Nat.sInf_le ⟨s, h, rfl⟩

theorem IsOptimal.exists_mMax (h : IsOptimal f X s) : ∃ s, IsOptimal f X s ∧ bins s = mMax f X :=
  Nat.sSup_mem (s := {m | ∃ s, IsOptimal f X s ∧ bins s = m}) ⟨_, s, h, rfl⟩ (bddAbove_bins f X)

theorem IsOptimal.exists_mMin (h : IsOptimal f X s) : ∃ s, IsOptimal f X s ∧ bins s = mMin f X :=
  Nat.sInf_mem (s := {m | ∃ s, IsOptimal f X s ∧ bins s = m}) ⟨_, s, h, rfl⟩

/-- A partition that costs no more than an optimal one is optimal. -/
theorem IsOptimal.of_le (h : IsOptimal f X s) (hs : IsPartition X s')
    (hl : loss f n s' ≤ loss f n s) : IsOptimal f X s' :=
  ⟨hs, fun t ht => hl.trans (h.2 t ht)⟩

/-! ## The price of one cut -/

/-- **The split identity.** Cut the bin from `p` to `q` at `z`. With lengths `a`, `b`, heights
`H₁`, `H₂` and means `m₁`, `m₂` of `f` on the two parts, the loss falls by
`ab/(a+b) (H₁-H₂) (2(m₁-m₂) - (H₁-H₂))`. -/
theorem split_identity (hn : 0 < n) (h1 : p.1 < z.1) (h2 : z.1 < q.1)
    (hf : IntervalIntegrable f volume p.1 q.1) :
    binLoss f n p q - (binLoss f n p z + binLoss f n z q) =
      (z.1 - p.1) * (q.1 - z.1) / (q.1 - p.1) * ((height n p z - height n z q) *
        (2 * ((∫ x in p.1..z.1, f x) / (z.1 - p.1) - (∫ x in z.1..q.1, f x) / (q.1 - z.1)) -
          (height n p z - height n z q))) := by
  have hz : z.1 ∈ uIcc p.1 q.1 := by rw [uIcc_of_le (h1.trans h2).le]; exact ⟨h1.le, h2.le⟩
  have hs : ∫ x in p.1..q.1, f x = (∫ x in p.1..z.1, f x) + ∫ x in z.1..q.1, f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.mono_set (uIcc_subset_uIcc_left hz)) (hf.mono_set (uIcc_subset_uIcc_right hz))).symm
  have a0 : 0 < z.1 - p.1 := sub_pos.2 h1
  have b0 : 0 < q.1 - z.1 := sub_pos.2 h2
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have e1 : (z.2 : ℝ) - p.2 = n * (height n p z * (z.1 - p.1)) := by unfold height; field_simp
  have e2 : (q.2 : ℝ) - z.2 = n * (height n z q * (q.1 - z.1)) := by unfold height; field_simp
  have e3 : height n p q = (height n p z * (z.1 - p.1) + height n z q * (q.1 - z.1)) /
      ((z.1 - p.1) + (q.1 - z.1)) := by
    have : (q.2 : ℝ) - p.2 = ((q.2 : ℝ) - z.2) + (z.2 - p.2) := by ring
    have c0 : 0 < (z.1 - p.1) + (q.1 - z.1) := by positivity
    have c1 : q.1 - p.1 = (z.1 - p.1) + (q.1 - z.1) := by ring
    rw [height, this, e1, e2, c1]; field_simp; ring
  have e4 : q.1 - p.1 = (z.1 - p.1) + (q.1 - z.1) := by ring
  unfold binLoss
  rw [hs, e3, e4]
  generalize (∫ x in p.1..z.1, f x) = P
  generalize (∫ x in z.1..q.1, f x) = Q
  generalize height n p z = H at *
  generalize height n z q = K at *
  generalize z.1 - p.1 = a at *
  generalize q.1 - z.1 = b at *
  field_simp
  ring

/-- If both parts have equal height, the cut is free. -/
theorem free_cut (hn : 0 < n) (h1 : p.1 < z.1) (h2 : z.1 < q.1)
    (hf : IntervalIntegrable f volume p.1 q.1) (h : height n p z = height n z q) :
    binLoss f n p z + binLoss f n z q = binLoss f n p q := by
  have := split_identity (f := f) hn h1 h2 hf
  rw [h] at this; simp at this; linarith

end FreeCuts
