module

public import SharpCount.Basic

/-! # Partitions of a mesh

A partition is a finite set of knots in ℕ. For a mesh cell x, `lo π x` and `hi π x` are the ends of
its bin. A cost or a tube mass is given by its value `G i j x` on cell x of the bin from i to j.
`tot G π p q` is the sum over the cells from p to q. `best G p q` is the least total over all
partitions with knots p and q. All local statements are statements about sums over cells, so no
partition has to be cut or joined. -/

open Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

/-- Last knot at or before x. -/
def lo (π : Finset ℕ) (x : ℕ) : ℕ := Nat.findGreatest (· ∈ π) x

/-- First knot after x. -/
def hi (π : Finset ℕ) (x : ℕ) : ℕ := sInf {k | k ∈ π ∧ x < k}

/-- Value of a single bin. -/
def stepOf (G : ℕ → ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := ∑ x ∈ Finset.Ico i j, G i j x

/-- Total over the cells p, …, q-1. -/
def tot (G : ℕ → ℕ → ℕ → ℝ) (π : Finset ℕ) (p q : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ico p q, G (lo π x) (hi π x) x

/-- Least total over partitions with knots p and q. -/
def best (G : ℕ → ℕ → ℕ → ℝ) (p q : ℕ) : ℝ := opt (fun i j => stepOf G (p+i) (p+j)) (q-p)

section
variable {G : ℕ → ℕ → ℕ → ℝ} {π : Finset ℕ} {p q s e x k : ℕ}

theorem lo_le (π : Finset ℕ) (x : ℕ) : lo π x ≤ x := Nat.findGreatest_le x

theorem lo_mem (hp : p ∈ π) (h : p ≤ x) : lo π x ∈ π :=
  Nat.findGreatest_spec (P := (· ∈ π)) h hp

theorem le_lo (hk : k ∈ π) (h : k ≤ x) : k ≤ lo π x := Nat.le_findGreatest h hk

theorem hi_spec (hq : q ∈ π) (h : x < q) : hi π x ∈ π ∧ x < hi π x :=
  Nat.sInf_mem (s := {k | k ∈ π ∧ x < k}) ⟨q, hq, h⟩

theorem hi_mem (hq : q ∈ π) (h : x < q) : hi π x ∈ π := (hi_spec hq h).1

theorem lt_hi (hq : q ∈ π) (h : x < q) : x < hi π x := (hi_spec hq h).2

theorem hi_le (hk : k ∈ π) (h : x < k) : hi π x ≤ k := Nat.sInf_le ⟨hk, h⟩

/-- No knot lies strictly inside a bin. -/
theorem no_knot (hk : k ∈ π) (h1 : lo π x < k) (h2 : k < hi π x) : False := by
  rcases le_or_gt k x with h | h
  · exact absurd (le_lo hk h) (not_le.2 h1)
  · exact absurd (hi_le hk h) (not_le.2 h2)

theorem lo_eq (hs : s ∈ π) (h1 : s ≤ x) (h2 : x < e) (h : ∀ k ∈ π, s < k → e ≤ k) :
    lo π x = s := by
  refine le_antisymm ?_ (le_lo hs h1)
  by_contra hc
  have := h _ (lo_mem hs h1) (not_le.1 hc)
  have := lo_le π x
  omega

theorem hi_eq (he : e ∈ π) (h1 : s ≤ x) (h2 : x < e) (h : ∀ k ∈ π, s < k → e ≤ k) :
    hi π x = e :=
  le_antisymm (hi_le he h2) (h _ (hi_mem he h2) (h1.trans_lt (lt_hi he h2)))

/-- Cells with no knot between them lie in one bin. -/
theorem same_bin {y : ℕ} (hx : x ≤ y) (h : ∀ k ∈ π, x < k → y < k) :
    lo π y = lo π x ∧ hi π y = hi π x := by
  constructor
  · unfold lo
    induction y, hx using Nat.le_induction with
    | base => rfl
    | succ y hy ih =>
      rw [Nat.findGreatest_of_not fun hk => (h _ hk (by omega)).false]
      exact ih fun k hk hx => (Nat.lt_succ_self y).trans (h k hk hx)
  · unfold hi
    congr 1
    ext k
    exact ⟨fun hk => ⟨hk.1, hx.trans_lt hk.2⟩, fun hk => ⟨hk.1, h k hk.1 hk.2⟩⟩

theorem tot_add (G : ℕ → ℕ → ℕ → ℝ) (π : Finset ℕ) {p r q : ℕ} (h1 : p ≤ r) (h2 : r ≤ q) :
    tot G π p q = tot G π p r + tot G π r q := (Finset.sum_Ico_consecutive _ h1 h2).symm

theorem tot_self (G : ℕ → ℕ → ℕ → ℝ) (π : Finset ℕ) (p : ℕ) : tot G π p p = 0 := by simp [tot]

theorem tot_bin (hs : s ∈ π) (he : e ∈ π) (h : ∀ k ∈ π, s < k → e ≤ k) :
    tot G π s e = stepOf G s e := by
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_Ico] at hx
  rw [lo_eq hs hx.1 hx.2 h, hi_eq he hx.1 hx.2 h]

/-- The bin of cell x. -/
theorem tot_at (hp : p ∈ π) (hq : q ∈ π) (h1 : p ≤ x) (h2 : x < q) :
    tot G π (lo π x) (hi π x) = stepOf G (lo π x) (hi π x) :=
  tot_bin (lo_mem hp h1) (hi_mem hq h2) fun _ hk h => not_lt.1 fun h' => no_knot hk h h'

/-- Induction over the bins. -/
theorem chain_induct {P : ℕ → Prop} (hp : p ∈ π) (h0 : P p)
    (hs : ∀ s e, s ∈ π → e ∈ π → p ≤ s → s < e → (∀ k ∈ π, s < k → e ≤ k) → P s → P e) :
    ∀ q ∈ π, p ≤ q → P q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq h
    rcases h.eq_or_lt with rfl | h
    · exact h0
    · have h1 : p ≤ q-1 := by omega
      have h2 := lo_mem hp h1
      have h3 := lo_le π (q-1)
      have h4 : p ≤ lo π (q-1) := le_lo hp h1
      refine hs _ q h2 hq h4 (by omega) (fun k hk h5 => ?_) (ih _ (by omega) h2 h4)
      by_contra h6
      exact absurd (le_lo hk (show k ≤ q-1 by omega)) (not_le.2 h5)

/-! ### The least total -/

theorem best_self (G : ℕ → ℕ → ℕ → ℝ) (p : ℕ) : best G p p = 0 := by
  rw [best, Nat.sub_self, opt_zero]

theorem best_add (G : ℕ → ℕ → ℕ → ℝ) {p r q : ℕ} (h1 : p ≤ r) (h2 : r ≤ q) :
    best G p q ≤ best G p r + best G r q := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2
  have h := opt_add (fun i j => stepOf G (p+i) (p+j)) a b
  have h1 : p + (a+b) - (p+a) = b := by omega
  simpa only [best, add_assoc, Nat.add_sub_cancel_left, h1] using h

theorem best_le_step (G : ℕ → ℕ → ℕ → ℝ) (h : p < q) : best G p q ≤ stepOf G p q := by
  have h1 := opt_le (fun i j => stepOf G (p+i) (p+j)) (Nat.sub_pos_of_lt h)
  rw [opt_zero, zero_add, add_zero, Nat.add_sub_cancel' h.le] at h1
  exact h1

/-- The least total is a lower bound. -/
theorem best_le_tot (hp : p ∈ π) (hq : q ∈ π) (h : p ≤ q) : best G p q ≤ tot G π p q := by
  refine chain_induct (P := fun q => best G p q ≤ tot G π p q) hp
    (by rw [best_self, tot_self]) (fun s e hs he h1 h2 h3 ih => ?_) q hq h
  rw [tot_add G π h1 h2.le, tot_bin hs he h3]
  exact (best_add G h1 h2.le).trans (add_le_add ih (best_le_step G h2))

/-- Only the knots between p and q matter. -/
theorem tot_congr {π' : Finset ℕ} (hp : p ∈ π) (hq : q ∈ π)
    (h : ∀ k, p ≤ k → k ≤ q → (k ∈ π ↔ k ∈ π')) (hpq : p ≤ q) : tot G π p q = tot G π' p q := by
  have hp' := (h p le_rfl hpq).1 hp
  have hq' := (h q hpq le_rfl).1 hq
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_Ico] at hx
  have h1 := lo_le π x
  have h2 := le_lo hp hx.1
  have h3 := hi_le hq hx.2
  have h4 := lt_hi hq hx.2
  have h5 : ∀ k ∈ π', lo π x < k → hi π x ≤ k := fun k hk h6 => by
    by_contra h7
    exact no_knot ((h k (by omega) (by omega)).2 hk) h6 (not_le.1 h7)
  rw [lo_eq ((h _ h2 (by omega)).1 (lo_mem hp hx.1)) h1 h4 h5,
    hi_eq ((h _ (by omega) h3).1 (hi_mem hq hx.2)) h1 h4 h5]

/-- The least total is attained. -/
theorem exists_best (G : ℕ → ℕ → ℕ → ℝ) (h : p ≤ q) :
    ∃ π : Finset ℕ, p ∈ π ∧ q ∈ π ∧ tot G π p q = best G p q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases h.eq_or_lt with rfl | h
    · exact ⟨{p}, by simp, by simp, by rw [tot_self, best_self]⟩
    · obtain ⟨i, hi, he⟩ := opt_eq (fun i j => stepOf G (p+i) (p+j)) (Nat.sub_pos_of_lt h)
      obtain ⟨π, h1, h2, h3⟩ := ih (p+i) (by omega) (by omega)
      have h4 : best G p (p+i) = opt (fun i j => stepOf G (p+i) (p+j)) i := by
        rw [best, Nat.add_sub_cancel_left]
      have h5 : p + (q-p) = q := by omega
      have m1 : p ∈ insert q (π.filter (· ≤ p+i)) := by simp [h1]
      have m2 : p+i ∈ insert q (π.filter (· ≤ p+i)) := by simp [h2]
      refine ⟨insert q (π.filter (· ≤ p+i)), m1, by simp, ?_⟩
      rw [tot_add G _ (show p ≤ p+i by omega) (show p+i ≤ q by omega),
        tot_bin m2 (by simp) fun k hk h6 => ?_, best, he, h5, ← h4, ← h3]
      · congr 1
        refine tot_congr m1 m2 (fun k _ h7 => ?_) (by omega)
        simp only [Finset.mem_insert, Finset.mem_filter]
        exact ⟨fun h => by rcases h with rfl | h; · omega
                           · exact h.1, fun h => .inr ⟨h, h7⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_filter] at hk
        omega

/-- A nearly optimal partition is nearly optimal between any two of its knots. -/
theorem local_excess {z : ℝ} (hp : p ∈ π) (hq : q ∈ π) (hs : s ∈ π) (he : e ∈ π) (h1 : p ≤ s)
    (h2 : s ≤ e) (h3 : e ≤ q) (h : tot G π p q ≤ best G p q + z) :
    tot G π s e ≤ best G s e + z := by
  have a1 := tot_add G π h1 (h2.trans h3)
  have a2 := tot_add G π h2 h3
  have b1 := best_add G h1 (h2.trans h3)
  have b2 := best_add G h2 h3
  have c1 := best_le_tot (G := G) hp hs h1
  have c2 := best_le_tot (G := G) he hq h3
  linarith

theorem stepOf_add (G F : ℕ → ℕ → ℕ → ℝ) (η : ℝ) (i j : ℕ) :
    stepOf (fun i j x => G i j x + η * F i j x) i j = stepOf G i j + η * stepOf F i j := by
  simp only [stepOf, Finset.sum_add_distrib, Finset.mul_sum]

theorem tot_tilt (G F : ℕ → ℕ → ℕ → ℝ) (η : ℝ) (π : Finset ℕ) (p q : ℕ) :
    tot (fun i j x => G i j x + η * F i j x) π p q = tot G π p q + η * tot F π p q := by
  simp only [tot, Finset.sum_add_distrib, Finset.mul_sum]

/-- Bins with p ≤ i < j ≤ q are all that `best` uses. -/
theorem best_mono {F : ℕ → ℕ → ℕ → ℝ} (hpq : p ≤ q)
    (h : ∀ i j, p ≤ i → i < j → j ≤ q → stepOf G i j ≤ stepOf F i j) :
    best G p q ≤ best F p q :=
  opt_mono fun i j h1 h2 => h _ _ (by omega) (by omega) (by omega)

theorem best_zero (G : ℕ → ℕ → ℕ → ℝ) (m : ℕ) : best G 0 m = opt (stepOf G) m := by
  simp only [best, zero_add, Nat.sub_zero]

end

/-! ### Second differences in the tilt, (4.2) and (4.3) -/

/-- Twice the optimum minus the two tilted optima. -/
def gapOf (G F : ℕ → ℕ → ℕ → ℝ) (η : ℝ) (p q : ℕ) : ℝ :=
  2 * best G p q - best (fun i j x => G i j x + η * F i j x) p q -
    best (fun i j x => G i j x + (-η) * F i j x) p q

section
variable {G F : ℕ → ℕ → ℕ → ℝ} {η : ℝ} {p q : ℕ}

/-- (4.2) in one line: a tilted optimum is below the tilted value of every partition. -/
theorem best_tilt_le {π : Finset ℕ} (hp : p ∈ π) (hq : q ∈ π) (h : p ≤ q) :
    best (fun i j x => G i j x + η * F i j x) p q ≤ tot G π p q + η * tot F π p q := by
  rw [← tot_tilt]; exact best_le_tot hp hq h

/-- (4.3): the second difference in terms of two partitions. -/
theorem gapOf_eq (G F : ℕ → ℕ → ℕ → ℝ) (η : ℝ) (h : p ≤ q) : ∃ π π' : Finset ℕ,
    p ∈ π ∧ q ∈ π ∧ p ∈ π' ∧ q ∈ π' ∧ gapOf G F η p q =
      η * (tot F π p q - tot F π' p q) - (tot G π p q - best G p q) -
        (tot G π' p q - best G p q) := by
  obtain ⟨π', h1, h2, h3⟩ := exists_best (fun i j x => G i j x + η * F i j x) h
  obtain ⟨π, h4, h5, h6⟩ := exists_best (fun i j x => G i j x + (-η) * F i j x) h
  refine ⟨π, π', h4, h5, h1, h2, ?_⟩
  rw [gapOf, ← h3, ← h6, tot_tilt, tot_tilt]
  ring

theorem gapOf_nonneg (h : p ≤ q) : 0 ≤ gapOf G F η p q := by
  obtain ⟨π, hp, hq, h1⟩ := exists_best G h
  have h2 := best_tilt_le (G := G) (F := F) (η := η) hp hq h
  have h3 := best_tilt_le (G := G) (F := F) (η := -η) hp hq h
  rw [gapOf, ← h1]; linarith

end

end OracleCount.SharpCount.Mesh
