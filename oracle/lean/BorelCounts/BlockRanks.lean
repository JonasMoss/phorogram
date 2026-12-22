module

public import BorelCounts.BlockCompare
public import BorelCounts.ReturnDeviation
import Mathlib.Tactic

/-! Deterministic assembly. On a sample with regular blocks the ranks of any fit have
nearly the renewal frequency of each gap. All errors are charged to blocks on which the
fitted curve moves, or to blocks containing a knot. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount
variable {n b : ℕ} {z : Fin n → ℝ} {B : ℝ → ℝ} {S : Finset ℤ} {y : ℤ → ℝ} {z₀ φ : ℝ} {k : ℕ}

def obsIn (z : Fin n → ℝ) (a c : ℝ) : Finset (Fin n) := Finset.univ.filter fun i => z i ∈ Ioc a c

/-- Observations between successive lattice times of a block. -/
def latticeSteps (z : Fin n → ℝ) (z₀ φ : ℝ) (i : ℕ) : ℕ :=
  (obsIn z (latticeTime z₀ φ (i + 1)) (latticeTime z₀ φ (i + 1 + 1))).card

theorem countLe_add (z : Fin n → ℝ) {a c : ℝ} (h : a ≤ c) :
    countLe z c = countLe z a + (obsIn z a c).card := by
  classical
  unfold countLe obsIn
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_Ioc]
    constructor
    · intro hi
      rcases le_or_gt (z i) a with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', hi⟩
    · rintro (h' | h')
      · exact h'.trans h
      · exact h'.2
  · rw [Finset.disjoint_filter]
    intro i _ h₁ h₂
    exact h₂.1.not_ge h₁

theorem countLe_steps (z : Fin n → ℝ) (z₀ φ : ℝ) (a j : ℕ) :
    countLe z (latticeTime z₀ φ (a + 1 + j)) =
      countLe z (latticeTime z₀ φ (a + 1)) + count (latticeSteps z z₀ φ) a j := by
  induction j with
  | zero => simp [count]
  | succ j ih =>
    have h : latticeTime z₀ φ ((a + j : ℕ) + 1) ≤ latticeTime z₀ φ ((a + j : ℕ) + 1 + 1) := by
      unfold latticeTime; push_cast; linarith
    have h₁ := countLe_add z h
    have e₁ : ((a + j : ℕ) + 1 : ℤ) = a + 1 + j := by push_cast; ring
    have e₂ : ((a + j : ℕ) + 1 + 1 : ℤ) = a + 1 + (j + 1 : ℕ) := by push_cast; ring
    have hc : count (latticeSteps z z₀ φ) a (j + 1) =
        count (latticeSteps z z₀ φ) a j + latticeSteps z z₀ φ (a + j) := by
      simp [count, Finset.sum_range_succ]
    rw [hc, ← add_assoc, ← ih, ← e₂, h₁, e₁, latticeSteps, e₁]

/-- Successive hits of a level are successive returns. -/
theorem returns_of_hits (r₀ M : ℤ) (l : List ℤ) (a : ℤ) (hs : (a :: l).Pairwise (· < ·))
    (ha : r₀ + 1 ≤ a) (hh : ∀ r ∈ a :: l, (countLe z (latticeTime z₀ φ (r - r₀)) : ℤ) = r)
    (hM : ∀ r ∈ a :: l, r ≤ M)
    (hall : ∀ r, (countLe z (latticeTime z₀ φ (r - r₀)) : ℤ) = r → a ≤ r → r ≤ M → r ∈ a :: l) :
    ∃ ks : List ℕ, ReturnList (latticeSteps z z₀ φ) (a - r₀ - 1).toNat ks ∧
      ks.length = l.length ∧ ks.count k = gapCount k (a :: l) ∧ a + ks.sum ≤ M := by
  induction l generalizing a with
  | nil => exact ⟨[], trivial, rfl, by simp, by simpa using hM a (by simp)⟩
  | cons c l ih =>
    have hac : a < c := (List.pairwise_cons.mp hs).1 c (by simp)
    obtain ⟨ks, h₁, h₂, h₃, h₄⟩ := ih c (List.pairwise_cons.mp hs).2 (by omega)
      (fun r hr => hh r (List.mem_cons_of_mem _ hr)) (fun r hr => hM r (List.mem_cons_of_mem _ hr))
      (fun r hr hcr hrM => (List.mem_cons.mp (hall r hr (by omega) hrM)).resolve_left (by omega))
    have hcount (j : ℕ) : countLe z (latticeTime z₀ φ (a + j - r₀)) =
        countLe z (latticeTime z₀ φ (a - r₀)) +
          count (latticeSteps z z₀ φ) (a - r₀ - 1).toNat j := by
      have := countLe_steps z z₀ φ (a - r₀ - 1).toNat j
      rwa [show ((a - r₀ - 1).toNat : ℤ) + 1 + j = a + j - r₀ by omega,
        show ((a - r₀ - 1).toNat : ℤ) + 1 = a - r₀ by omega] at this
    have hha := hh a (by simp)
    have hhc := hh c (by simp)
    refine ⟨(c - a).toNat :: ks, ⟨⟨by omega, ?_, fun j hj hjc hbad => ?_⟩, ?_⟩, by simp [h₂], ?_, ?_⟩
    · have := hcount (c - a).toNat
      rw [show a + ((c - a).toNat : ℤ) - r₀ = c - r₀ by omega] at this
      omega
    · have hj' := hcount j
      have hmem := hall (a + j) (by omega) (by omega)
        (by have := hM c (by simp); omega)
      rcases List.mem_cons.mp hmem with h | h
      · omega
      rcases List.mem_cons.mp h with h | h
      · omega
      · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 _ h
        omega
    · rwa [show (a - r₀ - 1).toNat + (c - a).toNat = (c - r₀ - 1).toNat by omega]
    · rw [List.count_cons, gapCount_cons, h₃, add_comm]
      congr 1
      by_cases h : (c - a).toNat = k
      · rw [ite_eq_left (by simpa using h), ite_eq_left (by omega)]
      · rw [ite_eq_right (by simpa using h), ite_eq_right (by omega)]
    · rw [List.sum_cons, Nat.cast_add]; omega

/-- Renewal frequency on one lattice level. -/
theorem hits_deviation {r₀ : ℤ} {η s : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ s) (hk : 1 ≤ k)
    (hdev : ¬ DevEvent k (b - 1) η s (latticeSteps z z₀ φ)) :
    |(setGaps k (hits z b z₀ φ r₀) : ℝ) - borelMass k * (hits z b z₀ φ r₀).card| ≤
      η * (hits z b z₀ φ r₀).card + s + 1 := by
  have hp0 := borelMass_nonneg k
  have hp1 : borelMass k ≤ 1 :=
    (Finset.single_le_sum (f := borelMass) (fun j _ => borelMass_nonneg j)
      (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).trans (borel_partial_le k)
  set H := hits z b z₀ φ r₀ with hH
  have hlen := Finset.length_sort (s := H) (· ≤ ·)
  have hsort : (H.sort (· ≤ ·)).Pairwise (· < ·) := Finset.sortedLT_sort H |>.pairwise
  have hmem (r : ℤ) : r ∈ H.sort (· ≤ ·) ↔ r ∈ H := Finset.mem_sort _
  unfold setGaps
  rw [← hlen]
  cases hl : H.sort (· ≤ ·) with
  | nil => simp; linarith
  | cons a l =>
    rw [hl] at hsort hmem
    have hHr {r : ℤ} (hr : r ∈ a :: l) : r₀ + 1 ≤ r ∧ r ≤ r₀ + b ∧
        (countLe z (latticeTime z₀ φ (r - r₀)) : ℤ) = r := by
      have := Finset.mem_filter.mp ((hmem r).mp hr)
      exact ⟨(Finset.mem_Icc.mp this.1).1, (Finset.mem_Icc.mp this.1).2, this.2⟩
    have ha := hHr (List.mem_cons_self)
    obtain ⟨ks, h₁, h₂, h₃, h₄⟩ := returns_of_hits (k := k) r₀ (r₀ + b) l a hsort ha.1
      (fun r hr => (hHr hr).2.2) (fun r hr => (hHr hr).2.1)
      (fun r hr har hrb => (hmem r).mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hrb⟩, hr⟩))
    have hpos := returnList_pos h₁
    have hls : ks.length ≤ ks.sum := by
      have : ks.length • 1 ≤ ks.sum := List.length_nsmul_le_sum ks 1 hpos
      simpa using this
    have hnot := not_le.mp
      fun h' => hdev ⟨(a - r₀ - 1).toNat, by omega, ks, by omega, by omega, h₁, h'⟩
    rw [h₃, h₂] at hnot
    rw [List.length_cons]
    push_cast
    have hnot' := abs_le.mp (sub_lt_iff_lt_add.mp hnot).le
    have hl0 : (0 : ℝ) ≤ l.length := by positivity
    rw [abs_le]
    constructor <;> nlinarith [hnot'.1, hnot'.2]

/-- Regular observation counts, at every block of length `b` and every lattice phase. -/
structure GoodCounts (z : Fin n → ℝ) (b k : ℕ) (η s : ℝ) : Prop where
  pos : ∀ i, 0 < z i
  mass : ∀ j ≤ n / b, ((obsIn z (j * b) (j * b + b)).card : ℝ) ≤ 3 * b
  close : ∀ j < n / b, ∀ p < b, ((closeObs z b (j * b) (p / b) (3 * (1 / b))).card : ℝ) ≤ s
  dev : ∀ j < n / b, ∀ p < b, ¬ DevEvent k (b - 1) η s (latticeSteps z (j * b) (p / b))

/-- The fitted curve moves on block `j`. -/
def Moves (B : ℝ → ℝ) (b j : ℕ) : Prop :=
  ∃ t ∈ Icc (j * b : ℝ) (j * b + b), ∃ t' ∈ Icc (j * b : ℝ) (j * b + b),
    1 / (b : ℝ) < |(B t - t) - (B t' - t')|

/-- Block `j` contains a knot rank. -/
def Holds (S : Finset ℤ) (y : ℤ → ℝ) (b j : ℕ) : Prop :=
  ∃ r ∈ S, y r ∈ Ioc (j * b : ℝ) (j * b + b)

theorem trivial_deviation (hk : 1 ≤ k) (A : Finset ℤ) :
    |(setGaps k A : ℝ) - borelMass k * A.card| ≤ A.card := by
  have hp0 := borelMass_nonneg k
  have hp1 : borelMass k ≤ 1 :=
    (Finset.single_le_sum (f := borelMass) (fun j _ => borelMass_nonneg j)
      (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).trans (borel_partial_le k)
  have h : (setGaps k A : ℝ) ≤ A.card := by
    exact_mod_cast (setGaps_le_card A).trans (Nat.sub_le _ _)
  have h0 : (0 : ℝ) ≤ setGaps k A := by positivity
  have hc : (0 : ℝ) ≤ A.card := by positivity
  rw [abs_le]
  constructor <;> nlinarith

theorem quiet_block (h : FitData z B S y) {η s : ℝ} (hg : GoodCounts z b k η s) (hk : 1 ≤ k)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hs : 2 ≤ s) (hb : 7 ≤ b) {j : ℕ} (hj : j < n / b)
    (hq : ¬ Moves B b j) :
    |(setGaps k (S.filter fun r => y r ∈ Ioc (j * b : ℝ) (j * b + b)) : ℝ) - borelMass k *
      (S.filter fun r => y r ∈ Ioc (j * b : ℝ) (j * b + b)).card| ≤
      η * (S.filter fun r => y r ∈ Ioc (j * b : ℝ) (j * b + b)).card + 10 * s := by
  have hb0 : (0 : ℝ) < b := by positivity
  have hb7 : (7 : ℝ) ≤ b := by exact_mod_cast hb
  set d : ℝ := 1 / b
  have hd : 0 < d := by positivity
  have hd6 : 6 * d < 1 := by
    rw [mul_one_div, div_lt_one hb0]; linarith
  set z₀ : ℝ := j * b
  have hz0 : 0 ≤ z₀ := by positivity
  have hend : z₀ + b ≤ n := by
    have : (j + 1) * b ≤ n := (Nat.mul_le_mul_right b hj).trans (Nat.div_mul_le_self n b)
    have : ((j : ℝ) + 1) * b ≤ n := by exact_mod_cast this
    simp only [z₀]; linarith
  unfold Moves at hq
  push Not at hq
  -- the lattice level just below the value at the left end
  let c : ℝ := B z₀
  let r₀ : ℤ := ⌊c⌋
  let p : ℕ := ⌊Int.fract c * b⌋₊
  have hf0 := Int.fract_nonneg c
  have hf1 := Int.fract_lt_one c
  have hp : p < b := by
    rw [Nat.floor_lt (by positivity)]
    nlinarith
  have hp₁ : (p : ℝ) / b ≤ Int.fract c := by
    rw [div_le_iff₀ hb0]; exact Nat.floor_le (by positivity)
  have hp₂ : Int.fract c - d ≤ (p : ℝ) / b := by
    have := (Nat.lt_floor_add_one (Int.fract c * b)).le
    rw [le_div_iff₀ hb0, sub_mul, one_div_mul_cancel hb0.ne']
    simp only [p]; linarith
  have hc : (r₀ : ℝ) + Int.fract c = c := Int.floor_add_fract c
  have hlev : ∀ t ∈ Ioc z₀ (z₀ + b), |B t - t - (r₀ + (p : ℝ) / b - z₀)| ≤ 2 * d := by
    intro t ht
    have := abs_le.mp (hq t ⟨ht.1.le, ht.2⟩ z₀ ⟨le_rfl, by linarith⟩)
    rw [abs_le]
    change -d ≤ B t - t - (c - z₀) ∧ B t - t - (c - z₀) ≤ d at this
    constructor <;> linarith [this.1, this.2]
  have hcmp := h.block_compare (φ := (p : ℝ) / b) ⟨by positivity, hp₁.trans_lt hf1⟩ hd hd6 hz0
    hend hlev
  have hclose := hg.close j hj p hp
  have hdev := hits_deviation (r₀ := r₀) hη (by linarith) hk (hg.dev j hj p hp)
  set A := S.filter fun r => y r ∈ Ioc z₀ (z₀ + b)
  set H := hits z b z₀ ((p : ℝ) / b) r₀
  have hD : ((symmDiff A H).card : ℝ) ≤ s + 2 := by
    have : ((symmDiff A H).card : ℝ) ≤ (closeObs z b z₀ (p / b) (3 * d)).card + 2 := by
      exact_mod_cast hcmp
    linarith
  have hgap : |(setGaps k A : ℝ) - setGaps k H| ≤ 2 * (symmDiff A H).card := by
    exact_mod_cast setGaps_dist (k := k) A H
  have hcard₁ : (A.card : ℝ) ≤ H.card + (symmDiff A H).card := by
    have : A ⊆ H ∪ symmDiff A H := fun a ha => by
      by_cases h' : a ∈ H
      · exact Finset.mem_union_left _ h'
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨ha, h'⟩))
    exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have hcard₂ : (H.card : ℝ) ≤ A.card + (symmDiff A H).card := by
    have : H ⊆ A ∪ symmDiff A H := fun a ha => by
      by_cases h' : a ∈ A
      · exact Finset.mem_union_left _ h'
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inr ⟨ha, h'⟩))
    exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have hp0 := borelMass_nonneg k
  have hp1 : borelMass k ≤ 1 :=
    (Finset.single_le_sum (f := borelMass) (fun j _ => borelMass_nonneg j)
      (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).trans (borel_partial_le k)
  have g := abs_le.mp hgap
  have e := abs_le.mp hdev
  have hD0 : (0 : ℝ) ≤ (symmDiff A H).card := by positivity
  have m₁ := mul_le_mul_of_nonneg_left hcard₁ hp0
  have m₂ := mul_le_mul_of_nonneg_left hcard₂ hp0
  have m₃ := mul_le_mul_of_nonneg_left hcard₂ hη
  have m₄ := mul_le_mul_of_nonneg_right hp1 hD0
  have m₅ := mul_le_mul_of_nonneg_right hη1 hD0
  rw [abs_le]
  constructor <;> linarith [g.1, g.2, e.1, e.2]

open Classical in
/-- **Deviation of the rank gaps for one fit.** -/
theorem rank_deviation (h : FitData z B S y) {η s : ℝ} (hg : GoodCounts z b k η s) (hk : 1 ≤ k)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hs : 2 ≤ s) (hb : 7 ≤ b) :
    |(setGaps k S : ℝ) - borelMass k * S.card| ≤ η * S.card + (3 * b + 4) +
      (3 * b + 2) * ((Finset.range (n / b)).filter (Moves B b)).card +
      11 * s * ((Finset.range (n / b)).filter
        fun j => ¬ Moves B b j ∧ Holds S y b j).card := by
  have hb0 : (0 : ℝ) < b := by positivity
  let φ : ℤ → ℕ := fun r => ⌈y r / b⌉₊
  let J := n / b
  have hφ : ∀ a ∈ S, ∀ c ∈ S, a ≤ c → φ a ≤ φ c := fun a ha c hc hac =>
    Nat.ceil_mono (div_le_div_of_nonneg_right (h.order ha hc hac) hb0.le)
  have hJn : (n : ℝ) < (J + 1) * b := by
    have := Nat.lt_div_mul_add (a := n) (b := b) (by omega)
    have : n < (J + 1) * b := by simp only [J]; linarith
    exact_mod_cast this
  have hφJ : ∀ r ∈ S, φ r < J + 2 := by
    intro r hr
    have : y r / b ≤ (J + 1 : ℕ) := by
      rw [div_le_iff₀ hb0]; push_cast; linarith [(h.range r hr).2]
    exact Nat.lt_succ_of_le (Nat.ceil_le.mpr this)
  have hfull : S.filter (φ · < J + 2) = S := Finset.filter_true_of_mem hφJ
  have hcl := setGaps_classes (k := k) S φ hφ (J + 2)
  rw [hfull] at hcl
  let A : ℕ → Finset ℤ := fun q => S.filter (φ · = q)
  have hA0 : A 0 ⊆ {0} := by
    intro r hr
    obtain ⟨hrS, hr0⟩ := Finset.mem_filter.mp hr
    have hy0 : y r = 0 := by
      have h₁ : y r / b ≤ 0 := Nat.ceil_eq_zero.mp hr0
      have h₂ := (h.range r hrS).1
      rw [div_le_iff₀ hb0, zero_mul] at h₁
      linarith
    have hz : countLe z 0 = 0 := by
      unfold countLe
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ => (hg.pos i).not_ge
    have h₁ := h.lower r hrS
    have h₂ := h.upper r hrS
    rw [hy0] at h₁ h₂
    rw [hz] at h₂
    rw [Finset.mem_singleton]; omega
  have hAj (j : ℕ) : A (j + 1) = S.filter fun r => y r ∈ Ioc (j * b : ℝ) (j * b + b) := by
    ext r
    simp only [A, φ, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel, lt_div_iff₀ hb0, div_le_iff₀ hb0, mem_Ioc]
    push_cast
    rw [add_mul, one_mul]
  have hsum : (S.card : ℝ) = ∑ q ∈ Finset.range (J + 2), ((A q).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := φ) (s := S) (t := Finset.range (J + 2))
      (fun r hr => by simpa using hφJ r hr)
    exact_mod_cast this
  have hmassj (j : ℕ) (hj : j ≤ J) : ((A (j + 1)).card : ℝ) ≤ 3 * b + 1 := by
    rw [hAj]
    have h₁ : ((S.filter fun r => y r ∈ Ioc (j * b : ℝ) (j * b + b)).card : ℝ) ≤
      (obsIn z (j * b) (j * b + b)).card + 1 := by exact_mod_cast h.block_card _ _
    linarith [hg.mass j hj]
  -- total charge of one class
  obtain ⟨cost, hcost⟩ : ∃ cost : ℕ → ℝ, cost = fun q =>
    |(setGaps k (A q) : ℝ) - borelMass k * (A q).card| + if (A q).Nonempty then 1 else 0 :=
    ⟨_, rfl⟩
  have h0 : cost 0 ≤ 2 := by
    have h₁ := trivial_deviation hk (A 0)
    have h₂ : ((A 0).card : ℝ) ≤ 1 := by exact_mod_cast Finset.card_le_card hA0
    simp only [hcost]
    split_ifs <;> linarith
  have hbig (j : ℕ) (hj : j ≤ J) : cost (j + 1) ≤ 3 * b + 2 := by
    have h₁ := trivial_deviation hk (A (j + 1))
    simp only [hcost]
    split_ifs <;> linarith [hmassj j hj]
  have hone (j : ℕ) (hj : j < J) : cost (j + 1) ≤ η * (A (j + 1)).card +
      (3 * b + 2) * (if Moves B b j then 1 else 0) +
      11 * s * (if ¬ Moves B b j ∧ Holds S y b j then 1 else 0) := by
    have hc : (0 : ℝ) ≤ η * (A (j + 1)).card := by positivity
    by_cases hm : Moves B b j
    · simp only [hm, ite_true, not_true_eq_false, false_and, ite_false]
      linarith [hbig j hj.le]
    by_cases hh : Holds S y b j
    · simp only [hm, hh, ite_false, not_false_eq_true, and_self, ite_true]
      have := quiet_block h hg hk hη hη1 hs hb hj hm
      rw [← hAj] at this
      simp only [hcost]
      split_ifs <;> linarith
    · have : A (j + 1) = ∅ := by
        rw [hAj, Finset.filter_eq_empty_iff]
        exact fun r hr hy => hh ⟨r, hr, hy⟩
      simp only [hcost, this, setGaps_empty, hm, hh]
      simp
  have htotal : |(setGaps k S : ℝ) - borelMass k * S.card| ≤
      ∑ q ∈ Finset.range (J + 2), cost q := by
    have h₁ : (∑ q ∈ Finset.range (J + 2), (setGaps k (A q) : ℝ)) ≤ setGaps k S := by
      exact_mod_cast hcl.1
    have h₂ : (setGaps k S : ℝ) ≤ ∑ q ∈ Finset.range (J + 2), (setGaps k (A q) : ℝ) +
        ∑ q ∈ Finset.range (J + 2), if (A q).Nonempty then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]; exact_mod_cast hcl.2
    have h₃ := Finset.abs_sum_le_sum_abs
      (fun q => (setGaps k (A q) : ℝ) - borelMass k * (A q).card) (Finset.range (J + 2))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hsum] at h₃
    simp only [hcost]
    rw [Finset.sum_add_distrib]
    have h₄ : (0 : ℝ) ≤ ∑ q ∈ Finset.range (J + 2), if (A q).Nonempty then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun q _ => by split_ifs <;> norm_num
    have := abs_le.mp h₃
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  refine htotal.trans ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h₁ := Finset.sum_le_sum fun j (hj : j ∈ Finset.range J) => hone j (Finset.mem_range.mp hj)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole] at h₁
  have h₂ : ∑ j ∈ Finset.range J, ((A (j + 1)).card : ℝ) ≤ S.card := by
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ']
    have : (0 : ℝ) ≤ (A 0).card := by positivity
    have : (0 : ℝ) ≤ (A (J + 1)).card := by positivity
    linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ hη
  have h₄ := hbig J le_rfl
  linarith

end OracleCount
