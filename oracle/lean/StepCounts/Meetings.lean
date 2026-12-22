module

public import StepCounts.Abel
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Drop n labels into n cells. Time j is a meeting if the first j cells
contain exactly j labels. Splitting at the r-th meeting and Abel's identity give
the exact number of assignments with r meetings. -/

open Finset
@[expose] public section
namespace OracleCount
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Assignments of the labels to cells 0,...,n-1. -/
def cells (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ => range n

def below (c : ι → ℕ) (j : ℕ) : ℕ := #{i | c i < j}

/-- Positive times j ≤ k with exactly j labels in the first j cells. -/
def meetTimes (c : ι → ℕ) (k : ℕ) : Finset ℕ := {j ∈ Icc 1 k | below c j = j}

omit [DecidableEq ι] in
theorem mem_meetTimes {c : ι → ℕ} {j k : ℕ} :
    j ∈ meetTimes c k ↔ (1 ≤ j ∧ j ≤ k) ∧ below c j = j := by simp [meetTimes]

theorem mem_cells {c : ι → ℕ} {n : ℕ} : c ∈ cells ι n ↔ ∀ i, c i < n := by simp [cells]

theorem card_cells (n : ℕ) : #(cells ι n) = n ^ Fintype.card ι := by simp [cells]

/-- Number of assignments with exactly r meetings. -/
def exactly (ι : Type*) [Fintype ι] [DecidableEq ι] (n r : ℕ) : ℕ :=
  #{c ∈ cells ι n | #(meetTimes c n) = r}

def atLeast (ι : Type*) [Fintype ι] [DecidableEq ι] (n r : ℕ) : ℕ :=
  #{c ∈ cells ι n | r ≤ #(meetTimes c n)}

omit [DecidableEq ι] [DecidableEq κ] in
theorem below_comp (e : ι ≃ κ) (c : κ → ℕ) (j : ℕ) : below (c ∘ e) j = below c j := by
  unfold below
  exact card_bij' (fun i _ => e i) (fun i _ => e.symm i) (by simp) (by simp) (by simp) (by simp)

omit [DecidableEq ι] [DecidableEq κ] in
theorem meetTimes_comp (e : ι ≃ κ) (c : κ → ℕ) (k : ℕ) : meetTimes (c ∘ e) k = meetTimes c k := by
  ext j; simp only [mem_meetTimes, below_comp]

theorem exactly_congr (e : ι ≃ κ) (n r : ℕ) : exactly ι n r = exactly κ n r := by
  unfold exactly
  refine card_bij' (fun c _ => c ∘ e.symm) (fun c _ => c ∘ e) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter, mem_cells, meetTimes_comp] at hc ⊢
    exact ⟨fun i => hc.1 _, hc.2⟩
  · intro c hc
    simp only [mem_filter, mem_cells, meetTimes_comp] at hc ⊢
    exact ⟨fun i => hc.1 _, hc.2⟩
  · intro c _; ext i; simp
  · intro c _; ext i; simp

theorem exactly_eq_sub (n r : ℕ) : exactly ι n r + atLeast ι n (r + 1) = atLeast ι n r := by
  unfold exactly atLeast
  rw [← card_union_of_disjoint]
  · congr 1; ext c; simp only [mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact ⟨h.1, by omega⟩
    · rintro ⟨h, h'⟩
      rcases h'.eq_or_lt with h' | h'
      · exact Or.inl ⟨h, h'.symm⟩
      · exact Or.inr ⟨h, h'⟩
  · rw [disjoint_left]; intro c h₁ h₂
    have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2; omega

/-- Glue an assignment of s to k cells and one of the rest to m further cells. -/
def glue (s : Finset ι) (k : ℕ) (d : s → ℕ) (e : {i // i ∉ s} → ℕ) (i : ι) : ℕ :=
  if h : i ∈ s then d ⟨i, h⟩ else k + e ⟨i, h⟩

theorem below_glue (s : Finset ι) {k j : ℕ} (hj : j ≤ k) (d : s → ℕ) (e : {i // i ∉ s} → ℕ) :
    below (glue s k d e) j = below d j := by
  unfold below
  symm
  refine card_bij (fun i _ => (i : ι)) ?_ ?_ ?_
  · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
    simpa [glue, i.2] using hi
  · intro a _ b _ h; exact Subtype.ext h
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    unfold glue at hi
    split_ifs at hi with h
    · exact ⟨⟨i, h⟩, by simpa using hi, rfl⟩
    · omega

theorem meetTimes_glue (s : Finset ι) {k : ℕ} (d : s → ℕ) (e : {i // i ∉ s} → ℕ) :
    meetTimes (glue s k d e) k = meetTimes d k := by
  ext j; simp only [mem_meetTimes]
  constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨h, ?_⟩
  · rwa [below_glue s h.2] at h'
  · rwa [below_glue s h.2]

/-- Fix which labels lie in the first k cells, and count. -/
theorem fiber_card (s : Finset ι) {n k r : ℕ} (hk : k ≤ n) :
    #{c ∈ cells ι n | ({i | c i < k} : Finset ι) = s ∧ #(meetTimes c k) = r} =
      exactly s k r * (n - k) ^ (Fintype.card ι - #s) := by
  have hc : (n - k) ^ (Fintype.card ι - #s) = #(cells {i // i ∉ s} (n - k)) := by
    rw [card_cells]; congr 1
    rw [Fintype.card_subtype_compl]; simp
  rw [hc, exactly, ← card_product]
  symm
  refine card_bij' (fun p _ => glue s k p.1 p.2)
    (fun c _ => (fun i => c i, fun i => c i - k)) ?_ ?_ ?_ ?_
  · rintro ⟨d, e⟩ hp
    simp only [mem_product, mem_filter, mem_cells] at hp ⊢
    obtain ⟨⟨hd, hr⟩, he⟩ := hp
    refine ⟨fun i => ?_, ?_, by rw [meetTimes_glue]; exact hr⟩
    · unfold glue; split_ifs with h
      · exact (hd _).trans_le hk
      · have := he ⟨i, h⟩; omega
    · ext i; simp only [mem_filter, mem_univ, true_and]
      unfold glue
      split_ifs with h
      · simpa [h] using hd ⟨i, h⟩
      · simp [h]
  · intro c hc
    simp only [mem_product, mem_filter, mem_cells] at hc ⊢
    obtain ⟨hn, hs, hr⟩ := hc
    have hs' (i : ι) : c i < k ↔ i ∈ s := by rw [← hs]; simp
    have hg : glue s k (fun i : s => c i) (fun i : {i // i ∉ s} => c i - k) = c := by
      ext i; unfold glue; split_ifs with h
      · rfl
      · have := (hs' i).not.mpr h; simp only; omega
    refine ⟨⟨fun i => (hs' i).mpr i.2, ?_⟩, fun i => ?_⟩
    · rw [← hr, ← meetTimes_glue s (fun i : s => c i) (fun i : {i // i ∉ s} => c i - k), hg]
    · have := (hs' i).not.mpr i.2; have := hn i; omega
  · rintro ⟨d, e⟩ _
    ext i
    · simp [glue, i.2]
    · simp [glue, i.2]
  · intro c hc
    simp only [mem_filter, mem_cells] at hc
    have hs' (i : ι) : c i < k ↔ i ∈ s := by rw [← hc.2.1]; simp
    ext i; unfold glue; split_ifs with h
    · rfl
    · have := (hs' i).not.mpr h; simp only; omega

theorem split_count {n k r : ℕ} (hk : k ≤ n) :
    #{c ∈ cells (Fin n) n | below c k = k ∧ #(meetTimes c k) = r} =
      n.choose k * (exactly (Fin k) k r * (n - k) ^ (n - k)) := by
  have hf := card_eq_sum_card_fiberwise (f := fun c : Fin n → ℕ => ({i | c i < k} : Finset (Fin n)))
    (s := {c ∈ cells (Fin n) n | below c k = k ∧ #(meetTimes c k) = r})
    (t := powersetCard k univ) (by
      intro c hc
      have := (mem_filter.mp hc).2.1
      exact mem_powersetCard.mpr ⟨subset_univ _, this⟩)
  rw [hf, sum_congr rfl (g := fun _ => exactly (Fin k) k r * (n - k) ^ (n - k))]
  · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  · intro s hs
    have hs' := (mem_powersetCard.mp hs).2
    have h := fiber_card (r := r) s hk
    rw [hs', Fintype.card_fin, exactly_congr (s.equivFinOfCardEq hs')] at h
    rw [← h, filter_filter]
    congr 1; ext c; simp only [mem_filter]
    constructor
    · rintro ⟨h₁, ⟨_, h₂⟩, h₃⟩; exact ⟨h₁, h₃, h₂⟩
    · rintro ⟨h₁, h₃, h₂⟩
      refine ⟨h₁, ⟨?_, h₂⟩, h₃⟩
      unfold below; rw [h₃, hs']


omit [DecidableEq ι] in
theorem meetTimes_card_le {c : ι → ℕ} (k : ℕ) : #(meetTimes c k) ≤ k := by
  exact (card_le_card (filter_subset (fun j => below c j = j) (Icc 1 k))).trans (by simp)

omit [DecidableEq ι] in
theorem meetTimes_succ_card (c : ι → ℕ) (k : ℕ) :
    #(meetTimes c (k + 1)) = #(meetTimes c k) + if below c (k + 1) = k + 1 then 1 else 0 := by
  unfold meetTimes
  rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ k + 1), filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

omit [DecidableEq ι] in
theorem meetTimes_card_mono (c : ι → ℕ) : Monotone fun k => #(meetTimes c k) :=
  monotone_nat_of_le_succ fun k => by rw [meetTimes_succ_card]; omega

/-- Split at the r-th meeting. -/
theorem atLeast_eq_sum {n r : ℕ} (hr : 1 ≤ r) :
    atLeast ι n r = ∑ k ∈ range (n + 1),
      #{c ∈ cells ι n | below c k = k ∧ #(meetTimes c k) = r} := by
  classical
  unfold atLeast
  rw [← card_biUnion]
  · congr 1; ext c
    simp only [mem_biUnion, mem_filter, mem_range]
    constructor
    · rintro ⟨hc, h⟩
      have hex : ∃ k, r ≤ #(meetTimes c k) := ⟨n, h⟩
      have hs := Nat.find_spec hex
      have hle : Nat.find hex ≤ n := Nat.find_min' hex h
      have hmin := fun j => Nat.find_min hex (m := j)
      generalize Nat.find hex = k at hs hle hmin
      cases k with
      | zero => simp [meetTimes] at hs; omega
      | succ k =>
        have h₁ := hmin k (Nat.lt_succ_self k)
        rw [meetTimes_succ_card] at hs
        split_ifs at hs with hb
        · refine ⟨k + 1, by omega, hc, hb, ?_⟩
          rw [meetTimes_succ_card, ite_eq_left hb]; omega
        · omega
    · rintro ⟨k, hk, hc, _, h⟩
      exact ⟨hc, h ▸ meetTimes_card_mono c (Nat.lt_succ_iff.mp hk)⟩
  · have key : ∀ (c : ι → ℕ) (a b : ℕ), a < b → below c b = b → #(meetTimes c a) = r →
        #(meetTimes c b) ≠ r := by
      intro c a b hab hb ha h
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      have := meetTimes_card_mono c (Nat.lt_succ_iff.mp hab)
      simp only [Nat.succ_eq_add_one] at *
      rw [meetTimes_succ_card, ite_eq_left hb] at h
      omega
    intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro c h₁ h₂
    obtain ⟨_, ha, ha'⟩ := mem_filter.mp h₁
    obtain ⟨_, hb, hb'⟩ := mem_filter.mp h₂
    rcases lt_or_gt_of_ne hab with h | h
    · exact key c a b h hb ha' hb'
    · exact key c b a h ha hb' ha'

theorem exactly_eq_zero {n r : ℕ} (h : n < r) : exactly ι n r = 0 := by
  unfold exactly
  rw [card_eq_zero, filter_eq_empty_iff]
  intro c _ hc
  have := meetTimes_card_le (c := c) n
  omega

theorem atLeast_eq_zero {n r : ℕ} (h : n < r) : atLeast ι n r = 0 := by
  unfold atLeast
  rw [card_eq_zero, filter_eq_empty_iff]
  intro c _ hc
  have := meetTimes_card_le (c := c) n
  omega

/-- The final time always meets. -/
theorem atLeast_one {n : ℕ} (hn : 1 ≤ n) : atLeast (Fin n) n 1 = n ^ n := by
  unfold atLeast
  rw [filter_true_of_mem, card_cells, Fintype.card_fin]
  intro c hc
  refine card_pos.mpr ⟨n, mem_meetTimes.mpr ⟨⟨hn, le_rfl⟩, ?_⟩⟩
  unfold below
  rw [filter_true_of_mem fun i _ => mem_cells.mp hc i, card_univ, Fintype.card_fin]

/-- Abel's identity in the form produced by the r-th meeting. -/
theorem renewal_sum {n r : ℕ} (hrn : r ≤ n) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) *
        ((k.descFactorial r * abelWeight r (k - r)) * ((n - k : ℕ) : ℝ) ^ (n - k)) =
      n.descFactorial r * (n : ℝ) ^ (n - r) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hrn
  rw [show r + N + 1 = r + (N + 1) by ring, sum_range_add, sum_eq_zero, zero_add]
  · have h := abel_sum (r : ℝ) N N
    rw [Nat.add_sub_cancel_left, Nat.cast_add, ← h, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hc : ((r + N).choose (r + i) : ℝ) * (r + i).descFactorial r =
        (r + N).descFactorial r * N.choose i := by
      have h := Nat.choose_mul (n := r + N) (k := r + i) (s := r) (by omega)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast (by linear_combination r.factorial * h :
        (r + N).choose (r + i) * (r.factorial * (r + i).choose r) =
          r.factorial * (r + N).choose r * N.choose i)
    rw [Nat.add_sub_cancel_left, show r + N - (r + i) = N - i by omega, Nat.cast_sub hi']
    linear_combination abelWeight r i * ((N : ℝ) - i) ^ (N - i) * hc
  · intro k hk
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hk)]
    simp

/-- The number of assignments with at least, and with exactly, r meetings. -/
theorem meet_counts {r : ℕ} (hr : 1 ≤ r) : ∀ n, 1 ≤ n →
    (atLeast (Fin n) n r : ℝ) = n.descFactorial r * (n : ℝ) ^ (n - r) ∧
    (exactly (Fin n) n r : ℝ) = n.descFactorial r * abelWeight r (n - r) := by
  have step : ∀ r, 1 ≤ r → (∀ n, 1 ≤ n →
      (atLeast (Fin n) n r : ℝ) = n.descFactorial r * (n : ℝ) ^ (n - r)) → ∀ n, 1 ≤ n →
      (exactly (Fin n) n r : ℝ) = n.descFactorial r * abelWeight r (n - r) := by
    intro r hr hA n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases lt_or_ge n r with h | h
      · rw [exactly_eq_zero h, Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
      have h₁ := renewal_sum h
      have h₂ : (atLeast (Fin n) n r : ℝ) = ∑ k ∈ range (n + 1), (n.choose k : ℝ) *
          (exactly (Fin k) k r * ((n - k : ℕ) : ℝ) ^ (n - k)) := by
        rw [atLeast_eq_sum hr]
        push_cast
        apply sum_congr rfl
        intro k hk
        rw [split_count (Nat.lt_succ_iff.mp (mem_range.mp hk))]
        push_cast; ring
      rw [hA n hn, ← h₁, sum_range_succ, sum_range_succ, sum_congr rfl (g := fun k =>
        (n.choose k : ℝ) * (exactly (Fin k) k r * ((n - k : ℕ) : ℝ) ^ (n - k)))] at h₂
      · simpa using (add_left_cancel h₂).symm
      · intro k hk
        rcases Nat.eq_zero_or_pos k with rfl | hk'
        · rw [exactly_eq_zero (by omega : 0 < r), Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
          simp
        · rw [ih k (mem_range.mp hk) hk']
  have hA : ∀ n, 1 ≤ n →
      (atLeast (Fin n) n r : ℝ) = n.descFactorial r * (n : ℝ) ^ (n - r) := by
    induction r, hr using Nat.le_induction with
    | base =>
      intro n hn
      rw [atLeast_one hn, Nat.descFactorial_one]
      push_cast
      rw [← pow_succ', Nat.sub_add_cancel hn]
    | succ r hr ih =>
      intro n hn
      have hE := step r hr ih n hn
      have h := exactly_eq_sub (ι := Fin n) n r
      have h' : (exactly (Fin n) n r : ℝ) + atLeast (Fin n) n (r + 1) = atLeast (Fin n) n r := by
        exact_mod_cast h
      rw [hE, ih n hn] at h'
      rcases lt_trichotomy n r with hn' | hn' | hn'
      · rw [atLeast_eq_zero (by omega), Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
      · rw [atLeast_eq_zero (by omega), Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn'
        rw [show r + m + 1 - r = m + 1 by omega] at h'
        rw [show r + m + 1 - (r + 1) = m by omega, Nat.descFactorial_succ,
          show r + m + 1 - r = m + 1 by omega]
        simp only [abelWeight, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h'
        push_cast at h' ⊢
        rw [pow_succ] at h'
        have e : (r : ℝ) + (m + 1) = r + m + 1 := by ring
        rw [e] at h'
        linear_combination h'
  exact fun n hn => ⟨hA n hn, step r hr hA n hn⟩
end OracleCount
