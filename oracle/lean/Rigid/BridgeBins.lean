module

public import Rigid.Interface
public import FreeCuts.NotchList
public import FreeCuts.BalanceNull
public import CountClt.Splits
import Mathlib.Tactic

/-!
# Lists of knots and marked partitions

`FreeCuts` describes a histogram by a list of knots, `CountClt` by a finite set of bins, and by
marks for the knots that use the right count. `binsOf` gives the bins of a list. Costs and numbers
of occupied bins agree (`cost_binsOf`), and every set of bins comes from a list (`exists_knots`).
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts FreeCuts.Notch
open OracleCount (Bins draw countIn)
open OracleCount.AlmostSure (PartOn countIn_union)
open OracleCount.CLT (markCost markCnt markSet markOcc mark_union)

variable {n : ℕ} {f g : ℝ → ℝ} {X : Fin n → ℝ} {a b : ℝ} {p q z : Knot} {s : List Knot} {Q : Bins}
  {σ : ℝ → Bool}

/-- The bins between consecutive knots. -/
def binsOf : List Knot → Bins
  | p :: q :: s => {(p.1, q.1)} ∪ binsOf (q :: s)
  | _ => ∅

/-- The number of observations to the left of a knot with a mark. -/
def markNum (X : Fin n → ℝ) (σ : ℝ → Bool) (t : ℝ) : ℕ := if σ t then upto X t else below X t

theorem mem_binsOf {e : ℝ × ℝ} : ∀ {s : List Knot}, e ∈ binsOf s →
    (∃ z ∈ s, z.1 = e.1) ∧ ∃ z ∈ s, z.1 = e.2
  | [], h => by simp [binsOf] at h
  | [p], h => by simp [binsOf] at h
  | p :: q :: s, h => by
    rcases Finset.mem_union.1 h with h | h
    · rw [Finset.mem_singleton] at h; subst h
      exact ⟨⟨p, by simp, rfl⟩, q, by simp, rfl⟩
    · obtain ⟨⟨z, h1, h2⟩, z', h3, h4⟩ := mem_binsOf h
      exact ⟨⟨z, List.mem_cons_of_mem _ h1, h2⟩, z', List.mem_cons_of_mem _ h3, h4⟩

theorem partOn_binsOf : ∀ (s : List Knot) (p : Knot), (p :: s).IsChain Rel →
    (p :: s).getLast? = some q → p.1 ≤ q.1 ∧ PartOn p.1 q.1 (binsOf (p :: s))
  | [], p, _, h => by
    simp only [List.getLast?_singleton, Option.some_inj] at h
    subst h; exact ⟨le_rfl, PartOn.empty _⟩
  | z :: s, p, hc, h => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨h1, h2⟩ := partOn_binsOf s z hc.2 (by simpa [List.getLast?_cons] using h)
    exact ⟨hc.1.1.le.trans h1, (PartOn.single hc.1.1).union h2 hc.1.1.le h1⟩

/-- The number of observations of a marked bin. -/
theorem markCnt_draw (X : Fin n → ℝ) (σ : ℝ → Bool) {l r : ℝ} (hlr : l < r) :
    markNum X σ l + markCnt (draw n X) σ (l, r) = markNum X σ r := by
  have low (t : ℝ) : markNum X σ t = countIn {x | if σ t then x ≤ t else x < t} (draw n X) := by
    unfold markNum upto below countIn draw
    rw [Finset.card_filter, Finset.card_filter]
    split_ifs <;> simp only [mem_ofPred_eq]
  have hu : {x | if σ r then x ≤ r else x < r} =
      {x | if σ l then x ≤ l else x < l} ∪ markSet σ l r := by
    ext x
    simp only [markSet, mem_union, mem_ofPred_eq]
    constructor
    · intro hx
      by_cases h : (if σ l then x ≤ l else x < l)
      · exact Or.inl h
      · refine Or.inr ⟨?_, hx⟩
        split_ifs at h ⊢ <;> linarith
    · rintro (hx | hx)
      · split_ifs at hx ⊢ <;> linarith
      · exact hx.2
  have hd : Disjoint {x | if σ l then x ≤ l else x < l} (markSet σ l r) := by
    refine disjoint_left.mpr fun x h1 h2 => ?_
    have h3 := h2.1
    simp only [mem_ofPred_eq] at h1
    split_ifs at h1 h3 <;> linarith
  rw [low, low, hu, countIn_union hd, markCnt]

/-- The cost of one bin. -/
theorem binCost_eq_loss (hg : Continuous g) (hpq : p.1 < q.1) (hp : p.2 = markNum X σ p.1)
    (hq : q.2 = markNum X σ q.1) :
    n * ∫ x in p.1..q.1, (g x - markCnt (draw n X) σ (p.1, q.1) / (n * (q.1 - p.1))) ^ 2 =
      n * (binLoss g n p q + ∫ x in p.1..q.1, g x ^ 2) := by
  have h1 : (markCnt (draw n X) σ (p.1, q.1) : ℝ) / (n * (q.1 - p.1)) = height n p q := by
    rw [height, hp, hq, ← markCnt_draw X σ hpq]; push_cast; ring
  rw [h1]
  congr 1
  have i1 : IntervalIntegrable g volume p.1 q.1 := hg.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => g x ^ 2) volume p.1 q.1 :=
    (hg.pow 2).intervalIntegrable _ _
  have e : (fun x => (g x - height n p q) ^ 2) =
      fun x => (height n p q ^ 2 - 2 * height n p q * g x) + g x ^ 2 := by funext x; ring
  rw [e, intervalIntegral.integral_add (intervalIntegrable_const.sub (i1.const_mul _)) i2,
    intervalIntegral.integral_sub intervalIntegrable_const (i1.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, binLoss, smul_eq_mul]
  ring

/-- **Cost and occupied bins of a list.** All knots have the counts that the marks give. -/
theorem cost_binsOf (hg : Continuous g) : ∀ (s : List Knot) (p : Knot), (p :: s).IsChain Rel →
    (p :: s).getLast? = some q → (∀ z ∈ p :: s, z.2 = markNum X σ z.1) →
    markCost g n (draw n X) σ (binsOf (p :: s)) =
        n * (loss g n (p :: s) + ∫ x in p.1..q.1, g x ^ 2) ∧
      (markOcc (draw n X) σ (binsOf (p :: s))).card = bins (p :: s)
  | [], p, _, h, _ => by
    simp only [List.getLast?_singleton, Option.some_inj] at h
    subst h; simp [binsOf, markCost, markOcc, loss, bins]
  | z :: s, p, hc, h, hm => by
    rw [List.isChain_cons_cons] at hc
    have hl : (z :: s).getLast? = some q := by simpa [List.getLast?_cons] using h
    have hP := (partOn_binsOf s z hc.2 hl).2
    obtain ⟨h1, h2⟩ := cost_binsOf hg s z hc.2 hl fun y hy => hm y (List.mem_cons_of_mem _ hy)
    have h3 := mark_union (f := g) (n := n) (w := draw n X) (σ := σ) (PartOn.single hc.1.1) hP
    have hp := hm p (by simp)
    have hz := hm z (by simp)
    have h4 := binCost_eq_loss (n := n) (X := X) hg hc.1.1 hp hz
    have hi : ∀ x y, IntervalIntegrable (fun x => g x ^ 2) volume x y := fun _ _ =>
      (hg.pow 2).intervalIntegrable _ _
    constructor
    · rw [binsOf, h3.1, h1, markCost, Finset.sum_singleton, h4, loss,
        ← intervalIntegral.integral_add_adjacent_intervals (hi p.1 z.1) (hi z.1 q.1)]
      ring
    · rw [binsOf, h3.2, h2, bins, markOcc, Finset.filter_singleton]
      have h5 := markCnt_draw X σ hc.1.1
      rw [← hp, ← hz] at h5
      congr 1
      by_cases h6 : p.2 < z.2
      · rw [ite_eq_left h6, ite_eq_left (by omega), Finset.card_singleton]
      · rw [ite_eq_right h6, ite_eq_right (by omega), Finset.card_empty]

/-- Only the values of the target on [0,1] count. -/
theorem loss_congr (hgf : ∀ x ∈ Icc (0 : ℝ) 1, g x = f x) : ∀ (s : List Knot),
    s.IsChain Rel → (∀ z ∈ s, z.1 ∈ Icc (0 : ℝ) 1) → loss g n s = loss f n s
  | [], _, _ => rfl
  | [p], _, _ => rfl
  | p :: q :: s, hc, h => by
    rw [List.isChain_cons_cons] at hc
    rw [loss, loss, loss_congr hgf (q :: s) hc.2 fun z hz => h z (List.mem_cons_of_mem _ hz),
      binLoss, binLoss]
    have : ∫ x in p.1..q.1, g x = ∫ x in p.1..q.1, f x := by
      refine intervalIntegral.integral_congr fun x hx => hgf x ?_
      rw [uIcc_of_le hc.1.1.le] at hx
      exact ⟨(h p (by simp)).1.trans hx.1, hx.2.trans (h q (by simp)).2⟩
    rw [this]

/-- Every partition of [a,b) comes from a list of knots with left counts. -/
theorem exists_knots (X : Fin n → ℝ) (b : ℝ) : ∀ (k : ℕ) (a : ℝ) (Q : Bins), Q.card ≤ k → a ≤ b →
    PartOn a b Q → ∃ s : List Knot, ((a, below X a) :: s).IsChain Rel ∧
      ((a, below X a) :: s).getLast? = some (b, below X b) ∧
      (∀ z ∈ s, z.2 = below X z.1) ∧ binsOf ((a, below X a) :: s) = Q := by
  intro k
  induction k with
  | zero =>
    intro a Q hk hab hQ
    have hQ0 : Q = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hk)
    rcases hab.eq_or_lt with rfl | h
    · exact ⟨[], by simp, by simp, by simp, by simp [binsOf, hQ0]⟩
    · obtain ⟨e, he, -⟩ := hQ.covers a ⟨le_rfl, h⟩
      simp [hQ0] at he
  | succ k ih =>
    intro a Q hk hab hQ
    rcases hab.eq_or_lt with rfl | h
    · refine ⟨[], by simp, by simp, by simp, ?_⟩
      rw [binsOf, eq_comm, Finset.eq_empty_iff_forall_notMem]
      · intro e he
        have := hQ.proper e he; linarith
      · simp
    · obtain ⟨e, he, h1⟩ := hQ.covers a ⟨le_rfl, h⟩
      obtain ⟨h2, h3, h4⟩ := hQ.proper e he
      have h5 : e.1 = a := le_antisymm h1.1 h2
      have h6 := hQ.right_of he
      obtain ⟨s, s1, s2, s3, s4⟩ := ih e.2 _ (by
        have := Finset.card_lt_card (Finset.filter_ssubset.2
          ⟨e, he, not_le.2 h3⟩ : Q.filter (fun d => e.2 ≤ d.1) ⊂ Q)
        omega) h4 h6
      refine ⟨(e.2, below X e.2) :: s, ?_, ?_, ?_, ?_⟩
      · rw [List.isChain_cons_cons]
        exact ⟨⟨h1.2, below_mono X h1.2.le⟩, s1⟩
      · simpa [List.getLast?_cons] using s2
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        exacts [rfl, s3 z hz]
      · rw [binsOf, s4]
        ext d
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
        constructor
        · rintro (rfl | hd)
          · rw [← h5]; exact he
          · exact hd.1
        · intro hd
          rcases hQ.sep d hd e he with rfl | h7 | h7
          · exact .inl (Prod.ext h5 rfl)
          · have := hQ.proper d hd; linarith
          · exact .inr ⟨hd, h7⟩

end Rigid
