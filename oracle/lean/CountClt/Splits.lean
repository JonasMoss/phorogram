module

public import CountClt.Interval
import Mathlib.Tactic

/-! # Additivity of the counts at a common knot

If every marked minimizer on [a,b) has the knot τ with its left count, the limiting counts on [a,b)
are the sums of those on [a,τ) and on [τ,b) (`winCounts_split`). Both extreme counts are then
additive. On [0,1) they are `loCount` and `hiCount` (`winLo_eq`). -/

open MeasureTheory Set Filter
open scoped Topology Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n m : ℕ} {w : Batch} {a b c d τ : ℝ} {P Q : Bins} {σ ρ : ℝ → Bool}

/-! ### A partition and a knot -/

/-- The bins to the left and to the right of a knot. -/
def leftPart (τ : ℝ) (P : Bins) : Bins := P.filter fun e => e.2 ≤ τ
def rightPart (τ : ℝ) (P : Bins) : Bins := P.filter fun e => τ ≤ e.1

/-- A partition with the knot τ consists of partitions of [a,τ) and of [τ,b). -/
theorem cut_at (h : PartOn a b P) (hb : τ < b) (hk : ∃ e ∈ P, e.1 = τ) :
    PartOn a τ (leftPart τ P) ∧ PartOn τ b (rightPart τ P) ∧ leftPart τ P ∪ rightPart τ P = P := by
  obtain ⟨e, he, rfl⟩ := hk
  have hs (d) (hd : d ∈ P) : d.2 ≤ e.1 ∨ e.1 ≤ d.1 := by
    rcases h.sep d hd e he with rfl | h1 | h1
    · exact Or.inr le_rfl
    · exact Or.inl h1
    · exact Or.inr ((h.proper e he).2.1.le.trans h1)
  refine ⟨h.left_of he, ⟨fun d hd => ?_, fun d hd d' hd' => ?_, fun t ht => ?_⟩, ?_⟩
  · obtain ⟨hd, h1⟩ := Finset.mem_filter.mp hd
    exact ⟨h1, (h.proper d hd).2⟩
  · exact h.sep d (Finset.mem_filter.mp hd).1 d' (Finset.mem_filter.mp hd').1
  · obtain ⟨d, hd, h1⟩ := h.covers t ⟨(h.proper e he).1.trans ht.1, ht.2⟩
    refine ⟨d, Finset.mem_filter.mpr ⟨hd, (hs d hd).resolve_left fun h2 => ?_⟩, h1⟩
    linarith [h1.2, ht.1]
  · ext d
    simp only [leftPart, rightPart, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h1 | h1) <;> exact h1.1
    · intro hd; exact (hs d hd).imp (fun h1 => ⟨hd, h1⟩) fun h1 => ⟨hd, h1⟩

/-- Marks from σ on the left of τ, and from ρ on the right. -/
def joinMarks (τ : ℝ) (σ ρ : ℝ → Bool) (t : ℝ) : Bool := if t < τ then σ t else ρ t

theorem markCnt_congr {e : ℝ × ℝ} (h1 : σ e.1 = ρ e.1) (h2 : σ e.2 = ρ e.2) (w : Batch) :
    markCnt w σ e = markCnt w ρ e := by simp only [markCnt, markSet, h1, h2]

/-- Marks at the ends of the bins decide all. -/
theorem mark_congr (h : ∀ e ∈ P, σ e.1 = ρ e.1 ∧ σ e.2 = ρ e.2) :
    markCost f n w σ P = markCost f n w ρ P ∧ markOcc w σ P = markOcc w ρ P :=
  ⟨Finset.sum_congr rfl fun e he => by rw [markCnt_congr (h e he).1 (h e he).2],
    Finset.filter_congr fun e he => by rw [markCnt_congr (h e he).1 (h e he).2]⟩

theorem join_left (hP : PartOn a τ P) (h1 : σ τ = false) (h2 : ρ τ = false) :
    ∀ e ∈ P, joinMarks τ σ ρ e.1 = σ e.1 ∧ joinMarks τ σ ρ e.2 = σ e.2 := by
  have key (t : ℝ) (ht : t ≤ τ) : joinMarks τ σ ρ t = σ t := by
    unfold joinMarks
    split_ifs with h
    · rfl
    · rw [le_antisymm ht (not_lt.mp h), h1, h2]
  exact fun e he => ⟨key _ ((hP.proper e he).2.1.le.trans (hP.proper e he).2.2),
    key _ (hP.proper e he).2.2⟩

theorem join_right (hP : PartOn τ b P) :
    ∀ e ∈ P, joinMarks τ σ ρ e.1 = ρ e.1 ∧ joinMarks τ σ ρ e.2 = ρ e.2 := fun e he => by
  obtain ⟨h1, h2, -⟩ := hP.proper e he
  exact ⟨ite_eq_right h1.not_gt, ite_eq_right (h1.trans h2.le).not_gt⟩

/-- Cost and occupied bins of a union of two partitions. -/
theorem mark_union (hP : PartOn a τ P) (hQ : PartOn τ b Q) :
    markCost f n w σ (P ∪ Q) = markCost f n w σ P + markCost f n w σ Q ∧
      (markOcc w σ (P ∪ Q)).card = (markOcc w σ P).card + (markOcc w σ Q).card := by
  have hd := hP.disjoint hQ
  refine ⟨Finset.sum_union hd, ?_⟩
  rw [markOcc, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hd)]
  rfl

/-! ### Additivity -/

/-- Two marked minimizers of the parts, against a marked partition with the knot τ. -/
theorem parts_le (hf : Continuous f) (hn : 0 < n) (ha : a < τ) (hb : τ < b) {σ₁ σ₂ : ℝ → Bool}
    {P₁ P₂ : Bins} (h₁ : WinMin f n a τ w σ₁ P₁) (h₂ : WinMin f n τ b w σ₂ P₂)
    (hP : PartOn a b P) (hσa : σ a = false) (hσb : σ b = false) (hτ : σ τ = false)
    (hk : ∃ e ∈ P, e.1 = τ) :
    markCost f n w σ₁ P₁ + markCost f n w σ₂ P₂ ≤ markCost f n w σ P := by
  obtain ⟨h3, h4, h5⟩ := cut_at hP hb hk
  rw [← h5, (mark_union h3 h4).1]
  exact add_le_add (h₁.le_marked hf hn ha h3 hσa hτ) (h₂.le_marked hf hn hb h4 hτ hσb)

/-- **Additivity at a common knot.** -/
theorem winCounts_split (hf : Continuous f) (hn : 0 < n) (ha : a < τ) (hb : τ < b)
    (h : ∀ σ P, WinMin f n a b w σ P → σ τ = false ∧ ∃ e ∈ P, e.1 = τ) :
    winCounts f n a b w = winCounts f n a τ w + winCounts f n τ b w := by
  have hab := ha.trans hb
  ext m
  rw [Set.mem_add]
  constructor
  · intro hm
    obtain ⟨σ, P, hP, rfl⟩ := (mem_winCounts hf hn hab).mp hm
    obtain ⟨hτ, hk⟩ := h σ P hP
    obtain ⟨h3, h4, h5⟩ := cut_at hP.part hb hk
    have h6 := mark_union (f := f) (n := n) (w := w) (σ := σ) h3 h4
    rw [h5] at h6
    refine ⟨_, (mem_winCounts hf hn ha).mpr ⟨σ, _, ⟨h3, hP.left, hτ, fun Q hQ => ?_⟩, rfl⟩,
      _, (mem_winCounts hf hn hb).mpr ⟨σ, _, ⟨h4, hτ, hP.right, fun Q hQ => ?_⟩, rfl⟩, h6.2.symm⟩
    · -- another left part
      have h7 := hP.le_marked hf hn hab (ρ := joinMarks τ (fun _ => false) σ)
        (hQ.union h4 ha.le hb.le) (by simp [joinMarks, ha]) (by
          rw [joinMarks, ite_eq_right hb.not_gt]; exact hP.right)
      rw [(mark_union hQ h4).1, (mark_congr (join_left hQ rfl hτ)).1,
        (mark_congr (join_right h4)).1, markCost_false, h6.1] at h7
      linarith
    · have h7 := hP.le_marked hf hn hab (ρ := joinMarks τ σ fun _ => false)
        (h3.union hQ ha.le hb.le) (by rw [joinMarks, ite_eq_left ha]; exact hP.left)
        (ite_eq_right hb.not_gt)
      rw [(mark_union h3 hQ).1, (mark_congr (join_left h3 hτ rfl)).1,
        (mark_congr (join_right hQ)).1, markCost_false, h6.1] at h7
      linarith
  · rintro ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    obtain ⟨σ₁, P₁, h₁, rfl⟩ := (mem_winCounts hf hn ha).mp hm₁
    obtain ⟨σ₂, P₂, h₂, rfl⟩ := (mem_winCounts hf hn hb).mp hm₂
    have h3 := mark_union (f := f) (n := n) (w := w) (σ := joinMarks τ σ₁ σ₂) h₁.part h₂.part
    have h4 := mark_congr (f := f) (n := n) (w := w) (join_left h₁.part h₁.right h₂.left)
    have h5 := mark_congr (f := f) (n := n) (w := w) (join_right (σ := σ₁) (ρ := σ₂) h₂.part)
    rw [h4.1, h4.2, h5.1, h5.2] at h3
    refine (mem_winCounts hf hn hab).mpr ⟨joinMarks τ σ₁ σ₂, _,
      ⟨h₁.part.union h₂.part ha.le hb.le, ?_, ?_, fun Q hQ => ?_⟩, h3.2⟩
    · rw [joinMarks, ite_eq_left ha]; exact h₁.left
    · rw [joinMarks, ite_eq_right hb.not_gt]; exact h₂.right
    · obtain ⟨m, hm⟩ := winCounts_nonempty hf hn hab w
      obtain ⟨σ, P, hP, -⟩ := (mem_winCounts hf hn hab).mp hm
      obtain ⟨hτ, hk⟩ := h σ P hP
      rw [h3.1]
      exact (parts_le hf hn ha hb h₁ h₂ hP.part hP.left hP.right hτ hk).trans (hP.best Q hQ)

/-- τ cuts every problem on an interval that contains [c,d]: every marked minimizer has the knot τ,
with the count of the observations to the left of τ. -/
def Splits (f : ℝ → ℝ) (n : ℕ) (w : Batch) (c d τ : ℝ) : Prop :=
  τ ∈ Ioo c d ∧ ∀ a b, 0 ≤ a → a ≤ c → d ≤ b → b ≤ 1 → ∀ σ P, WinMin f n a b w σ P →
    σ τ = false ∧ ∃ e ∈ P, e.1 = τ

/-- The limiting counts are additive at a cut. -/
theorem Splits.counts (h : Splits f n w c d τ) (hf : Continuous f) (hn : 0 < n) (ha : 0 ≤ a)
    (hac : a ≤ c) (hdb : d ≤ b) (hb : b ≤ 1) :
    winCounts f n a b w = winCounts f n a τ w + winCounts f n τ b w :=
  winCounts_split hf hn (hac.trans_lt h.1.1) (h.1.2.trans_le hdb) (h.2 a b ha hac hdb hb)

theorem winCounts_bdd (hf : Continuous f) (hn : 0 < n) (h : a < b) (w : Batch) :
    BddAbove (winCounts f n a b w) := ⟨cnt w a b, fun _ hm => winCounts_le hf hn h hm⟩

/-- Both extreme counts are limiting counts. -/
theorem win_mem (hf : Continuous f) (hn : 0 < n) (h : a < b) (w : Batch) :
    sInf (winCounts f n a b w) ∈ winCounts f n a b w ∧
      sSup (winCounts f n a b w) ∈ winCounts f n a b w :=
  ⟨Nat.sInf_mem (winCounts_nonempty hf hn h w),
    Nat.sSup_mem (winCounts_nonempty hf hn h w) (winCounts_bdd hf hn h w)⟩

/-- Extreme counts lie between zero and the number of observations. -/
theorem IsWin.range {win} (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) (h : a < b)
    (w : Batch) : 0 ≤ win f n a b w ∧ win f n a b w ≤ cnt w a b := by
  rcases hw with rfl | rfl
  · exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (winCounts_le hf hn h (win_mem hf hn h w).1)⟩
  · exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (winCounts_le hf hn h (win_mem hf hn h w).2)⟩

/-- **Both extreme counts are additive at a cut.** -/
theorem Splits.add (h : Splits f n w c d τ) (hf : Continuous f) (hn : 0 < n) (ha : 0 ≤ a)
    (hac : a ≤ c) (hdb : d ≤ b) (hb : b ≤ 1) {win} (hw : IsWin win) :
    win f n a b w = win f n a τ w + win f n τ b w := by
  have h0 := h.counts hf hn ha hac hdb hb
  have h1 := hac.trans_lt h.1.1
  have h2 := h.1.2.trans_le hdb
  have n1 := winCounts_nonempty hf hn h1 w
  have n2 := winCounts_nonempty hf hn h2 w
  have b1 := winCounts_bdd hf hn h1 w
  have b2 := winCounts_bdd hf hn h2 w
  rcases hw with rfl | rfl
  · have h3 : IsLeast (winCounts f n a τ w + winCounts f n τ b w)
        (sInf (winCounts f n a τ w) + sInf (winCounts f n τ b w)) :=
      ⟨Set.add_mem_add (Nat.sInf_mem n1) (Nat.sInf_mem n2), by
        rintro _ ⟨i, hi, j, hj, rfl⟩; exact add_le_add (Nat.sInf_le hi) (Nat.sInf_le hj)⟩
    rw [winLo, winLo, winLo, h0, h3.csInf_eq]
    push_cast; rfl
  · have h3 : IsGreatest (winCounts f n a τ w + winCounts f n τ b w)
        (sSup (winCounts f n a τ w) + sSup (winCounts f n τ b w)) :=
      ⟨Set.add_mem_add (Nat.sSup_mem n1 b1) (Nat.sSup_mem n2 b2), by
        rintro _ ⟨i, hi, j, hj, rfl⟩; exact add_le_add (le_csSup b1 hi) (le_csSup b2 hj)⟩
    rw [winHi, winHi, winHi, h0, h3.csSup_eq]
    push_cast; rfl

/-! ### The whole interval -/

theorem winCost_draw (hn : 0 < n) (X : Fin n → ℝ) (P : Bins) :
    winCost f n (draw n X) P = n * lossOf f X P := by
  have h1 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [winCost, lossOf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [binCost, cnt_draw, mul_div_mul_left _ _ h1]
  rfl

/-- On [0,1) the limiting counts are those of the free problem. -/
theorem winCounts_unit (hf : Continuous f) (hn : 0 < n) (X : Fin n → ℝ) :
    winCounts f n 0 1 (draw n X) = oracleCounts f X := by
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have ho (P : Bins) : (occ (draw n X) P).card = occupied X P := by
    rw [occ, occupied]
    congr 1
    refine Finset.filter_congr fun e _ => ?_
    rw [← Nat.cast_pos (α := ℝ), cnt_draw, mul_pos_iff_of_pos_left h1]
  ext m
  constructor
  · intro hm t ht
    obtain ⟨P, hP, hb, hc⟩ := hm (n*t) (by positivity)
    have hP' := PartOn.free.mp hP
    refine ⟨P, hP', fun Q hQ => ?_, (ho P).symm.trans hc⟩
    have h2 := hb Q (PartOn.free.mpr hQ)
    rw [winCost_draw hn, winCost_draw hn, ← mul_add] at h2
    rw [hP'.histLoss_eq_sum hf.squareInt, hQ.histLoss_eq_sum hf.squareInt]
    exact le_of_mul_le_mul_left h2 h1
  · intro hm t ht
    obtain ⟨P, hP, hb, hc⟩ := hm (t/n) (by positivity)
    refine ⟨P, PartOn.free.mpr hP, fun Q hQ => ?_, (ho P).trans hc⟩
    have h2 := hb Q (PartOn.free.mp hQ)
    rw [hP.histLoss_eq_sum hf.squareInt, (PartOn.free.mp hQ).histLoss_eq_sum hf.squareInt] at h2
    rw [winCost_draw hn, winCost_draw hn]
    calc _ ≤ (n:ℝ) * (lossOf f X Q + t/n) := by gcongr
      _ = _ := by field_simp

/-- **On [0,1) the extreme counts are `loCount` and `hiCount`.** -/
theorem winLo_eq (hf : Continuous f) (hn : 0 < n) (X : Fin n → ℝ) :
    winLo f n 0 1 (draw n X) = loCount f X ∧ winHi f n 0 1 (draw n X) = hiCount f X := by
  obtain ⟨i, hi, h1⟩ := loCount_least f X
  obtain ⟨j, hj, h2⟩ := hiCount_greatest f X
  rw [winLo, winHi, winCounts_unit hf hn, h1, h2, hi.csInf_eq, hj.csSup_eq]
  exact ⟨rfl, rfl⟩

end OracleCount.CLT
