module

public import TameBins.FlatStable
import Mathlib.Tactic

/-!
# Knots on a line and up-crossings

Let `Y` be a sample with different observations and `v` a line. The observation with `j` others to
the left of it is an up-crossing if `j ≤ v < j+1` there. Between two knots on the line there is an
up-crossing, up to observations at which the line has an integer value (`knots_le_ups`). Between two
up-crossings there is a place at which the counting function meets the line (`meet_between`).
Everything here is an argument on the ranks `j`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open FreeCuts (below upto Knot)
open OracleCount (iidLaw uniformLaw unitCell)

variable {k : ℕ} {Y : Fin k → ℝ} {c d t : ℝ} {I : Set ℝ}

/-- The number of observations to the left of the observation `i`. -/
def rank (Y : Fin k → ℝ) (i : Fin k) : ℕ := below Y (Y i)

theorem below_succ {i : Fin k} (h : Y i < t) : rank Y i + 1 ≤ below Y t := by
  classical
  unfold rank below
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj => ?_).mpr ⟨i, ?_, ?_⟩)
  · simp only [Finset.mem_filter_univ] at hj ⊢; exact hj.trans h
  · simpa using h
  · simp

theorem rank_lt (Y : Fin k → ℝ) (i : Fin k) : rank Y i < k :=
  (below_succ (lt_add_one (Y i))).trans ((FreeCuts.below_le_upto _ _).trans (FreeCuts.upto_le _ _))

theorem rank_strict {i j : Fin k} (h : Y i < Y j) : rank Y i < rank Y j := below_succ h

theorem rank_inj (hY : Function.Injective Y) : Function.Injective (rank Y) := by
  intro i j h
  by_contra hij
  rcases lt_or_gt_of_ne (hY.ne hij) with h1 | h1
  · exact (rank_strict h1).ne h
  · exact (rank_strict h1).ne' h

theorem exists_rank (hY : Function.Injective Y) {j : ℕ} (hj : j < k) : ∃ i, rank Y i = j := by
  let r : Fin k → Fin k := fun i => ⟨rank Y i, rank_lt Y i⟩
  have h : Function.Injective r := fun a b hab => rank_inj hY (Fin.mk.inj_iff.mp hab)
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp h) ⟨j, hj⟩
  exact ⟨i, Fin.mk.inj_iff.mp hi⟩

theorem lt_of_rank {i j : Fin k} (h : rank Y i < rank Y j) : Y i < Y j := by
  by_contra h1
  exact h.not_ge (FreeCuts.below_mono Y (not_lt.mp h1))

/-- The place of the observation with rank `j`. -/
theorem below_eq {i j : Fin k} (h : rank Y j = rank Y i + 1)
    (h1 : Y i < t) (h2 : t ≤ Y j) : below Y t = rank Y i + 1 :=
  le_antisymm ((FreeCuts.below_mono Y h2).trans_eq h) (below_succ h1)

theorem le_place {i : Fin k} (h : below Y t ≤ rank Y i) : t ≤ Y i := by
  by_contra h1
  have := below_succ (not_le.mp h1); omega

theorem place_le {i : Fin k} (h : rank Y i + 1 ≤ upto Y t) : Y i ≤ t := by
  by_contra h1
  have := FreeCuts.upto_le_below Y (not_le.mp h1)
  unfold rank at h; omega

theorem mem_ups {v : ℝ → ℝ} {i : Fin k} : i ∈ {i | Y i ∈ I ∧ (below Y (Y i) : ℝ) - v (Y i) ∈
    Ioc (-1:ℝ) 0} ↔ Y i ∈ I ∧ (rank Y i : ℝ) ≤ v (Y i) ∧ v (Y i) < rank Y i + 1 := by
  simp only [mem_ofPred_eq, mem_Ioc, rank]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩

/-- **From knots to up-crossings.** Between two knots on the line with different counts there is an
up-crossing, or an observation at which the line has the value `rank + 1`. -/
theorem ups_between (hY : Function.Injective Y) {z w : Knot} (hzw : z.2 < w.2) (hw : w.2 ≤ k)
    (hz1 : below Y z.1 ≤ z.2) (hw1 : w.2 ≤ upto Y w.1) (hd : 0 ≤ d) (ez : line c d z.1 = z.2)
    (ew : line c d w.1 = w.2) : ∃ i, z.2 ≤ rank Y i ∧ rank Y i < w.2 ∧
      (rank Y i : ℝ) ≤ line c d (Y i) ∧
      (line c d (Y i) < rank Y i + 1 ∨ line c d (Y i) = (rank Y i + 1 : ℕ)) := by
  classical
  have mono {x y : ℝ} (h : x ≤ y) : line c d x ≤ line c d y := by unfold line; gcongr
  let P (j : ℕ) : Prop := z.2 ≤ j ∧ ∃ i, rank Y i = j ∧ (j:ℝ) ≤ line c d (Y i)
  have h0 : P z.2 := by
    obtain ⟨i, hi⟩ := exists_rank hY (hzw.trans_le hw)
    exact ⟨le_rfl, i, hi, by rw [← ez]; exact mono (le_place (by rw [hi]; exact hz1))⟩
  set j := Nat.findGreatest P (w.2 - 1) with hj
  have hjP : P j := Nat.findGreatest_spec (m := z.2) (by omega) h0
  have hjw : j ≤ w.2 - 1 := Nat.findGreatest_le _
  obtain ⟨h1, i, hi, h2⟩ := hjP
  refine ⟨i, by omega, by omega, by rw [hi]; exact h2, ?_⟩
  rcases hjw.eq_or_lt with h3 | h3
  · have h4 : line c d (Y i) ≤ (rank Y i + 1 : ℕ) := by
      rw [hi, h3, show w.2 - 1 + 1 = w.2 by omega, ← ew]
      exact mono (place_le (by rw [hi]; omega))
    rcases h4.eq_or_lt with h5 | h5
    · exact .inr h5
    · exact .inl (by exact_mod_cast h5)
  · obtain ⟨i', hi'⟩ := exists_rank hY (j := j+1) (by omega)
    have h4 : ¬ P (j+1) := fun h => by
      have := Nat.le_findGreatest (P := P) (show j+1 ≤ w.2 - 1 by omega) h
      omega
    have h5 : line c d (Y i') < (j+1 : ℕ) := by
      by_contra h5
      exact h4 ⟨by omega, i', hi', not_lt.mp h5⟩
    refine .inl ?_
    rw [hi]
    exact_mod_cast (mono (lt_of_rank (by omega : rank Y i < rank Y i')).le).trans_lt h5

/-- **From up-crossings to meetings.** Between two up-crossings the counting function meets the line. -/
theorem meet_between (hY : Function.Injective Y) {i i' : Fin k} (h : rank Y i < rank Y i')
    (h1 : line c d (Y i) < rank Y i + 1) (h2 : (rank Y i' : ℝ) ≤ line c d (Y i')) :
    0 < d ∧ ∃ x : ℝ, ∃ κ : ℕ, Y i < x ∧ x ≤ Y i' ∧ rank Y i < κ ∧ κ ≤ rank Y i' ∧ below Y x = κ ∧
      line c d x = κ := by
  classical
  have hlt := lt_of_rank h
  have hd : 0 < d := by
    by_contra hd
    have h3 : line c d (Y i') ≤ line c d (Y i) := by unfold line; nlinarith [not_lt.mp hd]
    have h4 : (rank Y i : ℝ) + 1 ≤ rank Y i' := by exact_mod_cast h
    linarith
  refine ⟨hd, ?_⟩
  let P (j : ℕ) : Prop := rank Y i < j ∧ ∃ a, rank Y a = j ∧ (j:ℝ) ≤ line c d (Y a)
  have hP : ∃ j, P j := ⟨_, h, i', rfl, h2⟩
  set κ := Nat.find hP with hκ
  obtain ⟨g1, a, ha, g2⟩ := Nat.find_spec hP
  rw [← hκ] at g1 ha g2
  have g3 : κ ≤ rank Y i' := Nat.find_min' hP ⟨h, i', rfl, h2⟩
  obtain ⟨b, hb⟩ := exists_rank hY (j := κ - 1) (by have := rank_lt Y i'; omega)
  have g4 : line c d (Y b) < κ := by
    rcases (show rank Y i ≤ κ - 1 by omega).eq_or_lt with g5 | g5
    · have : b = i := rank_inj hY (by omega)
      subst this
      have : (rank Y b : ℝ) + 1 = κ := by exact_mod_cast (by omega : rank Y b + 1 = κ)
      linarith
    · by_contra g6
      have := Nat.find_min hP (m := κ - 1) (by omega)
      refine this ⟨g5, b, hb, le_trans ?_ (not_lt.mp g6)⟩
      exact_mod_cast Nat.sub_le _ _
  have g5 : Y i ≤ Y b := by
    by_contra g6
    have := rank_strict (not_le.mp g6); omega
  have g6 : Y a ≤ Y i' := by
    by_contra g6
    have := rank_strict (not_le.mp g6); omega
  let x := (κ - c)/d
  have hx : line c d x = κ := by simp only [line, x]; field_simp; ring
  have g7 : Y b < x := by
    rw [lt_div_iff₀ hd]; unfold line at g4; linarith
  have g8 : x ≤ Y a := by
    rw [div_le_iff₀ hd]; unfold line at g2; linarith
  refine ⟨x, κ, g5.trans_lt g7, g8.trans g6, g1, g3, ?_, hx⟩
  rw [below_eq (by omega : rank Y a = rank Y b + 1) g7 g8]; omega

theorem ups_card (c d : ℝ) (Y : Fin k → ℝ) (I : Set ℝ) : ∃ T : Finset (Fin k),
    T.card = ups (line c d) Y I ∧ ∀ i, i ∈ T ↔
      Y i ∈ I ∧ (rank Y i : ℝ) ≤ line c d (Y i) ∧ line c d (Y i) < rank Y i + 1 := by
  classical
  refine ⟨(toFinite {i | Y i ∈ I ∧ (below Y (Y i) : ℝ) - line c d (Y i) ∈ Ioc (-1:ℝ) 0}).toFinset,
    (Set.ncard_eq_toFinset_card _ _).symm, fun i => ?_⟩
  rw [Set.Finite.mem_toFinset]; exact mem_ups

/-- The observations at which the line has an integer value. -/
def onGrid (c d : ℝ) (Y : Fin k → ℝ) : Set (Fin k) := {i | ∃ j : ℕ, line c d (Y i) = j}

/-- **The number of different counts of knots on a line** is at most the number of up-crossings. -/
theorem knots_le_ups (hY : Function.Injective Y) (hI : ∀ i, Y i ∈ I) {W : Finset Knot}
    (hW : ∀ z ∈ W, below Y z.1 ≤ z.2 ∧ z.2 ≤ upto Y z.1 ∧ line c d z.1 = z.2) :
    (W.image Prod.snd).card ≤ ups (line c d) Y I + (onGrid c d Y).ncard + 1 := by
  classical
  set C := W.image Prod.snd with hC
  rcases C.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  obtain ⟨T, hT, hTm⟩ := ups_card c d Y I
  set G := (toFinite (onGrid c d Y)).toFinset
  have hG : G.card = (onGrid c d Y).ncard := (Set.ncard_eq_toFinset_card _ _).symm
  have key : ∀ κ ∈ C.erase (C.min' h0), ∃ i ∈ T ∪ G, (∀ κ' ∈ C, κ' < κ → κ' ≤ rank Y i) ∧
      rank Y i < κ := by
    intro κ hκ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hκ
    have h3 : (C.filter (· < κ)).Nonempty := ⟨C.min' h0, Finset.mem_filter.mpr
      ⟨C.min'_mem h0, lt_of_le_of_ne (C.min'_le κ h2) h1.symm⟩⟩
    obtain ⟨h4, h5⟩ := Finset.mem_filter.mp ((C.filter (· < κ)).max'_mem h3)
    set κ₀ := (C.filter (· < κ)).max' h3 with hκ₀
    obtain ⟨z, hz, e1⟩ := Finset.mem_image.mp h4
    obtain ⟨w, hw, e2⟩ := Finset.mem_image.mp h2
    obtain ⟨a1, a2, a3⟩ := hW z hz
    obtain ⟨b1, b2, b3⟩ := hW w hw
    have hzw : z.2 < w.2 := by rw [e1, e2]; exact h5
    have hd : 0 ≤ d := by
      by_contra hd
      have h6 : z.1 ≤ w.1 := by
        by_contra h6
        have := FreeCuts.upto_le_below Y (not_le.mp h6); omega
      have h7 : line c d w.1 ≤ line c d z.1 := by unfold line; nlinarith [not_le.mp hd]
      rw [a3, b3] at h7
      exact hzw.not_ge (by exact_mod_cast h7)
    obtain ⟨i, c1, c2, c3, c4⟩ := ups_between hY hzw (b2.trans (FreeCuts.upto_le _ _)) a1 b2 hd a3 b3
    refine ⟨i, Finset.mem_union.mpr ?_, fun κ' h6 h7 => ?_, by omega⟩
    · rcases c4 with c4 | c4
      · exact .inl ((hTm i).mpr ⟨hI i, c3, c4⟩)
      · exact .inr ((Set.Finite.mem_toFinset _).mpr ⟨_, c4⟩)
    · have := (C.filter (· < κ)).le_max' κ' (Finset.mem_filter.mpr ⟨h6, h7⟩)
      omega
  rcases isEmpty_or_nonempty (Fin k) with hE | hE
  · have : C.erase (C.min' h0) = ∅ := Finset.eq_empty_of_forall_notMem fun κ hκ =>
      hE.elim (key κ hκ).choose
    have h1 := Finset.card_erase_of_mem (C.min'_mem h0)
    rw [this, Finset.card_empty] at h1
    omega
  choose! φ h1 h2 h3 using key
  have h4 : (C.erase (C.min' h0)).card ≤ (T ∪ G).card := by
    refine Finset.card_le_card_of_injOn φ h1 ?_
    have key {a b : ℕ} (ha : a ∈ C.erase (C.min' h0)) (hb : b ∈ C.erase (C.min' h0))
        (hab : φ a = φ b) : ¬ a < b := fun h => by
      have := h2 b hb a (Finset.mem_of_mem_erase ha) h
      have := h3 a ha
      rw [hab] at this; omega
    intro a ha b hb hab
    exact le_antisymm (not_lt.mp (key hb ha hab.symm)) (not_lt.mp (key ha hb hab))
  have h5 := Finset.card_union_le T G
  rw [Finset.card_erase_of_mem (C.min'_mem h0)] at h4
  omega

/-- **Meetings in one cell.** -/
theorem cell_meets (hY : Function.Injective Y) (c d : ℝ) (hI : I.OrdConnected) : ∃ Z : Finset ℕ,
    ups (line c d) Y I ≤ Z.card + 1 ∧ ∀ κ ∈ Z, 0 < d ∧ (∃ x ∈ I, below Y x = κ ∧ line c d x = κ) ∧
      (∃ i, Y i ∈ I ∧ rank Y i < κ) ∧ ∃ i, Y i ∈ I ∧ κ ≤ rank Y i := by
  classical
  obtain ⟨T, hT, hTm⟩ := ups_card c d Y I
  rw [← hT]
  set C := T.image (rank Y) with hC
  have hCT : C.card = T.card := Finset.card_image_of_injective _ (rank_inj hY)
  rcases C.eq_empty_or_nonempty with h0 | h0
  · exact ⟨∅, by rw [← hCT, h0]; simp, by simp⟩
  have key : ∀ r ∈ C.erase (C.min' h0), ∃ κ, (∀ r' ∈ C, r' < r → r' < κ) ∧ κ ≤ r ∧ 0 < d ∧
      (∃ x ∈ I, below Y x = κ ∧ line c d x = κ) ∧
      (∃ i, Y i ∈ I ∧ rank Y i < κ) ∧ ∃ i, Y i ∈ I ∧ κ ≤ rank Y i := by
    intro r hr
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hr
    have h3 : (C.filter (· < r)).Nonempty := ⟨C.min' h0, Finset.mem_filter.mpr
      ⟨C.min'_mem h0, lt_of_le_of_ne (C.min'_le r h2) h1.symm⟩⟩
    obtain ⟨h4, h5⟩ := Finset.mem_filter.mp ((C.filter (· < r)).max'_mem h3)
    set r₀ := (C.filter (· < r)).max' h3 with hr₀
    obtain ⟨i, hi, e1⟩ := Finset.mem_image.mp h4
    obtain ⟨i', hi', e2⟩ := Finset.mem_image.mp h2
    obtain ⟨a1, a2, a3⟩ := (hTm i).mp hi
    obtain ⟨b1, b2, b3⟩ := (hTm i').mp hi'
    obtain ⟨hd, x, κ, c1, c2, c3, c4, c5, c6⟩ := meet_between hY (by omega) a3 b2
    refine ⟨κ, fun r' h6 h7 => ?_, by omega, hd, ⟨x, hI.out a1 b1 ⟨c1.le, c2⟩, c5, c6⟩,
      ⟨i, a1, c3⟩, i', b1, c4⟩
    have := (C.filter (· < r)).le_max' r' (Finset.mem_filter.mpr ⟨h6, h7⟩)
    omega
  choose! φ h1 h2 h3 using key
  refine ⟨(C.erase (C.min' h0)).image φ, ?_, fun κ hκ => ?_⟩
  · have g1 : ((C.erase (C.min' h0)).image φ).card = (C.erase (C.min' h0)).card := by
      refine Finset.card_image_of_injOn ?_
      have key {a b : ℕ} (ha : a ∈ C.erase (C.min' h0)) (hb : b ∈ C.erase (C.min' h0))
          (hab : φ a = φ b) : ¬ a < b := fun h => by
        have := h1 b hb a (Finset.mem_of_mem_erase ha) h
        have := h2 a ha
        omega
      intro a ha b hb hab
      exact le_antisymm (not_lt.mp (key hb ha hab.symm)) (not_lt.mp (key ha hb hab))
    rw [g1, Finset.card_erase_of_mem (C.min'_mem h0)]; omega
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hκ
    exact h3 r hr

/-- **Meetings in several cells**, with a line for each of them. -/
theorem cells_meet (hY : Function.Injective Y) {h : ℝ} (hh : 0 < h) (S : Finset ℕ) (c d : ℕ → ℝ) :
    ∃ Z : Finset ℕ, ∑ m ∈ S, ups (line (c m) (d m)) Y (cellAt h m) ≤ Z.card + S.card ∧
      ∀ κ ∈ Z, 0 < κ ∧ κ < k ∧ ∃ m ∈ S, 0 < d m ∧
        ∃ x ∈ cellAt h m, below Y x = κ ∧ line (c m) (d m) x = κ := by
  classical
  choose Z h1 h2 using fun m => cell_meets (I := cellAt h m) hY (c m) (d m) ordConnected_Ioc
  refine ⟨S.biUnion Z, ?_, fun κ hκ => ?_⟩
  · rw [Finset.card_biUnion]
    · calc _ ≤ ∑ m ∈ S, ((Z m).card + 1) := Finset.sum_le_sum fun m _ => h1 m
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    · have key {m m' : ℕ} (hm : m < m') : Disjoint (Z m) (Z m') := by
        rw [Finset.disjoint_left]
        intro κ g1 g2
        obtain ⟨-, -, -, i, a1, a2⟩ := h2 m κ g1
        obtain ⟨-, -, ⟨i', b1, b2⟩, -⟩ := h2 m' κ g2
        have h3 : Y i < Y i' := by
          refine a1.2.trans_lt (lt_of_le_of_lt ?_ b1.1)
          have : (m:ℝ) + 1 ≤ m' := by exact_mod_cast hm
          nlinarith
        have := rank_strict h3; omega
      intro m _ m' _ hmm
      rcases lt_or_gt_of_ne hmm with h3 | h3
      · exact key h3
      · exact (key h3).symm
  · obtain ⟨m, hm, h3⟩ := Finset.mem_biUnion.mp hκ
    obtain ⟨a1, ⟨x, a2, a3⟩, ⟨i, -, a4⟩, i', -, a5⟩ := h2 m κ h3
    exact ⟨by omega, a5.trans_lt (rank_lt Y i'), m, hm, a1, x, a2, a3⟩

/-! ### The diagonal -/

theorem meet_mem (hY : ∀ i, Y i ∈ Ico (0:ℝ) 1) {j : ℕ} : j ∈ OracleCount.meetTimes (unitCell Y) k ↔
    (1 ≤ j ∧ j ≤ k) ∧ below Y ((j:ℝ)/k) = j := by
  classical
  rw [OracleCount.mem_meetTimes, below_slot hY]
  refine and_congr_right fun _ => ?_
  rw [OracleCount.countIn, below, Finset.card_filter]
  exact Eq.congr (Finset.sum_congr rfl fun i _ => by congr) rfl

theorem ups_le_meet (hY : Function.Injective Y) (hY1 : ∀ i, Y i ∈ Ico (0:ℝ) 1) (hk : 0 < k) :
    ups (line 0 k) Y (Ioc 0 1) ≤ meetNo Y + 1 := by
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  obtain ⟨Z, h1, h2⟩ := cell_meets (I := Ioc (0:ℝ) 1) hY 0 k ordConnected_Ioc
  refine h1.trans (Nat.add_le_add_right (Finset.card_le_card fun κ hκ => ?_) 1)
  obtain ⟨-, ⟨x, -, h3, h4⟩, ⟨i, -, h5⟩, i', -, h6⟩ := h2 κ hκ
  refine (meet_mem hY1).mpr ⟨⟨by omega, h6.trans (rank_lt Y i').le⟩, ?_⟩
  have : x = κ/k := by rw [eq_div_iff hk0, ← h4]; unfold line; ring
  rw [← this, h3]

theorem meet_le_ups (hY : Function.Injective Y) (hY1 : ∀ i, Y i ∈ Ico (0:ℝ) 1)
    (hY0 : ∀ i, Y i ≠ 0) (hk : 0 < k) :
    meetNo Y ≤ ups (line 0 k) Y (Ioc 0 1) + (onGrid 0 k Y).ncard + 1 := by
  classical
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  let W : Finset Knot := (OracleCount.meetTimes (unitCell Y) k).image fun j : ℕ => ((j:ℝ)/k, j)
  have h1 := knots_le_ups (c := 0) (d := k) (I := Ioc 0 1) (W := W) hY
    (fun i => ⟨lt_of_le_of_ne (hY1 i).1 (hY0 i).symm, (hY1 i).2.le⟩) fun z hz => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨-, h2⟩ := (meet_mem hY1).mp hj
      exact ⟨h2.le, h2.ge.trans (FreeCuts.below_le_upto _ _), by unfold line; field_simp; simp⟩
  have h2 : W.image Prod.snd = OracleCount.meetTimes (unitCell Y) k := by
    rw [Finset.image_image]; exact Finset.image_id
  rw [h2] at h1; exact h1

/-! ### Almost surely a line has at most two observations at integer heights -/

theorem ae_no_three (k : ℕ) : ∀ᵐ Y ∂iidLaw uniformLaw k, ∀ i₁ i₂ i₃ : Fin k, i₃ ≠ i₁ → i₃ ≠ i₂ →
    ∀ j₁ j₂ j₃ : ℕ, j₁ ≠ j₂ → (Y i₃ - Y i₁)*((j₂:ℝ) - j₁) ≠ (Y i₂ - Y i₁)*((j₃:ℝ) - j₁) := by
  have hac : iidLaw uniformLaw k ≪ (volume : Measure (Fin k → ℝ)) := by
    rw [OracleCount.iidLaw, volume_pi, uniformLaw, ← Measure.restrict_pi_pi]
    exact Measure.restrict_le_self.absolutelyContinuous
  refine hac.ae_le (?_ : ∀ᵐ Y ∂(volume : Measure (Fin k → ℝ)), _)
  simp only [ae_all_iff]
  intro i₁ i₂ i₃ h1 h2 j₁ j₂ j₃ hj
  let P (i : Fin k) : (Fin k → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let L : (Fin k → ℝ) →ₗ[ℝ] ℝ := ((j₂:ℝ) - j₁) • (P i₃ - P i₁) - ((j₃:ℝ) - j₁) • (P i₂ - P i₁)
  have hL (Y : Fin k → ℝ) : L Y = ((j₂:ℝ) - j₁)*(Y i₃ - Y i₁) - ((j₃:ℝ) - j₁)*(Y i₂ - Y i₁) := by
    simp [L, P]
  have hne : LinearMap.ker L ≠ ⊤ := fun h => by
    have h3 : L (Pi.single i₃ 1) = 0 := LinearMap.mem_ker.mp (h ▸ Submodule.mem_top)
    rw [hL] at h3
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne h1.symm, Pi.single_eq_of_ne h2.symm] at h3
    have h4 : (j₂:ℝ) = j₁ := by linarith
    exact hj (by exact_mod_cast h4.symm)
  rw [ae_iff]
  refine measure_mono_null (fun Y hY => ?_) (Measure.addHaar_submodule volume _ hne)
  simp only [mem_ofPred_eq, not_not, ne_eq] at hY
  change Y ∈ LinearMap.ker L
  rw [LinearMap.mem_ker, hL]; linarith

theorem onGrid_le (hY : Function.Injective Y) (h : ∀ i₁ i₂ i₃ : Fin k, i₃ ≠ i₁ → i₃ ≠ i₂ →
    ∀ j₁ j₂ j₃ : ℕ, j₁ ≠ j₂ → (Y i₃ - Y i₁)*((j₂:ℝ) - j₁) ≠ (Y i₂ - Y i₁)*((j₃:ℝ) - j₁))
    (hd : d ≠ 0) : (onGrid c d Y).ncard ≤ 2 := by
  by_contra h1
  obtain ⟨i₁, i₂, i₃, ⟨j₁, e1⟩, ⟨j₂, e2⟩, ⟨j₃, e3⟩, h12, h13, h23⟩ :=
    (Set.two_lt_ncard_iff (toFinite _)).mp (not_le.mp h1)
  unfold line at e1 e2 e3
  refine h i₁ i₂ i₃ h13.symm h23.symm j₁ j₂ j₃ (fun h2 => ?_) ?_
  · subst h2
    exact h12 (hY (mul_left_cancel₀ hd (by linarith)))
  · rw [← e1, ← e2, ← e3]; ring

end TameBins.FlatPiece
