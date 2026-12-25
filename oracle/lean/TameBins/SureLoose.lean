module

public import TameBins.SureLlnRows
public import TameBins.SureRates
public import TameBins.SparseProbMain
import Mathlib.Tactic

/-!
# Few observations outside of the calm blocks, off a rare event

A block is calm if some counts at all distances are not too large. `GoodTo` asks this only up to the
distance `R`. Then the number of points in blocks that are not calm changes by at most a power of `R`
if one observation changes, so `lift` applies (`loose_rare`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount
open TameBins.Sparse TameBins.Sparse.Prob
open TameBins.Profile.Lln

variable {n B M T K R j : ℕ} {ν : Measure ℝ} {Y μ₀ ε : ℝ} {Ξ Ξ' : Set ℝ}

/-- `Good` with the conditions up to the distance `R` only. -/
structure GoodTo (Ξ : Set ℝ) (B M T K : ℕ) (μ₀ : ℝ) (R j : ℕ) : Prop where
  gap : ∃ i < M, num Ξ (Ioo (j * T + i * (B + 3)) (j * T + i * (B + 3) + (B + 3))) = 0 ∧
    ∀ a : ℝ, 0 ≤ a → (j * T + i * (B + 3) : ℝ) - R ≤ a → a ≤ j * T + i * (B + 3) →
      (num Ξ (Icc a (j * T + i * (B + 3))) : ℝ) ≤ 3 / 2 * (j * T + i * (B + 3) - a) + B
  some₁ : 1 ≤ num Ξ (Ico (j * T + T / 4) (j * T + T / 2))
  some₂ : 1 ≤ num Ξ (Ico (j * T + T / 2) (j * T + 3 * T / 4))
  few : ∀ u : ℝ, 0 ≤ u → u ≤ R → (num Ξ (Icc (j * T) (j * T + u)) : ℝ) ≤ K + 2 * u
  apart : ∀ ξ ∈ Ξ ∩ Icc (j * T : ℝ) (j * T + 2 * T), ∀ η ∈ Ξ ∩ Icc (j * T : ℝ) (j * T + 2 * T),
    ξ ≠ η → ∀ k : ℤ, μ₀ < |ξ - η - k / 2|

def CalmTo (Ξ : Set ℝ) (ε Y : ℝ) (B M T K : ℕ) (μ₀ : ℝ) (R j : ℕ) : Prop :=
  Inner ε Y T j ∧ Inner ε Y T (j + 1) ∧ GoodTo Ξ B M T K μ₀ R j ∧ GoodTo Ξ B M T K μ₀ R (j + 1) ∧
    GoodTo Ξ B M T K μ₀ R (j + 2)

theorem GoodTo.of (h : Good Ξ B M T K μ₀ j) : GoodTo Ξ B M T K μ₀ R j := by
  obtain ⟨⟨i, h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  exact ⟨⟨i, h1, h2, fun a ha _ => h3 a ha⟩, h4, h5, fun u hu _ => h6 u hu, h7⟩

theorem CalmTo.of (h : Calm Ξ ε Y B M T K μ₀ j) : CalmTo Ξ ε Y B M T K μ₀ R j :=
  ⟨h.1, h.2.1, .of h.2.2.1, .of h.2.2.2.1, .of h.2.2.2.2⟩

/-- The places that `CalmTo` depends on. -/
def range' (T R j : ℕ) : Set ℝ := Icc ((j : ℝ) * T - R) (j * T + 4 * T + R)

theorem num_inter {W I : Set ℝ} (hI : I ⊆ W) (h : Ξ ∩ W = Ξ' ∩ W) : num Ξ I = num Ξ' I := by
  rw [num, num, ← inter_eq_right.2 hI, ← inter_assoc, ← inter_assoc, h]

theorem GoodTo.congr {W : Set ℝ} (hTM : (M : ℝ) * (B + 3) ≤ T)
    (hW : Icc ((j : ℝ) * T - R) (j * T + 2 * T + R) ⊆ W) (h : Ξ ∩ W = Ξ' ∩ W)
    (hG : GoodTo Ξ B M T K μ₀ R j) : GoodTo Ξ' B M T K μ₀ R j := by
  have hT := T.cast_nonneg (α := ℝ)
  have hR := R.cast_nonneg (α := ℝ)
  have key {I : Set ℝ} (hI : I ⊆ Icc ((j : ℝ) * T - R) (j * T + 2 * T + R)) :
      num Ξ' I = num Ξ I := (num_inter (hI.trans hW) h).symm
  obtain ⟨⟨i, h1, h2, h3⟩, h4, h5, h6, h7⟩ := hG
  have hi : ((i : ℝ) + 1) * (B + 3) ≤ T := by
    refine le_trans ?_ hTM
    gcongr; exact_mod_cast h1
  have hi0 : 0 ≤ (i : ℝ) * (B + 3) := by positivity
  rw [add_mul, one_mul] at hi
  refine ⟨⟨i, h1, ?_, fun a ha ha1 ha2 => ?_⟩, ?_, ?_, fun u hu hu1 => ?_, ?_⟩
  · rwa [key fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  · rw [key fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, B.cast_nonneg (α := ℝ)]⟩]
    exact h3 a ha ha1 ha2
  · rwa [key fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  · rwa [key fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  · rw [key fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩]; exact h6 u hu hu1
  · have e : Ξ' ∩ Icc (j * T : ℝ) (j * T + 2 * T) = Ξ ∩ Icc (j * T : ℝ) (j * T + 2 * T) := by
      have hs : Icc (j * T : ℝ) (j * T + 2 * T) ⊆ W :=
        (Icc_subset_Icc (by linarith) (by linarith)).trans hW
      rw [← inter_eq_right.2 hs, ← inter_assoc, ← inter_assoc, h]
    rwa [e]

theorem calmTo_congr (hTM : (M : ℝ) * (B + 3) ≤ T) (h : Ξ ∩ range' T R j = Ξ' ∩ range' T R j) :
    CalmTo Ξ ε Y B M T K μ₀ R j ↔ CalmTo Ξ' ε Y B M T K μ₀ R j := by
  have hT := T.cast_nonneg (α := ℝ)
  have key : ∀ {Ξ Ξ' : Set ℝ}, Ξ ∩ range' T R j = Ξ' ∩ range' T R j →
      CalmTo Ξ ε Y B M T K μ₀ R j → CalmTo Ξ' ε Y B M T K μ₀ R j := by
    rintro Ξ Ξ' h ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3.congr hTM (Icc_subset_Icc le_rfl (by linarith)) h,
      h4.congr hTM (Icc_subset_Icc ?_ ?_) h, h5.congr hTM (Icc_subset_Icc ?_ ?_) h⟩ <;>
      push_cast <;> linarith
  exact ⟨key h, key h.symm⟩

/-! ### Guards make the bound at larger distances -/

theorem num_le_card (Z : Fin n → ℝ) (I : Set ℝ) : num (pts Y Z) I ≤ n := by
  refine (num_le Y Z I).trans ?_
  exact tally_le Z _

theorem quiet_num {Z : Fin n → ℝ} {G N b : ℕ} (h : Quiet Y G R N Z) (hb : b ≤ N) {m : ℕ}
    (hm : R ≤ m) {I : Set ℝ} (hI : I ⊆ Ioc ((b : ℝ) - m - 1) b) :
    (num (pts Y Z) I : ℝ) ≤ 3 / 2 * m + 20 :=
  (Nat.cast_le.2 (ncard_le_ncard (inter_subset_inter_right _ hI)
    ((pts_finite Y Z).inter_of_left _))).trans
      (h b (Finset.mem_range.2 (by omega)) m hm).1

theorem GoodTo.good {Z : Fin n → ℝ} (h : Quiet Y 0 R (2 * n + 1) Z) (hB : 20 ≤ B) (hR : 43 ≤ R)
    (hTM : (M : ℝ) * (B + 3) ≤ T) (hj : j * T + T ≤ n) (hG : GoodTo (pts Y Z) B M T K μ₀ R j) :
    Good (pts Y Z) B M T K μ₀ j := by
  obtain ⟨⟨i, h1, h2, h3⟩, h4, h5, h6, h7⟩ := hG
  have hB' : (20 : ℝ) ≤ B := by exact_mod_cast hB
  have hR' : (43 : ℝ) ≤ R := by exact_mod_cast hR
  refine ⟨⟨i, h1, h2, fun a ha ha1 => ?_⟩, h4, h5, fun u hu => ?_, h7⟩
  · rcases le_or_gt ((j * T + i * (B + 3) : ℝ) - R) a with h8 | h8
    · exact h3 a ha h8 ha1
    have hi : i * (B + 3) ≤ T := by
      have : ((i * (B + 3) : ℕ) : ℝ) ≤ T := by
        refine le_trans ?_ hTM
        push_cast; gcongr
      exact_mod_cast this
    set b := j * T + i * (B + 3) with hb
    have hbr : (j * T + i * (B + 3) : ℝ) = (b : ℕ) := by rw [hb]; push_cast; ring
    rw [hbr] at h8 ha1 ⊢
    set m := ⌊(b : ℝ) - a⌋₊
    have m1 : (m : ℝ) ≤ b - a := Nat.floor_le (by linarith)
    have m2 : (b : ℝ) - a < m + 1 := Nat.lt_floor_add_one _
    have h9 := quiet_num h (b := b) (m := m) (by omega) (Nat.le_floor (by linarith))
      (I := Icc a b) fun x hx => ⟨by linarith [hx.1], hx.2⟩
    linarith
  · rcases le_or_gt u R with h8 | h8
    · exact h6 u hu h8
    have hK := K.cast_nonneg (α := ℝ)
    rcases le_or_gt (n : ℝ) (2 * u) with h9 | h9
    · have : (num (pts Y Z) (Icc (j * T : ℝ) (j * T + u)) : ℝ) ≤ n := by
        exact_mod_cast num_le_card Z _
      linarith
    set m := ⌈u⌉₊
    have m1 : u ≤ m := Nat.le_ceil u
    have m2 : (m : ℝ) < u + 1 := Nat.ceil_lt_add_one hu
    have m3 : m ≤ n := by
      have : (m : ℝ) < n + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have h10 := quiet_num h (b := j * T + m) (m := m) (by omega)
      (by exact_mod_cast h8.le.trans m1) (I := Icc (j * T : ℝ) (j * T + u))
      fun x hx => ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    linarith

/-! ### The count -/

/-- The points of the block `j`. -/
def blk (T j : ℕ) : Set ℝ := Ico (((j : ℝ) + 1) * T) ((j + 2) * T)

theorem blk_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (blk T i) (blk T j) := by
  have hT := T.cast_nonneg (α := ℝ)
  have key : ∀ {i j : ℕ}, i < j → Disjoint (blk T i) (blk T j) := fun {i j} h =>
    Set.disjoint_left.2 fun x h1 h2 => by
      have h3 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      have h4 : ((i : ℝ) + 2) * T ≤ (j + 1) * T :=
        mul_le_mul_of_nonneg_right (by linarith) hT
      linarith [h1.2, h2.1]
  rcases lt_or_gt_of_ne h with h | h
  exacts [key h, (key h).symm]

open Classical in
/-- The points in blocks that are not calm, cut off at `c`. -/
def stat (ε Y : ℝ) (B M T K : ℕ) (μ₀ : ℝ) (R : ℕ) (c : ℝ) (Z : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), if CalmTo (pts Y Z) ε Y B M T K μ₀ R j then 0 else
    min (num (pts Y Z) (blk T j) : ℝ) c

theorem stat_lip (hT : 1 ≤ T) (hTM : (M : ℝ) * (B + 3) ≤ T) {c : ℝ} (hc : 0 ≤ c) :
    Lip (2 * (2 * R + 6 + 1 : ℕ) * c) (stat (n := n) ε Y B M T K μ₀ R c) := by
  classical
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hR := R.cast_nonneg (α := ℝ)
  refine (lip_sum (n := n) (Finset.range (n + 1)) (g := fun j Z =>
    if CalmTo (pts Y Z) ε Y B M T K μ₀ R j then 0 else min (num (pts Y Z) (blk T j) : ℝ) c)
    (fun j _ Z => ?_) hc (range' T R) (fun x => ?_) fun j _ i Z Z' h h1 h2 => ?_).1
  · split_ifs
    exacts [⟨le_rfl, hc⟩, ⟨le_min (Nat.cast_nonneg _) hc, min_le_right _ _⟩]
  · refine card_close fun i hi j hj => ?_
    have h1 := (Finset.mem_filter.1 hi).2
    have h2 := (Finset.mem_filter.1 hj).2
    by_contra h
    have h3 : (i : ℝ) + (2 * R + 6) + 1 ≤ j := by exact_mod_cast not_le.1 h
    have h4 : ((i : ℝ) + (2 * R + 6) + 1) * T ≤ j * T := by gcongr
    have h5 : 2 * (R : ℝ) * 1 ≤ 2 * R * T := by gcongr
    linarith [h1.2, h2.1]
  · have h3 := pts_congr (Y := Y) h h1 h2
    have h4 : num (pts Y Z) (blk T j) = num (pts Y Z') (blk T j) :=
      num_inter (W := range' T R j) (fun x hx => ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩) h3
    simp only [calmTo_congr hTM h3, h4]

theorem num_card (Z : Fin n → ℝ) (I : Set ℝ) [DecidablePred (· ∈ I)] :
    num (pts Y Z) I = ((pts_finite Y Z).toFinset.filter (· ∈ I)).card := by
  rw [num, ← Set.ncard_coe_finset]
  congr 1; ext x; simp

/-- The truncated count is at most the count of `loose_fail`. -/
theorem stat_le (Z : Fin n → ℝ) (c : ℝ) :
    stat ε Y B M T K μ₀ R c Z ≤ num (pts Y Z) (loose (pts Y Z) ε Y B M T K μ₀) := by
  classical
  let P := (pts_finite Y Z).toFinset
  let S := (Finset.range (n + 1)).filter fun j => ¬CalmTo (pts Y Z) ε Y B M T K μ₀ R j
  have h1 : stat ε Y B M T K μ₀ R c Z ≤ ∑ j ∈ S, ((P.filter (· ∈ blk T j)).card : ℝ) := by
    rw [stat, Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h : CalmTo (pts Y Z) ε Y B M T K μ₀ R j
    · simp [h]
    · rw [ite_eq_right h, ite_eq_left h, ← num_card]; exact min_le_left _ _
  refine h1.trans ?_
  have h2 := Finset.card_biUnion (s := S) (t := fun j => P.filter (· ∈ blk T j))
    fun i _ j _ hij => Finset.disjoint_left.2 fun x hx hy =>
      (Set.disjoint_left.1 (blk_disjoint hij)) (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
  rw [← Nat.cast_sum, ← h2, num_card]
  refine Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)
  obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
  refine Finset.mem_filter.2 ⟨hx1, ?_⟩
  rintro ⟨i, hi, hxi⟩
  have : i = j := by
    by_contra hij
    exact (Set.disjoint_left.1 (blk_disjoint (T := T) hij)) hxi hx2
  subst this
  exact (Finset.mem_filter.1 hj).2 (.of hi)

/-- Without long crowded stretches the truncated count has nearly all loose points. -/
theorem le_stat {Z : Fin n → ℝ} (h : Quiet Y 0 R (2 * n + 1) Z) (hB : 20 ≤ B) (hR : 43 ≤ R)
    (hT : 1 ≤ T) (hTR : T ≤ R) (hTM : (M : ℝ) * (B + 3) ≤ T) (hY : Y + 4 * T ≤ n)
    (hY0 : 0 < Y) :
    (num (pts Y Z) (loose (pts Y Z) ε Y B M T K μ₀) : ℝ) ≤
      (3 / 2 * R + 20) + stat ε Y B M T K μ₀ R (3 / 2 * R + 20) Z := by
  classical
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hTR' : (T : ℝ) ≤ R := by exact_mod_cast hTR
  let P := (pts_finite Y Z).toFinset
  let S := (Finset.range (n + 1)).filter fun j => ¬CalmTo (pts Y Z) ε Y B M T K μ₀ R j
  have hblk : ∀ j : ℕ, (j : ℝ) * T ≤ Y → (num (pts Y Z) (blk T j) : ℝ) ≤ 3 / 2 * R + 20 := fun j hj => by
    refine quiet_num h (b := (j + 2) * T) ?_ le_rfl fun x hx => ⟨?_, ?_⟩
    · have : (((j + 2) * T : ℕ) : ℝ) ≤ n := by push_cast; linarith
      have : (j + 2) * T ≤ n := by exact_mod_cast this
      omega
    · push_cast; linarith [hx.1]
    · push_cast; exact hx.2.le
  have h0 : (num (pts Y Z) (Icc 0 T) : ℝ) ≤ 3 / 2 * R + 20 := by
    refine quiet_num h (b := T) ?_ le_rfl fun x hx => ⟨by linarith [hx.1], hx.2⟩
    have : (T : ℝ) ≤ 2 * n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    exact_mod_cast this
  have hcov : (num (pts Y Z) (loose (pts Y Z) ε Y B M T K μ₀) : ℝ) ≤
      num (pts Y Z) (Icc 0 T) + ∑ j ∈ S, (num (pts Y Z) (blk T j) : ℝ) := by
    simp only [num_card]
    rw [← Nat.cast_sum, ← Nat.cast_add]
    refine Nat.cast_le.2 (le_trans (Finset.card_le_card (t := P.filter (· ∈ Icc (0 : ℝ) T) ∪
      S.biUnion fun j => P.filter (· ∈ blk T j)) fun x hx => ?_)
        ((Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_biUnion_le)))
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    have hx3 : x ∈ Ioo 0 Y := ((pts_finite Y Z).mem_toFinset.1 hx1).2
    have h4 := Nat.floor_le (div_nonneg hx3.1.le hT'.le)
    have h5 := Nat.lt_floor_add_one (x / T)
    rw [le_div_iff₀ hT'] at h4
    rw [div_lt_iff₀ hT'] at h5
    rcases hi : ⌊x / T⌋₊ with _ | j
    · rw [hi] at h5; push_cast at h5
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx1, hx3.1.le, by linarith⟩)
    rw [hi] at h4 h5
    push_cast at h4 h5
    have hxj : x ∈ blk T j := ⟨h4, by linarith⟩
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨?_, ?_⟩,
      Finset.mem_filter.2 ⟨hx1, hxj⟩⟩)
    · have h6 : ((j + 1) * T : ℕ) ≤ n := by
        have : (((j + 1) * T : ℕ) : ℝ) ≤ n := by push_cast; linarith [hx3.2]
        exact_mod_cast this
      have := Nat.le_mul_of_pos_right (j + 1) hT
      exact Finset.mem_range.2 (by omega)
    · rintro ⟨c1, c2, c3, c4, c5⟩
      have hb : ∀ i ≤ j + 2, i * T + T ≤ n := fun i hi => by
        have h6 := c2.2
        push_cast at h6
        have h7 : ((i * T + T : ℕ) : ℝ) ≤ n := by
          have : (i : ℝ) ≤ j + 2 := by exact_mod_cast hi
          have : (i : ℝ) * T ≤ (j + 2) * T := by gcongr
          push_cast; linarith [hx3.2]
        exact_mod_cast h7
      exact hx2 ⟨j, ⟨c1, c2, c3.good h hB hR hTM (hb _ (by omega)),
        c4.good h hB hR hTM (hb _ (by omega)), c5.good h hB hR hTM (hb _ le_rfl)⟩, hxj⟩
  refine hcov.trans (add_le_add h0 ?_)
  rw [stat, Finset.sum_filter]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases h1 : CalmTo (pts Y Z) ε Y B M T K μ₀ R j
  · simp [h1]
  rw [ite_eq_right h1, ite_eq_left h1]
  rcases le_or_gt ((j : ℝ) * T) Y with h2 | h2
  · exact le_min le_rfl (hblk j h2)
  · have h3 : num (pts Y Z) (blk T j) = 0 := by
      rw [num, (?_ : pts Y Z ∩ blk T j = ∅), ncard_empty]
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      nlinarith [hx.1.2.2, hx.2.1]
    rw [h3, Nat.cast_zero]; exact le_min le_rfl (by positivity)

theorem guard_big {δ ν' μ : ℝ} (hc : Constants ε B M T K μ₀ ν' μ δ) : 20 ≤ B := by
  by_contra h
  have h1 := hc.guard.2
  obtain ⟨h2, h3⟩ := hc.eps
  have h4 : (B / 2 : ℝ) ≤ (10 : ℕ) := by
    have : (B : ℝ) ≤ 20 := by exact_mod_cast (not_le.1 h).le
    push_cast; linarith
  have h5 := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 2 / 3 by norm_num) (by norm_num) h4
  rw [Real.rpow_natCast] at h5
  have h6 : ε ^ 4 ≤ (1 / 50) ^ 4 := pow_le_pow_left₀ h2.le h3 4
  norm_num at h5 h6
  linarith

/-- **Few points outside of the calm blocks**, off a rare event. -/
theorem loose_rare [IsProbabilityMeasure ν] (hn : 0 < n) (h : Spread ν n Y) {δ ν' μ t : ℝ}
    (hc : Constants ε B M T K μ₀ ν' μ δ) (hn1 : 4 * (B + 3 : ℝ) ^ 2 ≤ n) (hY : 0 < Y)
    (hR : 43 ≤ R) (hTR : T ≤ R) (hYn : Y + 4 * T ≤ n) (ht : 0 ≤ t)
    (hhalf : ε + (3 / 2 : ℝ) ^ (-(3 * ε * Y)) * Real.exp (ε * Y + 5 / 2 * T) ≤ 1 / 2)
    (hsmall : (3 / 2 * R + 20 : ℝ) + t * (2 * (2 * R + 6 + 1 : ℕ) * (3 / 2 * R + 20)) ≤ ε * Y) :
    (sampleLaw n ν).real {Z | 5 * ε * Y < num (pts Y Z) (loose (pts Y Z) ε Y B M T K μ₀)} ≤
      (2 * n + 2 : ℕ) * (9 / 10) ^ R + 4 * Real.exp (-(t ^ 2 / n)) := by
  obtain ⟨hε, -⟩ := hc.eps
  have hM : (1 : ℝ) ≤ M := by
    have h1 : 0 < M := by rw [hc.sites]; exact Nat.ceil_pos.2 (by positivity)
    exact_mod_cast h1
  have hTM0 : 4 * ((B + 3 : ℝ) * M) ≤ T := by exact_mod_cast hc.block.1
  have hBM : 0 ≤ (B + 3 : ℝ) * M := by positivity
  have hTM : (M : ℝ) * (B + 3) ≤ T := by linarith
  have hT : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := by nlinarith [B.cast_nonneg (α := ℝ)]
    exact_mod_cast this
  set c : ℝ := 3 / 2 * R + 20
  have h1 := lift (P := ν) (p := 1 / 4) (a := 4 * ε * Y) (t := t) hn (by positivity)
    (stat_lip (n := n) (K := K) (μ₀ := μ₀) (ε := ε) (Y := Y) (R := R) hT hTM
      (show 0 ≤ c by positivity)) (by norm_num)
    (lt_of_le_of_lt ((measureReal_mono (fun Z hZ => lt_of_lt_of_le hZ (stat_le Z c))
      (measure_ne_top _ _)).trans ((loose_fail h hc hn1 hY).trans hhalf)) (by norm_num)) ht
  have h2 := quiet_fail (n := n) h 0 R (2 * n + 1)
  refine (measureReal_mono (fun Z hZ => ?_) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add h2 (h1.trans_eq (by ring))))
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt] at hno hZ
  have h3 : _ ≤ c + stat ε Y B M T K μ₀ R c Z :=
    le_stat (K := K) (μ₀ := μ₀) hno.1 (guard_big hc) hR hT hTR hTM hYn hY
  linarith [hno.2]

end TameBins.Sure
