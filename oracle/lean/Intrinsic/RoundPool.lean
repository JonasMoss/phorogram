module

public import Intrinsic.DyadicCuts
public import SharpRisk.GridRisk
import Mathlib.Tactic

/-! A deterministic pool for the priced block construction. Each point
can be straddled by candidates from at most one block. -/

open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Rounding
open GeneralPilot SharpRisk Budget OracleCount.Intrinsic.Dyadic

variable {N m G n J : ℕ} {f g : ℝ → ℝ} {t ε : ℝ}

def edge (G N m J i j : ℕ) :=
  (down G (node N m J i), down G (node N m J j))

def localPool (G N m J : ℕ) : Bins :=
  (((Finset.range (m+1)) ×ˢ (Finset.range (m+1))).filter fun p => p.1 < p.2).image
    fun p => edge G N m J p.1 p.2

def pool (G N m : ℕ) : Bins :=
  (Finset.range N).biUnion (localPool G N m)

theorem mem_local {e : ℝ × ℝ} :
    e ∈ localPool G N m J ↔ ∃ i j, i < j ∧ j ≤ m ∧ edge G N m J i j = e := by
  simp only [localPool,Finset.mem_image,Finset.mem_filter,Finset.mem_product,
    Finset.mem_range_succ_iff,Prod.exists]
  grind

theorem local_card (G N m J : ℕ) : (localPool G N m J).card ≤ (m+1)^2 := by
  unfold localPool
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  simp [pow_two]

theorem local_bounds (hm : 0 < m) (hG : 0 < G) {e : ℝ × ℝ}
    (he : e ∈ localPool G N m J) :
    down G ((J:ℝ)/N) ≤ e.1 ∧ e.2 ≤ down G (((J:ℝ)+1)/N) := by
  obtain ⟨i,j,_,hj,rfl⟩ := mem_local.mp he
  have mono : Monotone (down G) := by
    intro a b hab
    unfold down
    gcongr
  exact ⟨mono (node_ge_first _ _ _ _),mono (node_le_last hm hj _ _)⟩

theorem crossing_bound (hm : 0 < m) (hG : 0 < G) (x : ℝ) :
    (Cuts.crossing (pool G N m) x).card ≤ (m+1)^2 := by
  classical
  by_cases h : (Cuts.crossing (pool G N m) x).Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨he,h1,h2⟩ := Finset.mem_filter.mp he
    obtain ⟨J,_,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hl,hr⟩ := local_bounds hm hG he
    refine (Finset.card_le_card ?_).trans (local_card G N m J)
    intro d hd
    obtain ⟨hd,h3,h4⟩ := Finset.mem_filter.mp hd
    obtain ⟨I,_,hd⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨ha,hb⟩ := local_bounds hm hG hd
    have sep (i j : ℕ) (hij : i < j) :
        down G (((i:ℝ)+1)/N) ≤ down G ((j:ℝ)/N) := by
      have : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
      unfold down
      gcongr
    rcases lt_trichotomy I J with h | rfl | h
    · exact ((h4.trans_le (hb.trans (sep I J h))).not_ge (hl.trans h1.le)).elim
    · exact hd
    · exact ((h2.trans_le (hr.trans (sep J I h))).not_ge (ha.trans h3.le)).elim
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
    exact Nat.zero_le _

theorem grid_point {x : ℝ} (hx : x ≤ 1) (n : ℕ) :
    down (Intrinsic.Dyadic.cells n) x ∈ Cuts.points (level n + extra n) ∨ down (Intrinsic.Dyadic.cells n) x = 1 := by
  obtain ⟨j,hj,he⟩ := down_grid (cells_pos n) hx
  rw [he]
  rcases hj.eq_or_lt with rfl | hj
  · exact Or.inr (div_self (by have := cells_pos n; positivity))
  · left
    refine Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,?_⟩
    simp [Intrinsic.Dyadic.cells]

theorem geometry (hN : 0 < N) (hm : 0 < m) (hGm : N*m ≤ Intrinsic.Dyadic.cells n)
    {q : ℕ} (hq : 0 < q) (hblock : N = blocks q n) :
    Cuts.OnGrid n (pool (Intrinsic.Dyadic.cells n) N m) ∧
    (∀ e ∈ pool (Intrinsic.Dyadic.cells n) N m, 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1 ∧
      (e.2-e.1)*(n:ℝ)^(1/3:ℝ) ≤ 2*q) ∧
    ∀ x, (Cuts.crossing (pool (Intrinsic.Dyadic.cells n) N m) x).card ≤ (m+1)^2 := by
  have hG := cells_pos n
  refine ⟨?_,?_,crossing_bound hm hG⟩
  · intro e he
    obtain ⟨J,hJ,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨i,j,hij,hj,rfl⟩ := mem_local.mp he
    exact ⟨grid_point (node_le_one (Finset.mem_range.mp hJ) hm (hij.le.trans hj)) n,
      grid_point (node_le_one (Finset.mem_range.mp hJ) hm hj) n⟩
  intro e he
  obtain ⟨J,hJ,he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨hl,hr⟩ := local_bounds hm hG he
  have hn : (0:ℝ) < N := by positivity
  have hng : (N:ℝ) ≤ Intrinsic.Dyadic.cells n := by exact_mod_cast (Nat.le_mul_of_pos_right N hm).trans hGm
  have hw : e.2 - e.1 ≤ 2/(N:ℝ) := by
    have hu := hr.trans (down_le hG (by positivity))
    have hh := (down_gt hG ((J:ℝ)/N)).trans (one_div_le_one_div_of_le hn hng)
    rw [add_div] at hu
    linarith [show (2:ℝ)/N = 1/N + 1/N by ring]
  have ht : (n:ℝ)^(1/3:ℝ) ≤ N*q := by
    rw [← div_le_iff₀ (by positivity : (0:ℝ) < q),hblock]
    exact Nat.le_ceil _
  obtain ⟨i,j,hij,hj,rfl⟩ := mem_local.mp he
  refine ⟨down_nonneg _ _,down_node hN hm hG hGm J hij,
    (down_le hG (node_nonneg _ _ _ _)).trans (node_le_one (Finset.mem_range.mp hJ) hm hj),?_⟩
  exact (mul_le_mul hw ht (by positivity) (by positivity)).trans_eq (by field_simp)

def rounded (t : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (G N m J : ℕ) :=
  opt (fun i j => roundCost f X G N m J i j + t) m

/-- The rounded dynamic program pays the price on every edge. -/
theorem patch (ht : 0 ≤ t) (f : ℝ → ℝ) (X : Fin n → ℝ)
    (hN : 0 < N) (hm : 0 < m) (hG : 0 < G) (hGm : N*m ≤ G)
    (J j : ℕ) (hj : j ≤ m) :
    ∃ C, Patch (fun _ => True) (down G (node N m J 0)) (down G (node N m J j)) C ∧
      C ⊆ localPool G N m J ∧ n * lossOf f X C + t * C.card ≤
        opt (fun i j => roundCost f X G N m J i j + t) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨∅,patch_empty _,Finset.empty_subset _,by simp [lossOf,opt_zero]⟩
    obtain ⟨i,hi,he⟩ := opt_eq (fun i j => roundCost f X G N m J i j + t) hj0
    obtain ⟨C,hC,hs,hc⟩ := ih i hi (hi.le.trans hj)
    have hlt := down_node hN hm hG hGm J hi
    have hE := Patch.singleton (allowed := fun _ => True) hlt trivial trivial
    have h0 : down G (node N m J 0) ≤ down G (node N m J i) := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact le_rfl
      · exact (down_node hN hm hG hGm J h).le
    refine ⟨_,hC.append hE h0 hlt.le,Finset.union_subset hs
      (Finset.singleton_subset_iff.mpr (mem_local.mpr ⟨i,j,hi,hj,rfl⟩)),?_⟩
    have hcard : ((C ∪ {edge G N m J i j}).card : ℝ) ≤ C.card + 1 := by
      exact_mod_cast Finset.card_union_le _ _
    have hcost : n * lossOf f X {edge G N m J i j} = roundCost f X G N m J i j := by
      rw [lossOf,Finset.sum_singleton]; rfl
    unfold edge at hcard hcost
    rw [hC.lossOf_append hE,mul_add,hcost,he]
    linarith only [hc,mul_le_mul_of_nonneg_left hcard ht]

theorem join (ht : 0 ≤ t) (hf : Continuous f) (X : Fin n → ℝ)
    (hN : 0 < N) (hm : 0 < m) (hG : 0 < G) (hGm : N*m ≤ G) :
    ∃ C, FreePartition C ∧ C ⊆ pool G N m ∧ n * histLoss f X C + t * C.card ≤
      ∑ J ∈ Finset.range N, rounded t f X G N m J := by
  have aux (J : ℕ) (hJ : J ≤ N) :
      ∃ C, Patch (fun _ => True) 0 (down G ((J:ℝ)/N)) C ∧ C ⊆ pool G N m ∧
        n * lossOf f X C + t * C.card ≤ ∑ i ∈ Finset.range J, rounded t f X G N m i := by
    induction J with
    | zero => exact ⟨∅,by simp only [Nat.cast_zero,zero_div,down_zero]; exact patch_empty _,
        Finset.empty_subset _,by simp [lossOf]⟩
    | succ J ih =>
      obtain ⟨C,hC,hs,hc⟩ := ih (Nat.le_of_succ_le hJ)
      obtain ⟨B,hB,hb,hl⟩ := patch ht f X hN hm hG hGm J m le_rfl
      have h1 := (down_node hN hm hG hGm J hm).le
      rw [node_first,node_end N J hm] at hB h1
      refine ⟨C ∪ B,by push_cast; exact hC.append hB (down_nonneg _ _) h1,
        Finset.union_subset hs (fun e he => Finset.mem_biUnion.mpr
          ⟨J,Finset.mem_range.mpr hJ,hb he⟩),?_⟩
      have hcard : ((C ∪ B).card : ℝ) ≤ C.card + B.card := by
        exact_mod_cast Finset.card_union_le _ _
      rw [hC.lossOf_append hB,mul_add,Finset.sum_range_succ]
      unfold rounded at hc ⊢
      linarith only [hc,hl,mul_le_mul_of_nonneg_left hcard ht]
  obtain ⟨C,hC,hs,hc⟩ := aux N le_rfl
  rw [div_self (by positivity : (N:ℝ) ≠ 0),down_one hG] at hC
  have hP : FreePartition C := ⟨hC.proper,hC.knots,hC.sep,hC.covers⟩
  rw [← hP.histLoss_cont X hf] at hc
  exact ⟨C,hP,hs,hc⟩

end OracleCount.Intrinsic.Rounding
