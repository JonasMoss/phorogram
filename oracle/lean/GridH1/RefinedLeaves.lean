module

public import GridH1.GridTube

/-! Two-level occupation estimate. Only failed coarse leaves require fine
descendants, so the fine tree may pay the full depth for each selected leaf. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {n N R : ℕ} {w : Batch} {v : ℝ → ℝ} {H E δ : ℝ} {S : Finset ℕ} {s : ℕ → ℝ}

private theorem fine_tubes (V : Finset ℕ) (vd : ∀ l ∈ V, l < 2^R)
    (hv : HasEnergyOn v 0 1 E) (card : (V.card:ℝ) ≤ 2^(R-N)*E)
    {Z C : ℝ} (hc : 1 ≤ C) (hh : 1 ≤ H)
    (tree : ∀ U : Finset ℕ, (∀ l ∈ U, l < 2^R) →
      (∀ l ∈ U, HasEnergyOn v (left R l) (right R l) 1) →
      ∑ l ∈ U, tubeTime n w v H (left R l) (width R) ≤
        (Z + 2*(nodes R U:ℝ)) * (C*tubeScale n H (width R))) :
    ∑ l ∈ V, tubeTime n w v H (left R l) (width R) ≤ E*width R +
      (Z + 2*((R:ℝ)+1)*(2:ℝ)^(R-N)*E)*(C*tubeScale n H (width R)) := by
  let p l := HasEnergyOn v (left R l) (right R l) 1
  let A := V.filter p
  let B := V.filter fun l => ¬p l
  have eb := hv.failing_card (level_intervals B (fun l hl => vd l (Finset.mem_filter.mp hl).1))
    (fun i => (Finset.mem_filter.mp i.prop).2)
  rw [Fintype.card_coe] at eb
  have bad : ∑ l ∈ B, tubeTime n w v H (left R l) (width R) ≤ E*width R := by
    refine (Finset.sum_le_card_nsmul _ _ (width R) (fun _ _ => tubeTime_le (width_pos R).le)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right eb (width_pos R).le
  have na : nodes R A ≤ (R+1)*V.card := by
    unfold nodes
    refine (Finset.sum_le_sum (g := fun _ => V.card) fun i _ =>
      Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_eq ?_
    simp
  have cp : 0 < C := by linarith
  have hp : 0 < H := by linarith
  rw [← Finset.sum_filter_add_sum_filter_not V p,add_comm]
  refine add_le_add bad ((tree A (fun l hl => vd l (Finset.mem_filter.mp hl).1)
    (fun l hl => (Finset.mem_filter.mp hl).2)).trans ?_)
  refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by unfold tubeScale; positivity)
  have na' := (Nat.cast_le (α := ℝ)).mpr na
  push_cast at na'
  linarith only [na',mul_le_mul_of_nonneg_left card (by positivity : 0 ≤ (R:ℝ)+1)]

private theorem descendants_card (F : Finset ℕ) (ef : (F.card:ℝ) ≤ E) :
    (((Finset.range (2^R)).filter fun l => l / 2^(R-N) ∈ F).card:ℝ) ≤ 2^(R-N)*E := by
  let d := 2^(R-N)
  have sub : ((Finset.range (2^R)).filter fun l => l/d ∈ F) ⊆
      (Finset.range d ×ˢ F).image (fun z => z.1+d*z.2) := by
    intro l hl
    exact Finset.mem_image.mpr ⟨(l%d,l/d),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by unfold d; positivity)),(Finset.mem_filter.mp hl).2⟩,
      Nat.mod_add_div _ _⟩
  have card := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_product,Finset.card_range] at card
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ef (by positivity))
  exact_mod_cast card

/-- Coarse leaves that pass the energy test are charged to the anchor tree.
Every descendant of a failed coarse leaf is charged to the unanchored tree
or, if the energy test still fails, to the fine discarded volume. -/
theorem SeparatedTimes.refined_volume_bound (h : SeparatedTimes S s δ) (sz : w.1 = n)
    (hh : 1 ≤ H) (mesh : (n:ℝ)*δ ≤ H) (hv : HasEnergyOn v 0 1 E)
    (hit : ∀ i ∈ S, |before w (s i) - n*s i - √(n:ℝ)*v (s i)| ≤ H)
    {W : Finset ℕ} (valid : ∀ l ∈ W, l < 2^N)
    (cover : ∀ i ∈ S, ∀ x ∈ Ioc (s i) (s i+δ), cellOf N x ∈ W)
    (nr : N ≤ R) {Z C : ℝ} (hc : 1 ≤ C)
    (tree : ∀ U : Finset ℕ, (∀ l ∈ U, l < 2^R) →
      (∀ l ∈ U, HasEnergyOn v (left R l) (right R l) 1) →
      ∑ l ∈ U, tubeTime n w v (3*H) (left R l) (width R) ≤
        (Z + 2*(nodes R U:ℝ)) * (C*tubeScale n (3*H) (width R))) :
    ∃ A ⊆ W, (∀ l ∈ A, HasEnergyOn v (left N l) (right N l) 1) ∧
      (S.card:ℝ)*δ ≤ (∑ l ∈ A, tubeTime n w v (3*H) (left N l) (width N)) +
        (E*width R + (Z + 2*((R:ℝ)+1)*(2:ℝ)^(R-N)*E)*(C*tubeScale n (3*H) (width R))) +
        (E+n/H)*δ := by
  obtain ⟨T,sub,card,tube⟩ := h.retain sz hh mesh hv hit
  let p l := HasEnergyOn v (left N l) (right N l) 1
  let A := W.filter p
  let F := W.filter fun l => ¬p l
  let V := (Finset.range (2^R)).filter fun l => l / 2^(R-N) ∈ F
  have vd : ∀ l ∈ V, l < 2^R := fun l hl => Finset.mem_range.mp (Finset.mem_filter.mp hl).1
  have ef := hv.failing_card (level_intervals F (fun l hl => valid l (Finset.mem_filter.mp hl).1))
    (fun i => (Finset.mem_filter.mp i.prop).2)
  rw [Fintype.card_coe] at ef
  have fine := fine_tubes V vd hv (descendants_card (N := N) (R := R) F ef) hc
    (by linarith : 1 ≤ 3*H) tree
  refine ⟨A,Finset.filter_subset _ _,fun l hl => (Finset.mem_filter.mp hl).2,?_⟩
  let I i := Ioc (s i) (s i+δ)
  let J d l := Ioc (left d l) (left d l+width d) ∩
    {x | |before w x - n*x - √(n:ℝ)*v x| ≤ 3*H}
  have dis : (↑T : Set ℕ).PairwiseDisjoint I := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x xi xj
    rcases lt_or_gt_of_ne ne with a|a
    · exact (not_lt.mpr (xi.2.trans (h.gap i (sub hi) j (sub hj) a))) xj.1
    · exact (not_lt.mpr (xj.2.trans (h.gap j (sub hj) i (sub hi) a))) xi.1
  have bound : (⋃ i ∈ T, I i) ⊆ (⋃ l ∈ A, J N l) ∪ (⋃ l ∈ V, J R l) := by
    refine iUnion₂_subset fun i hi x hx => ?_
    have xp := (h.start i (sub hi)).trans_lt hx.1
    have mem (d) : x ∈ J d (cellOf d x) := by
      refine ⟨?_,tube i hi x hx⟩
      rw [show left d (cellOf d x)+width d = right d (cellOf d x) by
        linarith [right_sub_left d (cellOf d x)]]
      exact cellOf_mem xp
    have cw := cover i (sub hi) x hx
    by_cases pass : p (cellOf N x)
    · exact Or.inl (mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨cw,pass⟩,mem N⟩)
    refine Or.inr (mem_iUnion₂.mpr ⟨cellOf R x,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (cellOf_lt xp (hx.2.trans (h.stop i (sub hi)))),?_⟩,mem R⟩)
    rw [cellOf_div (Nat.sub_le R N) xp,show R-(R-N) = N by omega]
    exact Finset.mem_filter.mpr ⟨cw,pass⟩
  have fin (d) (U : Finset ℕ) (val : ∀ l ∈ U, l < 2^d) :
      (⋃ l ∈ U, J d l) ⊆ Ioc (0:ℝ) 1 := by
    refine iUnion₂_subset fun l hl x hx => ⟨(left_nonneg d l).trans_lt hx.1.1,?_⟩
    exact hx.1.2.trans (by linarith [right_sub_left d l,right_le (val l hl)])
  have both := union_subset (fin N A (fun l hl => valid l (Finset.mem_filter.mp hl).1)) (fin R V vd)
  have total := (measureReal_mono (μ := volume) bound
    ((measure_mono both).trans_lt measure_Ioc_lt_top).ne).trans
    ((measureReal_union_le _ _).trans (add_le_add
      (measureReal_biUnion_finset_le A (J N)) ((measureReal_biUnion_finset_le V (J R)).trans fine)))
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_Ioc)
    (fun _ _ => measure_Ioc_lt_top.ne)] at total
  simp [I,Real.volume_real_Ioc_of_le (le_add_of_nonneg_right h.pos.le)] at total
  refine (mul_le_mul_of_nonneg_right card h.pos.le).trans ?_
  rw [show ((T.card:ℝ)+E+n/H)*δ = T.card*δ + (E+n/H)*δ by ring]
  exact add_le_add_left total _

end OracleCount.GridH1
