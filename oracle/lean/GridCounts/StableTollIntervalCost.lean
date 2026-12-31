module
public import GridCounts.StableTollProject
import Mathlib.Tactic

/-! # Charge local savings to starts inside the intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Optimize at the signed price through the interval endpoints. Only
starts between the selected endpoints contribute to the bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y : ℕ → ℝ} {j m a b c d : ℕ} {ι : Type} {I : Finset ι} {f g : ι → ℕ}

theorem tollFamily.cost_sum (h : tollFamily I f g j)
    (hx : Route S l r x j) (ox : BestPath S (fee W id 0) x j)
    (hs : (S ∩ Icc l r).Finite) (v : ℝ) :
    ∃ y m, Route S l r y m ∧ pathCost (fee W id v) y 0 m ≤ pathCost (fee W id v) x 0 j ∧
      ∑ i ∈ I, tollLocal S W x (f i) (g i) v ≤
        ((∑ i ∈ I, (↑(g i-f i):ℝ)) + (tollIndices I f g x y m).card)*|v| := by
  let L (i : ι) := x (f i)
  let U (i : ι) := x (g i)
  have hd := h.disjoint hx
  have hi := h.1
  let P := I.image L ∪ I.image U
  have hl (i) (h : i ∈ I) : L i < U i :=
    hx.mono ((hi i h).1.le.trans (hi i h).2) (hi i h).2 (hi i h).1
  have hp : viaSites P x j := by
    intro p h
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi₀,rfl⟩ := mem_image.mp h
      exact ⟨f i,(hi i hi₀).1.le.trans (hi i hi₀).2,rfl⟩
    obtain ⟨i,hi₀,rfl⟩ := mem_image.mp h
    exact ⟨g i,(hi i hi₀).2,rfl⟩
  obtain ⟨y,m,hy,hpy,hle,ho⟩ := hx.visit_reset_pins hs hp (fee W id v)
  refine ⟨y,m,hy,hle,?_⟩
  let J := tollIndices I f g x y m
  let Y := J.image y
  have hh (i) (h : i ∈ I) : tollLocal S W x (f i) (g i) v ≤
      ((↑(g i-f i):ℝ) + (visitInside Y (L i) (U i)).card) * |v| := by
    obtain ⟨c,hc',he⟩ := hpy (L i) (mem_union_left _ (mem_image_of_mem L h))
    obtain ⟨d,hd',he'⟩ := hpy (U i) (mem_union_right _ (mem_image_of_mem U h))
    have hcd := (hy.mono.le_iff_le hc' hd').mp ((he.trans_lt (hl i h)).trans_eq he'.symm).le
    have ho' : BestPath S (fee W id v) (fun n => y (c+n)) (d-c) := by
      apply ho c d hcd hd'
      intro p hmem
      rw [he,he']
      rcases mem_union.mp hmem with hmem|hmem
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp hmem
        by_cases heq : i = k
        · exact .inl (by rw [heq])
        exact (hd i h k hk heq).elim (fun h => .inr h.le) (fun h => .inl ((hl k hk).trans h).le)
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hmem
      by_cases heq : i = k
      · exact .inr (by rw [heq])
      exact (hd i h k hk heq).elim (fun h => .inr (h.trans (hl k hk)).le) (fun h => .inl h.le)
    have hfg := (hi i h).1.le
    have hgj := (hi i h).2
    have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
      (hx.site (hfg.trans hgj)).2.1 (hx.site hgj).2.2))
    let Z := fun n => y (c+n)
    have hz : Route S (L i) (U i) Z (d-c) :=
      ho'.route he (by simp [Nat.add_sub_of_le hcd,he'])
    have hxy := (ox.restrict hfg hgj).best Z (d-c) he
      (show Z (d-c) = x (f i+(g i-f i)) by rw [Nat.add_sub_of_le hfg]; exact hz.right)
      hz.mem hz.inc
    let X := fun n => x (f i+n)
    have eq : pathCost (fee W id v) X 0 (g i-f i) = pathCost (fee W id v) x (f i) (g i) := by
      simpa only [zero_add,Nat.add_sub_of_le hfg] using pathCost_shift (fee W id v)
        (x:=X) (y:=x) (a:=0) (b:=f i) (m:=g i-f i) (fun n _ => by simp [X])
    have hcount : (↑(d-c):ℝ) ≤ (visitInside Y (L i) (U i)).card := by
      have ht := hy.visit_inside_card hcd hd'
      rw [he,he'] at ht
      refine ht.trans (Nat.cast_le.mpr (card_le_card ?_))
      intro z hz
      obtain ⟨hz,h₁,h₂⟩ := mem_filter.mp hz
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_image_of_mem y (show n ∈ J from
        mem_filter.mpr ⟨hn,i,h,h₁,h₂⟩),h₁,h₂⟩
    change pathCost (fee W id 0) X _ _ ≤ _ at hxy
    change pathCost _ _ _ _ - segmentValue S (L i) (U i) (fee W id v) ≤ _
    rw [← eq,← hz.optimum_cost hf ho',fee_path_price,fee_path_price _ _ v Z]
    linarith only [hxy,
      mul_le_mul_of_nonneg_left (le_abs_self v) (Nat.cast_nonneg (α:=ℝ) (g i-f i)),
      mul_le_mul_of_nonneg_left (neg_le_abs v) (Nat.cast_nonneg (α:=ℝ) (d-c)),
      mul_le_mul_of_nonneg_right hcount (abs_nonneg v)]
  have hsum := sum_le_sum hh
  rw [← sum_mul,sum_add_distrib] at hsum
  have hyc : Y.card ≤ J.card := card_image_le
  exact hsum.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    ((visitInside.sum (L:=L) (U:=U) hd Y).trans (Nat.cast_le.mpr hyc))) (abs_nonneg _))

theorem tollFamily.cost {K : ℕ} (h : tollFamily I f g j) (hK : ∀ i ∈ I, g i ≤ f i + K)
    (hx : Route S l r x j) (ox : BestPath S (fee W id 0) x j)
    (hs : (S ∩ Icc l r).Finite) (v : ℝ) :
    ∃ y m, Route S l r y m ∧ pathCost (fee W id v) y 0 m ≤ pathCost (fee W id v) x 0 j ∧
      ∑ i ∈ I, tollLocal S W x (f i) (g i) v ≤
        ((I.card:ℝ)*K + (tollIndices I f g x y m).card)*|v| := by
  obtain ⟨y,m,hy,hc,hg⟩ := h.cost_sum hx ox hs v
  refine ⟨y,m,hy,hc,hg.trans ?_⟩
  rw [← nsmul_eq_mul,← sum_const]
  gcongr with i hi
  exact Nat.cast_le.mpr (Nat.sub_le_iff_le_add'.mpr (hK i hi))

end OracleCount.GridCone
