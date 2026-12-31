module
public import GridCounts.StableSlideFree
public import GridCounts.StableSlideTriangle
public import GridCounts.StableFar
import Mathlib.Tactic

/-! # A disputed knot gives a candidate for an endpoint move

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Take the exterior prefix and suffix costs on a smaller grid. A near
optimizer on this grid bounds the gain of every proposed move. A
near optimizer using just one extra knot gives a candidate with
small excess over the exterior optimum.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S T : Set ℝ} {l r D γ : ℝ} {x y : ℕ → ℝ} {W : ℝ → ℝ} {j m i : ℕ}

theorem slide_segment_subset (hf : (T ∩ Icc l r).Finite) (hsub : S ⊆ T)
    (hl : l ∈ S) (hr : r ∈ S) (hlr : l ≤ r) (F : ℝ → ℝ → ℝ) :
    segmentValue T l r F ≤ segmentValue S l r F := by
  obtain ⟨x,j,hx,_,he⟩ := mem_routeCosts.mp
    (segment_min (hf.subset (inter_subset_inter_left _ hsub)) hl hr hlr F).1
  exact (segment_min hf (hsub hl) (hsub hr) hlr F).2
    (mem_routeCosts.mpr ⟨x,j,⟨hx.left,hx.right,fun n hn => hsub (hx.mem n hn),hx.inc⟩,trivial,he⟩)

theorem Route.slide_segment_part (hx : Route T l r x j) (hs : (S ∩ Icc l r).Finite)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ j) (hm : ∀ n, a ≤ n → n ≤ b → x n ∈ S)
    (F : ℝ → ℝ → ℝ) : segmentValue S (x a) (x b) F ≤ pathCost F x a b := by
  let z (n : ℕ) := x (a+n)
  have hz : Route S (x a) (x b) z (b-a) := by
    refine ⟨rfl,by simp [z,Nat.add_sub_of_le hab],fun n hn => hm _ (by omega) (by omega),?_⟩
    intro n hn
    unfold z
    rw [← Nat.add_assoc]
    exact hx.inc _ (by omega)
  have hf := hs.subset (inter_subset_inter_right _ (Icc_subset_Icc
    (hx.site (hab.trans hb)).2.1 (hx.site hb).2.2))
  apply (hz.minimum (P := fun _ _ => True) trivial hf F).2
  refine mem_routeCosts.mpr ⟨z,b-a,hz,trivial,?_⟩
  simpa only [Nat.zero_add,Nat.add_sub_of_le hab] using
    pathCost_shift F (x := z) (y := x) (a := 0) (b := a) (m := b-a) (fun n _ => by simp [z])

theorem turnNear.slide_floor (hf : (T ∩ Icc l r).Finite) (hsub : S ⊆ T)
    (hy : turnNear T l r γ W y m) (hys : Route S l r y m)
    {p : ℝ} (hp : p ∈ T ∩ Icc l r) : slideFloor S l r γ W p (W p) := by
  intro a ha b hb hap hpb
  let F := fee W id 0
  have hl : l ∈ S := hys.left ▸ hys.mem 0 (Nat.zero_le m)
  have hr : r ∈ S := hys.right ▸ hys.mem m le_rfl
  have ha' : a ∈ T ∩ Icc l r := ⟨hsub ha.1,ha.2⟩
  have hb' : b ∈ T ∩ Icc l r := ⟨hsub hb.1,hb.2⟩
  have hs := hf.subset (inter_subset_inter_left _ hsub)
  have hm : segmentValue S l r F ≤ segmentValue T l r F + γ :=
    ((hys.minimum (P := fun _ _ => True) trivial hs F).2
      (mem_routeCosts.mpr ⟨y,m,hys,trivial,rfl⟩)).trans hy.2
  have h₀ := slide_segment_subset
    (hf.subset (inter_subset_inter_right _ (Icc_subset_Icc le_rfl ha.2.2)))
    hsub hl ha.1 ha.2.1 F
  have h₁ := slide_segment_subset
    (hf.subset (inter_subset_inter_right _ (Icc_subset_Icc hb.2.1 le_rfl)))
    hsub hb.1 hr hb.2.2 F
  have h₂ := edgeExcess_nonneg hf (hsub hl) ha' hp hap F
  have h₃ := edgeExcess_nonneg hf (hsub hl) hp hb' hpb F
  have h₄ := segmentValue_triangle hf (hsub hl) (hsub hr) hb' F
  unfold edgeExcess at h₂ h₃
  simp only [slideValue,← fee_slide W hap,← fee_slide W hpb]
  linarith only [hm,h₀,h₁,h₂,h₃,h₄]

theorem turnNear.freeSlide (hD : 0 < D) (hf : (T ∩ Icc l r).Finite) (hsub : S ⊆ T)
    (hx : turnNear T l r γ W x j) (hy : turnNear T l r γ W y m) (hys : Route S l r y m)
    (hi : i+2 ≤ j) (hxS : ∀ n ≤ j, n ≠ i+1 → x n ∈ S)
    (ha : x (i+1)-x i + 3*D/4 ≤ x (i+2)-x (i+1)) (hb : D ≤ x (i+2)-x (i+1)) :
    FreeSlide S l r D γ W (x (i+1)) (W (x (i+1))) (x i) (x (i+2))
      (edgeSlope W (x (i+1)) (x (i+2))) := by
  have h₀ := hx.1.inc i (by omega)
  have h₁ := sub_pos.mp (hD.trans_le hb)
  refine ⟨⟨hxS i (by omega) (by omega),(hx.1.site (by omega : i ≤ j)).2⟩,
    ⟨hxS _ hi (by omega),(hx.1.site hi).2⟩,h₀,ha,hb,?_,?_,
    hy.slide_floor hf hsub hys (hx.1.site (by omega))⟩
  · exact (mul_div_cancel₀ _ (sub_pos.mpr h₁).ne').symm
  · let F := fee W id 0
    have hs := hf.subset (inter_subset_inter_left _ hsub)
    have hleft := hx.1.slide_segment_part hs (Nat.zero_le i) (by omega)
      (fun n _ hn => hxS n (by omega) (by omega)) F
    have hright := hx.1.slide_segment_part hs hi le_rfl
      (fun n hn hn' => hxS n hn' (by omega)) F
    rw [hx.1.left] at hleft
    rw [hx.1.right] at hright
    have hm := slide_segment_subset hf hsub (hys.left ▸ hys.mem 0 (Nat.zero_le m))
      (hys.right ▸ hys.mem m le_rfl) ((hx.1.site hi).2.1.trans (hx.1.site hi).2.2) F
    have hc : pathCost F x 0 j ≤ segmentValue T l r F + γ := hx.2
    rw [← pathCost_add F x (Nat.zero_le (i+2)) hi,
      ← pathCost_add F x (Nat.zero_le (i+1)) (Nat.le_succ (i+1)),pathCost_single,
      ← pathCost_add F x (Nat.zero_le i) (Nat.le_succ i),pathCost_single] at hc
    simp only [slideValue,← fee_slide W h₀,← fee_slide W h₁]
    linarith only [hleft,hright,hm,hc]

theorem turnNear.slideSite (hD : 0 < D) (hf : (T ∩ Icc l r).Finite) (hsub : S ⊆ T)
    (hx : turnNear T l r γ W x j) (hy : turnNear T l r γ W y m) (hys : Route S l r y m)
    (hi : i+2 ≤ j) (hxS : ∀ n ≤ j, n ≠ i+1 → x n ∈ S)
    (ha : x (i+1)-x i ≤ D/4) (hb : D ≤ x (i+2)-x (i+1))
    (hb' : x (i+2)-x (i+1) ≤ 4*D)
    (ht : |edgeTurn W (x i) (x (i+1)) (x (i+2))| ≤ D) :
    SlideSite S l r D γ W (x (i+1)) (W (x (i+1))) (x i) (x (i+2))
      (edgeSlope W (x (i+1)) (x (i+2))) := by
  have hf' := hx.freeSlide hD hf hsub hy hys hi hxS (by linarith only [ha,hb]) hb
  refine hf'.slideSite ha hb' ?_
  have h₀ := hf'.before
  unfold edgeTurn at ht
  rw [abs_sub_comm] at ht
  have h := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h₀.le)
  rw [← abs_of_pos (sub_pos.mpr h₀),← abs_mul,abs_of_pos (sub_pos.mpr h₀),
    sub_mul,show edgeSlope W (x i) (x (i+1))*(x (i+1)-x i) = W (x (i+1))-W (x i) from
      div_mul_cancel₀ _ (sub_pos.mpr h₀).ne',mul_comm (edgeSlope W _ _)] at h
  exact h

end OracleCount.GridCone
