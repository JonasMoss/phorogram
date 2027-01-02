module

public import GridH1.SparseLimit
public import GridH1.TubeRuns
public import GridH1.FewBandRuns

/-! Split a family of flat runs into edges and interiors. The radius H used
to count small-drift sites is independent of the swing radius R. -/
open Set Real MeasureTheory OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle

variable {n G N c : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ}
  {w H R A B M lam : ℝ} {O : Set ℝ} {S : Finset ℕ}

/-- A common cover for run edges and short probe intervals. -/
theorem nearby_cells {ι : Type*} {Y : Finset ι} {y : ι → ℝ} {τ : ℕ → ℝ}
    (hp : ∀ i ∈ S, 0 < τ i)
    (near : ∀ i ∈ S, ∃ j ∈ Y, 0 < y j ∧ |τ i-y j| ≤ c*width N) :
    (S.image fun i => cellOf N (τ i)).card ≤ (2*c+1)*Y.card := by
  have close {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u-v ≤ c*width N) :
      cellOf N u ≤ cellOf N v+c := by
    have t := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^N)
    rw [mul_assoc,show width N * 2^N = 1 by unfold width; rw [← mul_pow]; norm_num,mul_one] at t
    have z : (cellOf N u:ℝ) < (cellOf N v:ℝ)+c+1 := by
      linarith [(cellOf_spec (N := N) hu).1,(cellOf_spec (N := N) hv).2]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast z)
  let W := Finset.range (2*c+1) ×ˢ Y
  refine (Finset.card_le_card (t := W.image fun z => cellOf N (y z.2)+z.1-c) ?_).trans
    (Finset.card_image_le.trans_eq (by simp [W]))
  intro l hl
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨j,hj,yp,h⟩ := near i hi
  have t := close (hp i hi) yp (abs_le.mp h).2
  have u := close yp (hp i hi) (by linarith [(abs_le.mp h).1])
  exact Finset.mem_image.mpr ⟨(cellOf N (τ i)+c-cellOf N (y j),j),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),hj⟩,by dsimp; omega⟩

theorem edge_cells (hf : PosDens f g lam) (spot : Spot f lam M 0 1)
    (fit : GridFit f X G P) (hg : 0 < G) {Y : Finset ℝ} (sub : Y ⊆ posKnots P)
    (valid : ∀ i ∈ S, 0 < i ∧ i < G)
    (near : ∀ i ∈ S, ∃ y ∈ Y, |(i:ℝ)/G-y| ≤ 2*w) (scale : M*(2*w) ≤ c*width N) :
    (S.image fun i => cellOf N (gridTime f G i)).card ≤ (2*c+1)*Y.card := by
  refine nearby_cells (y := prim f) (fun i hi => ?_) ?_
  · have := (valid i hi).1
    exact prim_zero.symm.le.trans_lt (hf.strict (show 0 < (i:ℝ)/G by positivity))
  intro i hi
  obtain ⟨y,hy,dist⟩ := near i hi
  have ym := posKnots_mem fit.1 (sub hy)
  refine ⟨y,hy,prim_zero.symm.le.trans_lt (hf.strict ym.1),le_trans ?_ scale⟩
  have ix : (i:ℝ)/G ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (valid i hi).2.le)
  have mp : 0 ≤ M := (hf.fpos 0).le.trans (spot.upper 0 ⟨le_rfl,zero_le_one⟩)
  have b := mul_le_mul_of_nonneg_left dist mp
  unfold gridTime
  rcases le_total ((i:ℝ)/G) y with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr (hf.mono e))]
    rw [abs_of_nonpos (sub_nonpos.mpr e)] at b
    linarith [(spot.time hf.cont zero_le_one (by positivity) e ym.2).2]
  rw [abs_of_nonneg (sub_nonneg.mpr (hf.mono e))]
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at b
  linarith [(spot.time hf.cont zero_le_one ym.1.le e ix).2]

def InteriorSite (g : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (X : Fin n → ℝ)
    (P : Bins) (G : ℕ) (w R : ℝ) (i : ℕ) : Prop :=
  ∃ S : Finset ℕ, i ∈ S ∧ RunSelection g A B O X P G w R (2*w) S

theorem SparseCells.runs (hf : PosDens f g lam) (spot : Spot f lam M 0 1)
    (fit : GridFit f X G P) (hg : 0 < G) (hA : 0 < A) (hB : B < 1)
    {b m m' : ℝ} (edge : SparseCells f X G N H b m)
    (interior : ∀ U : Finset ℕ, (∀ i ∈ U, 0 < i ∧ i < G) →
      (∀ i ∈ U, |drift X P ((i:ℝ)/G)| ≤ H) →
      (∀ i ∈ U, InteriorSite g A B O X P G w R i) → (U.card:ℝ) ≤ m')
    (valid : ∀ i ∈ S, 0 < i ∧ i < G)
    (hit : ∀ i ∈ S, |drift X P ((i:ℝ)/G)| ≤ H)
    {I : Finset ℕ} {V : ℕ → Finset ℕ} (cover : S = I.biUnion V)
    (sel : ∀ j ∈ I, RunSelection g A B O X P G w R 0 (V j))
    (scale : M*(2*w) ≤ c*width N) (few : (2*(c:ℝ)+1)*(2*I.card) ≤ b) :
    (S.card:ℝ) ≤ m+m' := by
  choose! T good Y sub cap near using fun j hj => (sel j hj).anchors fit.1 hg hA hB
  let U := S.filter (InteriorSite g A B O X P G w R)
  let W := S \ U
  have ws : W ⊆ S := Finset.sdiff_subset
  have vs := fun i hi => valid i (ws hi)
  have us : U ⊆ S := Finset.filter_subset _ _
  have ui := interior U (fun i hi => valid i (us hi)) (fun i hi => hit i (us hi))
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  have ew : (W.card:ℝ) ≤ m := by
    apply edge P fit W vs (fun i hi => hit i (ws hi))
    have cnt : (I.biUnion Y).card ≤ 2*I.card :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum cap).trans_eq (by simp [mul_comm]))
    have close : ∀ i ∈ W, ∃ y ∈ I.biUnion Y, |(i:ℝ)/G-y| ≤ 2*w := by
      intro i hi
      have h := ws hi
      rw [cover] at h
      obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp h
      have out : i ∉ T j := fun ht => (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨ws hi,_,ht,good j hj⟩)
      obtain ⟨y,hy,d⟩ := (near j hj i (Finset.mem_sdiff.mpr ⟨hv,out⟩)).2.1
      exact ⟨y,Finset.mem_biUnion.mpr ⟨j,hj,hy⟩,d⟩
    have cnt' := (edge_cells hf spot fit hg (Finset.biUnion_subset.mpr sub) vs close scale).trans
      (Nat.mul_le_mul_left _ cnt)
    exact le_trans (by exact_mod_cast cnt') few
  have eq : W.card + U.card = S.card := Finset.card_sdiff_add_card_eq_card us
  rw [← eq,Nat.cast_add]
  exact add_le_add ew ui

end OracleCount.GridH1
