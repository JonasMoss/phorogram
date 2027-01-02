module

public import GridH1.FittedTube
public import GridH1.RunVisits

/-! Apply one occupation bound to the union of the edges of all selected runs. -/
open Set Real MeasureTheory OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle
variable {n G Q k : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ}
  {w H A B : ℝ} {O : Set ℝ}

private theorem internal_knot (part : PartitionOn (OnGrid G) P) {x : ℝ}
    (h : IsKnot P x) (lo : 0 < x) (hi : x < 1) : x ∈ posKnots P := by
  obtain ⟨e,he,b,t⟩ := part.covers x ⟨lo.le,hi⟩
  have eq := b.antisymm (le_of_not_gt fun lt => (not_le.mpr t) (h e he lt))
  exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,eq.symm ▸ lo⟩,eq⟩

theorem RunSelection.anchors (part : PartitionOn (OnGrid G) P)
    (hg : 0 < G) (hA : 0 < A) (hB : B < 1) {S : Finset ℕ}
    (sel : RunSelection g A B O X P G w H 0 S) :
    ∃ T : Finset ℕ, RunSelection g A B O X P G w H (2*w) T ∧
      ∃ Y ⊆ posKnots P, Y.card ≤ 2 ∧ ∀ i ∈ S \ T,
        i < G ∧ (∃ y ∈ Y, |(i:ℝ)/G-y| ≤ 2*w) ∧ |drift X P ((i:ℝ)/G)| ≤ H := by
  rcases sel with hs|⟨l,hl,r,hr,a,C,δ,ha,calm,hL,hR,hlr,kl,kr,height,mesh,depth,hd,hδ,
    flat,osc,sites⟩
  · exact ⟨∅,Or.inl rfl,∅,by simp,by simp,by simp [hs]⟩
  let T := S.filter fun i : ℕ => 2*w ≤ min ((i:ℝ)/G-l/G) ((r:ℝ)/G-i/G)
  have lpos := hA.trans_le hL
  have rend := hR.trans_lt hB
  refine ⟨T,Or.inr ⟨l,hl,r,hr,a,C,δ,ha,calm,hL,hR,hlr,kl,kr,height,mesh,depth,hd,hδ,
    flat,osc,?_⟩,{(l:ℝ)/G,(r:ℝ)/G},?_,?_,?_⟩
  · intro i hi
    obtain ⟨hi,far⟩ := Finset.mem_filter.mp hi
    exact ⟨far,(sites i hi).2⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact internal_knot part kl lpos (hlr.trans rend)
    rw [Finset.mem_singleton.mp hy]
    exact internal_knot part kr (lpos.trans hlr) rend
  · exact (Finset.card_insert_le _ _).trans (by simp)
  intro i hi
  obtain ⟨hi,out⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨h0,small,_⟩ := sites i hi
  obtain ⟨h1,h2⟩ := le_min_iff.mp h0
  have lt := (sub_nonneg.mp h2).trans_lt rend
  refine ⟨by exact_mod_cast (div_lt_one (by positivity)).mp lt,?_,small⟩
  have edge : min ((i:ℝ)/G-l/G) ((r:ℝ)/G-i/G) < 2*w :=
    lt_of_not_ge fun h => out (Finset.mem_filter.mpr ⟨hi,h⟩)
  rcases min_lt_iff.mp edge with e|e
  · exact ⟨_,Finset.mem_insert_self _ _,by rw [abs_of_nonneg h1]; exact e.le⟩
  exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
    by rw [abs_sub_comm,abs_of_nonneg h2]; exact e.le⟩

/-- An affine cost in the number of anchors pays its constant term once.
The scale δ allows a direct application of grid_tube_near_knots. -/
theorem RunInteriors.tube_visits (inside : RunInteriors f g A B O X G Q k w H)
    (hg : 0 < G) (hA : 0 < A) (hB : B < 1) (fit : GridFit f X G P)
    {δ : ℝ} (hd : 0 ≤ δ) {cost : ℝ → ℝ} (mono : Monotone cost)
    (edge : ∀ Y ⊆ posKnots P, ∀ S : Finset ℕ, (∀ i ∈ S, i < G) →
      (∀ i ∈ S, ∃ y ∈ Y, |(i:ℝ)/G-y| ≤ 2*w) →
      (∀ i ∈ S, |drift X P ((i:ℝ)/G)| ≤ H) → (S.card:ℝ)*δ ≤ cost Y.card)
    (I : Finset ℕ) (S : ℕ → Finset ℕ)
    (sel : ∀ j ∈ I, RunSelection g A B O X P G w H 0 (S j)) :
    ((I.biUnion S).card:ℝ)*δ ≤ cost (2*I.card) + 2*Q*(I.card*(k:ℝ) + n*lossOf f X P)*δ := by
  choose! T good Y sub cap near using fun j hj => (sel j hj).anchors fit.1 hg hA hB
  let F := I.biUnion fun j => S j \ T j
  have split : I.biUnion S ⊆ F ∪ I.biUnion T := by
    intro i hi
    obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp hi
    by_cases ht : i ∈ T j
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,ht⟩)
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_sdiff.mpr ⟨h,ht⟩⟩)
  have cnt := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card split).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at cnt
  refine (mul_le_mul_of_nonneg_right cnt hd).trans ?_
  rw [add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (inside P fit I T good) hd)
  have hc : (I.biUnion Y).card ≤ 2*I.card :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum cap).trans_eq (by simp [mul_comm]))
  refine (edge (I.biUnion Y) (Finset.biUnion_subset.mpr sub) F ?_ ?_ ?_).trans
    (mono (by exact_mod_cast hc))
  · intro i hi
    obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp hi
    exact (near j hj i h).1
  · intro i hi
    obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨y,hy,e⟩ := (near j hj i h).2.1
    exact ⟨y,Finset.mem_biUnion.mpr ⟨j,hj,hy⟩,e⟩
  · intro i hi
    obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp hi
    exact (near j hj i h).2.2

/-- A single pair of random bounds works for every family of selected runs
and every minimizer. The interior event is supplied separately. -/
theorem grid_tube_runs {lam : ℝ} (hf : PosDens f g lam) :
    ∃ C B A K M : ℝ, 1 ≤ C ∧ 0 < B ∧ 0 ≤ A ∧ 0 < K ∧ 0 < M ∧
    ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 → ∀ G : ℕ, T ≤ G →
    ∀ (N r c : ℕ) (H : ℝ), 2 ≤ n*width N → 1 ≤ H → n*(lam/G) ≤ H →
    ∃ D Z : (Fin n → ℝ) → ℝ, Integrable D (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ D X) ∧
      (∫ X, D X ∂iidLaw (densLaw f) n) ≤ K*T ∧
      Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      (∫ X, Z X ∂iidLaw (densLaw f) n) ≤ B*(1+log n) +
        2*(2*(c:ℝ)+1)*(A*√T*(3*√((2:ℝ)^(N+1-r)))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ (L R w : ℝ) (O : Set ℝ) (Q k : ℕ),
        0 < L → R < 1 → M*(2*w)+lam/G ≤ c*width N →
        RunInteriors f g L R O X G Q k w H →
        ∀ P, GridFit f X G P → ∀ (I : Finset ℕ) (S : ℕ → Finset ℕ),
        (∀ j ∈ I, RunSelection g L R O X P G w H 0 (S j)) →
        ((I.biUnion S).card:ℝ)*(lam/G) ≤
          (Z X + 2*r*((2*(c:ℝ)+1)*(2*I.card))) * (C*tubeScale n (3*H) (width N)) +
          D X*width N + (D X+n/H)*(lam/G) +
          2*Q*(I.card*(k:ℝ) + D X)*(lam/G) := by
  obtain ⟨C,B,A,K,M,hc,hb,ha,hk,hm,grid⟩ := grid_tube_near_knots hf
  refine ⟨C,B,A,K,M,hc,hb,ha,hk,hm,?_⟩
  intro n T ht hn G hG N r c H depth hh mesh
  obtain ⟨D,Z,i,p,b,j,q,e,ev⟩ := grid n T ht hn G hG N r c H depth hh mesh
  refine ⟨D,Z,i,p,b,j,q,e,?_⟩
  filter_upwards [ev] with X gx L R w O Q k hl hr scale inside P fit I S sel
  have hg : 0 < G := by exact_mod_cast (show (0:ℝ) < G by linarith)
  have cp : 0 < C := by linarith
  have hp : 0 < H := by linarith
  have lp := hf.pos
  let cost (m : ℝ) := (Z X + 2*r*((2*(c:ℝ)+1)*m)) * (C*tubeScale n (3*H) (width N)) +
    D X*width N + (D X+n/H)*(lam/G)
  have mono : Monotone cost := by
    intro x y h
    unfold cost tubeScale
    gcongr
  refine le_trans (inside.tube_visits hg hl hr fit (by positivity) mono
    (fun Y hy => (gx P fit).2 Y hy (2*w) scale) I S sel) ?_
  have loss := (gx P fit).1
  unfold cost
  gcongr

end OracleCount.GridH1
