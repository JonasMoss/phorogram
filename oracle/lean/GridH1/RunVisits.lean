module

public import GridH1.SwingLoss

/-! Visits anywhere in a family of flat runs. -/
open Set Real MeasureTheory Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle
variable {n G Q k K : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ}
  {w H A B lo hi : ℝ} {O : Set ℝ}

theorem RunSelection.split_edges (event : RunEdges X G A B (2*w) H K)
    (part : PartitionOn (OnGrid G) P) {S : Finset ℕ}
    (sel : RunSelection g A B O X P G w H 0 S) :
    ∃ T : Finset ℕ, RunSelection g A B O X P G w H (2*w) T ∧ (S \ T).card ≤ 2*K := by
  rcases sel with hs|⟨l,hl,r,hr,a,C,δ,ha,calm,hL,hR,hlr,kl,kr,height,mesh,depth,hd,hδ,
    flat,osc,sites⟩
  · exact ⟨∅,Or.inl rfl,by simp [hs]⟩
  let T := S.filter fun i : ℕ => 2*w ≤ min ((i:ℝ)/G-l/G) ((r:ℝ)/G-i/G)
  refine ⟨T,Or.inr ⟨l,hl,r,hr,a,C,δ,ha,calm,hL,hR,hlr,kl,kr,height,mesh,depth,hd,hδ,
    flat,osc,?_⟩,?_⟩
  · intro i hi
    obtain ⟨hi,far⟩ := Finset.mem_filter.mp hi
    exact ⟨far,(sites i hi).2⟩
  have cost : n*δ*(2*w) ≤ H := by
    have hw : 0 ≤ w := by
      by_contra! h
      exact (not_lt.mpr hd) (hδ.trans_lt (div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (abs_pos.mpr ha) h) (by norm_num)))
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ
      (Nat.cast_nonneg n)) (by positivity : 0 ≤ 2*w)) ?_
    linarith only [depth,show 0 ≤ (n:ℝ)*|a| *w^2 by positivity]
  refine event P part _ _ δ hL hR hlr kl kr ⟨l,hl,rfl⟩ ⟨r,hr,rfl⟩
    (fun y hy z hz => osc y ⟨hy.1.le,hy.2⟩ z ⟨hz.1.le,hz.2⟩) cost _ ?_
  intro i hi
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨h0,small,_⟩ := sites i hi
  obtain ⟨h1,h2⟩ := le_min_iff.mp h0
  exact ⟨⟨sub_nonneg.mp h1,sub_nonneg.mp h2⟩,
    (lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)).le,small⟩

def RunVisits (f g : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (X : Fin n → ℝ)
    (G Q k K : ℕ) (w H : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ (I : Finset ℕ) (S : ℕ → Finset ℕ),
    (∀ j ∈ I, RunSelection g A B O X P G w H 0 (S j)) →
    ((I.biUnion S).card:ℝ) ≤ I.card*(2*(K:ℝ)+2*Q*k) + 2*Q*(n*lossOf f X P)

theorem RunInteriors.visits (inside : RunInteriors f g A B O X G Q k w H)
    (edge : RunEdges X G A B (2*w) H K) :
    RunVisits f g A B O X G Q k K w H := by
  intro P fit I S sel
  choose! T valid cap using fun j hj => (sel j hj).split_edges edge fit.1
  let F (j : ℕ) := S j \ T j
  have sub : I.biUnion S ⊆ I.biUnion F ∪ I.biUnion T := by
    intro i hi
    obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp hi
    by_cases ht : i ∈ T j
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,ht⟩)
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_sdiff.mpr ⟨h,ht⟩⟩)
  have bound : (I.biUnion F).card ≤ I.card*(2*K) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum cap).trans_eq (by simp))
  have cnt := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add bound le_rfl)))
  push_cast at cnt
  linarith only [cnt,inside P fit I T valid]

theorem run_visits_probability (hf : Dens f g) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) :
    ∃ q T C : ℝ, 0 < q ∧ q ≤ 1 ∧ 1 ≤ T ∧ 0 < C ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    ∀ G Q : ℕ, 0 < G → G ≤ n^2 → 0 < Q → ∀ w H : ℝ, 0 < w →
    2*(Q:ℝ)/G ≤ w → T ≤ H → H^2 = (n:ℝ)/G*Q → ∀ O : Set ℝ,
    (iidLaw (densLaw f) n).real {X | ¬ RunVisits f g A B O X G Q (trialBudget q n)
      (edgeBudget C n G ⌈2*(2*w)*G⌉₊ (logBudget n) (2*H)) w H} ≤ ε := by
  obtain ⟨q,T,hq,hq',hT,prob⟩ := run_interiors_probability hf spot hA hB
  obtain ⟨C,hC,edge⟩ := run_edges_probability hf spot hA hB
  refine ⟨q,T,C,hq,hq',hT,hC,fun ε hε => ?_⟩
  filter_upwards [prob (ε/2) (by positivity),edge (ε/2) (by positivity)]
    with n ev ed G Q hg up hQ w H hw span hh he O
  have := hf.prob
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add (ev G Q hg up hQ w H hw span hh he O)
      (ed G hg up (2*w) H (by linarith))).trans_eq (by ring)))
  intro X bad
  by_contra h
  obtain ⟨h1,h2⟩ := not_or.mp h
  exact bad (RunInteriors.visits (not_not.mp h1) (not_not.mp h2))

end OracleCount.GridH1
