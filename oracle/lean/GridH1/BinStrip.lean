module

public import GridH1.StripSites
public import GridH1.StripEvent

/-! Apply the clipped transfer separately in occupied bins. If no marked
observation certifies a bin, the selected jumps are confined to its ends. -/
open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral

variable {n G m : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ} {A B a M b : ℝ}
  {t : ℕ → ℕ} {O : Set ℝ}

/-- Only retain sites in the interior of bins with a certified mean slope. -/
def slopeSites (X : Fin n → ℝ) (P : Bins) (g : ℝ → ℝ) (A B a : ℝ)
    (G L U Q : ℕ) (r : ℝ) : Finset ℕ :=
  (stripSites X P G L U r).filter fun j =>
    L+Q ≤ j ∧ j+Q ≤ U ∧ A ≤ (L:ℝ)/G ∧ (U:ℝ)/G ≤ B ∧ NearSlope g a ((L:ℝ)/G) ((U:ℝ)/G)

private theorem trim_sites {L U Q : ℕ}
    (good : (A ≤ (L:ℝ)/G ∧ (U:ℝ)/G ≤ B) ∧ NearSlope g a ((L:ℝ)/G) ((U:ℝ)/G)) :
    (stripSites X P G L U b).card ≤
      (slopeSites X P g A B a G L U Q b).card + 2*Q := by
  let F := Finset.Ico L (L+Q)
  let R := Finset.Ico (U-Q) U
  have h : stripSites X P G L U b ⊆ slopeSites X P g A B a G L U Q b ∪ (F ∪ R) := by
    intro j hj
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
    by_cases h1 : L+Q ≤ j
    · by_cases h2 : j+Q ≤ U
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,h1,h2,good.1.1,good.1.2,good.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,hu⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hl,by omega⟩))
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (Finset.card_union_le F R).trans ?_
  simp only [F,R,Nat.card_Ico]; omega

set_option maxHeartbeats 600000 in
theorem bin_strip {L U : ℕ} (Q : ℕ) (hl : L ≤ U) (hu : U ≤ G)
    (p : PartitionOn (OnGrid G) P) (hf : Continuous f)
    (hn : 0 < n) (hG : 0 < G) (hi : Function.Injective X) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hM : 0 ≤ M) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hb : 1 ≤ b) (hk : (M+1)*(n/G:ℝ) ≤ b)
    (S : Finset (Fin n)) (loc : ∀ i ∈ S, ⌊X i*G⌋₊ ∈ Finset.Ico L U)
    (hs : ∀ i ∈ S, |drift X P (X i)| ≤ b)
    (cert : ∀ i ∈ S, L+2 ≤ ⌊X i*G⌋₊ → ⌊X i*G⌋₊+2 ≤ U →
      (A ≤ (L:ℝ)/G ∧ (U:ℝ)/G ≤ B) ∧ NearSlope g a ((L:ℝ)/G) ((U:ℝ)/G)) :
    (S.card:ℝ) ≤ 16*b + (2*Q + ((slopeSites X P g A B a G L U Q (4*b)).card:ℝ))*
      ((M+1)*(n/G:ℝ)) + 2*n*(∑ j ∈ Finset.Ico L U, cellErr f X P G j) := by
  let k := (M+1)*(n/G:ℝ)
  let E := ∑ j ∈ Finset.Ico L U, cellErr f X P G j
  have hE : 0 ≤ E := Finset.sum_nonneg fun j _ => cellErr_nonneg _ _ _ _ _
  have hk0 : 0 ≤ k := by unfold k; positivity
  by_cases h : ∃ i ∈ S, L+2 ≤ ⌊X i*G⌋₊ ∧ ⌊X i*G⌋₊+2 ≤ U
  · obtain ⟨i,his,h1,h2⟩ := h
    have hcard := trim_sites (X := X) (P := P) (Q := Q) (b := 4*b) (cert i his h1 h2)
    have hc := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard) hk0
    push_cast at hc
    have hp := strip_transfer_local hl hu p hf hn hG hi hx hM bound hb hk S loc hs
    unfold k at hc
    unfold E at hE
    linarith [mul_nonneg (Nat.cast_nonneg n) hE]
  have edge (I : Finset (Fin n)) (hI : I ⊆ S) (u v : ℕ) (hu' : L ≤ u) (huv : u ≤ v)
      (hv : v ≤ U) (hw : v-u ≤ 2) (he : ∀ i ∈ I, ⌊X i*G⌋₊ ∈ Finset.Ico u v) :
      (I.card:ℝ) ≤ 8*b + n*E := by
    have h1 := strip_transfer_local huv (hv.trans hu) p hf hn hG hi hx hM bound hb hk I he
      (fun i hi => hs i (hI hi))
    have h2 : (stripSites X P G u v (4*b)).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans ((Nat.card_Ico _ _).le.trans hw)
    have h3 : ∑ j ∈ Finset.Ico u v, cellErr f X P G j ≤ E :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hu' hv)
        (fun j _ _ => cellErr_nonneg _ _ _ _ _)
    have h4 := mul_le_mul_of_nonneg_right (show ((stripSites X P G u v (4*b)).card:ℝ) ≤ 2
      by exact_mod_cast h2) hk0
    unfold k at h4
    linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)]
  let c (i : Fin n) := ⌊X i*G⌋₊ < L+2
  have left := edge (S.filter c) (Finset.filter_subset _ _) L (min U (L+2))
    le_rfl (by omega) (by omega) (by omega) (by
      intro i hi
      obtain ⟨his,hc⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (loc i his)).1,
        lt_min (Finset.mem_Ico.mp (loc i his)).2 hc⟩)
  have right := edge (S.filter fun i => ¬c i) (Finset.filter_subset _ _) (max L (U-2)) U
    (by omega) (by omega) le_rfl (by omega) (by
      intro i hi
      obtain ⟨his,hc⟩ := Finset.mem_filter.mp hi
      obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp (loc i his)
      have hh : ¬ ⌊X i*G⌋₊+2 ≤ U := fun he => h ⟨i,his,le_of_not_gt hc,he⟩
      exact Finset.mem_Ico.mpr ⟨by omega,h2⟩)
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ) (Finset.card_filter_add_card_filter_not (s := S) c)
  rw [Nat.cast_add] at he
  have nn := mul_nonneg (show 0 ≤ 2*(Q:ℝ) + (slopeSites X P g A B a G L U Q (4*b)).card by
    positivity) hk0
  unfold E at left right
  unfold k at nn
  linarith

def fullIndices (X : Fin n → ℝ) (G m : ℕ) (t : ℕ → ℕ) : Finset ℕ :=
  (Finset.range m).filter fun i => 0 < sampleMass X ((t i:ℝ)/G) ((t (i+1):ℝ)/G)

theorem fullIndices_le (s : GridSeq P G m t) (hG : 0 < G) :
    (fullIndices X G m t).card ≤ occupied X P := by
  have hg : (0:ℝ) < G := by positivity
  refine Finset.card_le_card_of_injOn (fun i => ((t i:ℝ)/G,(t (i+1):ℝ)/G)) ?_ ?_
  · intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨s.mem i (Finset.mem_range.mp h1),h2⟩
  · intro i hi j hj he
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have eq : t i = t j := by
      have := (div_left_inj₀ hg.ne').mp (congrArg Prod.fst he)
      exact_mod_cast this
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact (s.lt_of_lt h h2.le).ne eq
    · exact (s.lt_of_lt h h1.le).ne eq.symm

def slopeCount (X : Fin n → ℝ) (P : Bins) (g : ℝ → ℝ) (A B a : ℝ)
    (G m : ℕ) (t : ℕ → ℕ) (Q : ℕ) (r : ℝ) : ℝ :=
  ∑ i ∈ fullIndices X G m t, ((slopeSites X P g A B a G (t i) (t (i+1)) Q r).card:ℝ)

theorem full_error (s : GridSeq P G m t) (p : PartitionOn (OnGrid G) P)
    (hf : Continuous f) (hG : 0 < G) :
    ∑ j ∈ fullIndices X G m t, (∑ e ∈ Finset.Ico (t j) (t (j+1)), cellErr f X P G e)
      ≤ lossOf f X P := by
  let J := fullIndices X G m t
  let E (j : ℕ) := ∑ e ∈ Finset.Ico (t j) (t (j+1)), cellErr f X P G e
  change ∑ j ∈ J, E j ≤ lossOf f X P
  refine (Finset.sum_le_sum_of_subset_of_nonneg (show J ⊆ Finset.range m from
    Finset.filter_subset _ _) (fun _ _ _ => Finset.sum_nonneg fun _ _ =>
      cellErr_nonneg _ _ _ _ _)).trans ?_
  let F (j : ℕ) := ∑ e ∈ Finset.range (t j), cellErr f X P G e
  have step (j : ℕ) (hj : j ∈ Finset.range m) : E j = F (j+1) - F j :=
    Finset.sum_Ico_eq_sub _ (s.lt j (Finset.mem_range.mp hj)).le
  rw [Finset.sum_congr rfl step,Finset.sum_range_sub]
  simp only [F,s.last,s.zero,Finset.range_zero,Finset.sum_empty,sub_zero,cellErr_total p hf hG,le_refl]

set_option maxHeartbeats 800000 in
theorem slope_transfer (Q : ℕ) (s : GridSeq P G m t) (p : PartitionOn (OnGrid G) P)
    (hf : Continuous f) (hn : 0 < n) (hG : 0 < G) (hi : Function.Injective X)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hM : 0 ≤ M) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hb : 1 ≤ b) (hk : (M+1)*(n/G:ℝ) ≤ b)
    (S : Finset (Fin n)) (hs : ∀ i ∈ S, |drift X P (X i)| ≤ b)
    (cert : ∀ i ∈ S, ∀ L U : ℕ, ((L:ℝ)/G,(U:ℝ)/G) ∈ P →
      L+2 ≤ ⌊X i*G⌋₊ → ⌊X i*G⌋₊+2 ≤ U →
      (A ≤ (L:ℝ)/G ∧ (U:ℝ)/G ≤ B) ∧ NearSlope g a ((L:ℝ)/G) ((U:ℝ)/G)) :
    let k := (M+1)*(n/G:ℝ)
    (S.card:ℝ) ≤ (16*b + 2*Q*k)*occupied X P + slopeCount X P g A B a G m t Q (4*b)*k +
      2*n*lossOf f X P := by
  intro k
  let J := fullIndices X G m t
  let I (j : ℕ) := S.filter fun i => X i ∈ Ico ((t j:ℝ)/G) ((t (j+1):ℝ)/G)
  have hg : (0:ℝ) < G := by positivity
  have cov : S ⊆ J.biUnion I := by
    intro i his
    obtain ⟨e,he,hin⟩ := p.covers (X i) ⟨(hx i).1.le,(hx i).2⟩
    obtain ⟨j,hj,rfl⟩ := s.all e he
    refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,?_⟩,
      Finset.mem_filter.mpr ⟨his,hin⟩⟩
    rw [sampleMass_card]
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hin⟩⟩)) (by positivity)
  let E (j : ℕ) := ∑ e ∈ Finset.Ico (t j) (t (j+1)), cellErr f X P G e
  have total : ∑ j ∈ J, E j ≤ lossOf f X P := full_error s p hf hG
  have step (j : ℕ) (hj : j ∈ J) :
      ((I j).card:ℝ) ≤ 16*b + 2*Q*k +
        (slopeSites X P g A B a G (t j) (t (j+1)) Q (4*b)).card*k + 2*n*E j := by
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hu := (s.le_of_le (Nat.le_refl (j+1)) hj').trans
      ((s.le_of_le hj' le_rfl).trans_eq s.last)
    rw [add_assoc (16*b),← add_mul]
    refine bin_strip Q (s.lt j hj').le hu p hf hn hG hi hx hM bound hb hk (I j) ?_
      (fun i h => hs i (Finset.mem_filter.mp h).1)
      (fun i h => cert i (Finset.mem_filter.mp h).1 _ _ (s.mem j hj'))
    intro i h
    have h1 := (Finset.mem_filter.mp h).2
    exact Finset.mem_Ico.mpr ⟨Nat.le_floor ((div_le_iff₀ hg).mp h1.1),
      (Nat.floor_lt (mul_nonneg (hx i).1.le hg.le)).mpr ((lt_div_iff₀ hg).mp h1.2)⟩
  have hcard : S.card ≤ ∑ j ∈ J, (I j).card :=
    (Finset.card_le_card cov).trans Finset.card_biUnion_le
  have hreal := (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Nat.cast_sum] at hreal
  refine hreal.trans ((Finset.sum_le_sum step).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.sum_mul,← Finset.mul_sum,mul_comm (J.card:ℝ)]
  have hk0 : 0 ≤ k := by unfold k; positivity
  have hb0 : 0 ≤ b := by linarith
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (fullIndices_le s hG)) (by positivity)) le_rfl)
    (mul_le_mul_of_nonneg_left total (by positivity))

end OracleCount.GridH1
