module
public import GridH1.HeightExcess
public import GridFine.BlockHeights
public import GridH1.StopCell
public import GridH1.Push

/-! Transfer the selected observations in short blocks so every resulting
site has a nearby Calm witness. Only original bin ends are trimmed. -/
open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral GridFine

variable {n G m J Q : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ}
  {A B a M b w : ℝ} {t : ℕ → ℕ} {O : Set ℝ}

def closeSites (X : Fin n → ℝ) (P : Bins) (A B : ℝ) (O : Set ℝ)
    (G L U : ℕ) (r w : ℝ) : Finset ℕ :=
  (Finset.Ico L U).filter fun j => |drift X P ((j:ℝ)/G)| ≤ r ∧
    ∃ y ∈ Icc A B, y ∉ O ∧ |y-(j:ℝ)/G| ≤ w

def certifiedSites (X : Fin n → ℝ) (P : Bins) (f g : ℝ → ℝ) (A B a : ℝ)
    (O : Set ℝ) (G L U Q : ℕ) (r w : ℝ) : Finset ℕ :=
  (heightSites X P f g A B a G L U Q r 1).filter fun j =>
    ∃ y ∈ Icc A B, y ∉ O ∧ |y-(j:ℝ)/G| ≤ w

/-- The charge for each short block can be accounted for by any monotone
potential that increases by at least one on a full block starting at a
selected observation's grid cell. Empty cells can be skipped for free. -/
private theorem close_transfer {L U : ℕ} (hl : L ≤ U) (hu : U ≤ G)
    (p : PartitionOn (OnGrid G) P) (hf : Continuous f)
    (hn : 0 < n) (hG : 0 < G) (hi : Function.Injective X) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hM : 0 ≤ M) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hb : 1 ≤ b) (hk : (M+1)*(n/G:ℝ) ≤ b)
    (hJ : 0 < J) (hw : ((J:ℝ)+2)/G ≤ w)
    (S : Finset (Fin n)) (loc : ∀ i ∈ S, ⌊X i*G⌋₊ ∈ Finset.Ico L U)
    (hs : ∀ i ∈ S, |drift X P (X i)| ≤ b)
    (good : ∀ i ∈ S, SpotAt A B O G ⌊X i*G⌋₊)
    (F : ℕ → ℝ) (mon : Monotone F)
    (jump : ∀ i ∈ S, F ⌊X i*G⌋₊ + 1 ≤ F (⌊X i*G⌋₊+J)) :
    (S.card:ℝ) ≤ 6*b*(1+(F U - F L)) +
      (closeSites X P A B O G L U (4*b) w).card*((M+1)*(n/G:ℝ)) +
      n*(∑ j ∈ Finset.Ico L U, cellErr f X P G j) := by
  have hg : (0:ℝ) < G := by positivity
  have bp : 0 < b := by linarith
  have step (V : ℕ) (lv : L ≤ V) (vu : V ≤ U) (short : V ≤ L+J)
      (R : Finset (Fin n)) (sub : R ⊆ S) (rl : ∀ i ∈ R, ⌊X i*G⌋₊ ∈ Finset.Ico L V) :
      (R.card:ℝ) ≤ 6*b + (closeSites X P A B O G L V (4*b) w).card*((M+1)*(n/G:ℝ)) +
        n*(∑ j ∈ Finset.Ico L V, cellErr f X P G j) := by
    rcases R.eq_empty_or_nonempty with e|⟨i,ri⟩
    · rw [e,Finset.card_empty,Nat.cast_zero]
      have := Finset.sum_nonneg (s := Finset.Ico L V) (fun j _ => cellErr_nonneg f X P G j)
      positivity
    refine (strip_transfer_local lv (vu.trans hu) p hf hn hG hi hx hM bound hb hk R rl
        (fun i r => hs i (sub r))).trans (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity))) le_rfl)
    intro j hj
    obtain ⟨hmem,hd⟩ := Finset.mem_filter.mp hj
    obtain ⟨_,_,z,hz,out,_,near⟩ := good i (sub ri)
    refine Finset.mem_filter.mpr ⟨hmem,hd,z,hz,out,?_⟩
    let e := ⌊X i*G⌋₊
    have le : L ≤ e ∧ e < V := Finset.mem_Ico.mp (rl i ri)
    have lj := Finset.mem_Ico.mp hmem
    have a1 : (e:ℝ) ≤ j+ (J:ℝ) := by exact_mod_cast (show e ≤ j+J by omega)
    have a2 : (j:ℝ) ≤ e+ (J:ℝ) := by exact_mod_cast (show j ≤ e+J by omega)
    have diff : |(e:ℝ)/G - j/G| ≤ (J:ℝ)/G := by
      rw [← sub_div,abs_div,abs_of_pos hg]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hg.le
    refine (abs_sub_le z ((e:ℝ)/G) (j/G)).trans ((add_le_add near diff).trans ?_)
    rwa [← add_div,add_comm]
  rcases le_or_gt U (L+J) with len|len
  · refine (step U hl le_rfl len S Finset.Subset.rfl loc).trans ?_
    have nn := sub_nonneg.mpr (mon hl)
    exact add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) (by linarith)) le_rfl) le_rfl
  obtain ⟨V,lv,short,charge⟩ : ∃ V, L < V ∧ V ≤ L+J ∧
      ((∃ i ∈ S, ⌊X i*G⌋₊ < V) → F L+1 ≤ F V) := by
    by_cases h : ∃ i ∈ S, ⌊X i*G⌋₊ = L
    · obtain ⟨i,hi,eq⟩ := h
      exact ⟨L+J,by omega,le_rfl,fun _ => by simpa only [eq] using jump i hi⟩
    refine ⟨L+1,by omega,by omega,?_⟩
    rintro ⟨i,hi,lt⟩
    exact (h ⟨i,hi,by have := (Finset.mem_Ico.mp (loc i hi)).1; omega⟩).elim
  have vu : V ≤ U := short.trans len.le
  let c (i : Fin n) := ⌊X i*G⌋₊ < V
  have front : ((S.filter c).card:ℝ) ≤ 6*b*(F V - F L) +
      (closeSites X P A B O G L V (4*b) w).card*((M+1)*(n/G:ℝ)) +
      n*(∑ j ∈ Finset.Ico L V, cellErr f X P G j) := by
    rcases (S.filter c).eq_empty_or_nonempty with e|⟨i,hi⟩
    · rw [e,Finset.card_empty,Nat.cast_zero]
      have := Finset.sum_nonneg (s := Finset.Ico L V) (fun j _ => cellErr_nonneg f X P G j)
      have : 0 ≤ F V - F L := sub_nonneg.mpr (mon lv.le)
      positivity
    refine (step V lv.le vu short (S.filter c) (Finset.filter_subset _ _)
      (fun i h => Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (loc i (Finset.mem_filter.mp h).1)).1,
        (Finset.mem_filter.mp h).2⟩)).trans ?_
    have pay := charge ⟨i,Finset.mem_filter.mp hi⟩
    exact add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) (by linarith)) le_rfl) le_rfl
  have back := close_transfer vu hu p hf hn hG hi hx hM bound hb hk hJ hw
    (S.filter fun i => ¬c i)
    (fun i h => Finset.mem_Ico.mpr ⟨le_of_not_gt (Finset.mem_filter.mp h).2,
      (Finset.mem_Ico.mp (loc i (Finset.mem_filter.mp h).1)).2⟩)
    (fun i h => hs i (Finset.mem_filter.mp h).1) (fun i h => good i (Finset.mem_filter.mp h).1)
    F mon (fun i h => jump i (Finset.mem_filter.mp h).1)
  have eq : (closeSites X P A B O G L V (4*b) w).card +
      (closeSites X P A B O G V U (4*b) w).card =
      (closeSites X P A B O G L U (4*b) w).card := by
    have piece (i j : ℕ) (pred : ℕ → Prop) [DecidablePred pred] :
        ((Finset.Ico i j).filter pred).card = ∑ u ∈ Finset.Ico i j, if pred u then (1:ℕ) else 0 := by
      simp [Finset.sum_boole]
    unfold closeSites
    rw [piece,piece,piece]
    exact Finset.sum_Ico_consecutive _ lv.le vu
  rw [← Finset.sum_Ico_consecutive _ lv.le vu, ← eq,
    ← Finset.card_filter_add_card_filter_not (s := S) c]
  push_cast
  linarith only [front,back]
termination_by U-L
decreasing_by omega


private theorem close_trim {L U : ℕ}
    (good : (A ≤ (L:ℝ)/G ∧ (U:ℝ)/G ≤ B) ∧ NearSlope g a ((L:ℝ)/G) ((U:ℝ)/G)) :
    ((closeSites X P A B O G L U b w).card:ℝ) ≤ 2*Q +
      ((certifiedSites X P f g A B a O G L U Q b w).card:ℝ) +
      G*(∑ j ∈ Finset.Ico L U, cellErr f X P G j) := by
  let F := Finset.Ico L (L+Q)
  let R := Finset.Ico (U-Q) U
  let I := (Finset.Ico L U).filter fun j => ¬ G*cellErr f X P G j < (1:ℝ)^2
  have bad : (I.card:ℝ) ≤ G*(∑ j ∈ Finset.Ico L U, cellErr f X P G j) := by
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (show I ⊆ Finset.Ico L U from Finset.filter_subset _ _)
      (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (cellErr_nonneg _ _ _ _ _)))
    rw [show (I.card:ℝ) = ∑ _j ∈ I, (1:ℝ) by simp]
    exact Finset.sum_le_sum fun j hj => by simpa using le_of_not_gt (Finset.mem_filter.mp hj).2
  have sub : closeSites X P A B O G L U b w ⊆
      (F ∪ R) ∪ certifiedSites X P f g A B a O G L U Q b w ∪ I := by
    intro j hj
    obtain ⟨mem,d,near⟩ := Finset.mem_filter.mp hj
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp mem
    by_cases e : G*cellErr f X P G j < (1:ℝ)^2
    · apply Finset.mem_union_left
      by_cases h1 : L+Q ≤ j
      · by_cases h2 : j+Q ≤ U
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem,d⟩,h1,h2,
              good.1.1,good.1.2,good.2⟩,e⟩,near⟩)
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,hu⟩))
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hl,by omega⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,e⟩)
  have trim : (F ∪ R).card ≤ 2*Q := by
    refine (Finset.card_union_le F R).trans ?_
    simp only [F,R,Nat.card_Ico]; omega
  have z := Nat.cast_le (α := ℝ) |>.mpr ((Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add trim le_rfl)) le_rfl)))
  push_cast at z
  exact z.trans (add_le_add le_rfl bad)

set_option maxHeartbeats 600000 in
private theorem certified_bin {L U : ℕ} (Q : ℕ) (hl : L ≤ U) (hu : U ≤ G)
    (p : PartitionOn (OnGrid G) P) (hf : Continuous f)
    (hn : 0 < n) (hG : 0 < G) (hi : Function.Injective X) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hM : 0 ≤ M) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hb : 1 ≤ b) (hk : (M+1)*(n/G:ℝ) ≤ b)
    (hJ : 0 < J) (hw : ((J:ℝ)+2)/G ≤ w)
    (S : Finset (Fin n)) (good : ∀ i ∈ S, SpotAt A B O G ⌊X i*G⌋₊) (loc : ∀ i ∈ S, ⌊X i*G⌋₊ ∈ Finset.Ico L U)
    (hs : ∀ i ∈ S, |drift X P (X i)| ≤ b)
    (F : ℕ → ℝ) (mon : Monotone F)
    (jump : ∀ i ∈ S, F ⌊X i*G⌋₊ + 1 ≤ F (⌊X i*G⌋₊+J))
    (cert : ∀ i ∈ S, L+2 ≤ ⌊X i*G⌋₊ → ⌊X i*G⌋₊+2 ≤ U →
      (A ≤ (L:ℝ)/G ∧ (U:ℝ)/G ≤ B) ∧ NearSlope g a ((L:ℝ)/G) ((U:ℝ)/G)) :
    (S.card:ℝ) ≤ 16*b + 6*b*(F U - F L) + (2*Q + ((certifiedSites X P f g A B a O G L U Q (4*b) w).card:ℝ))*
      ((M+1)*(n/G:ℝ)) + (M+2)*n*(∑ j ∈ Finset.Ico L U, cellErr f X P G j) := by
  let k := (M+1)*(n/G:ℝ)
  let E := ∑ j ∈ Finset.Ico L U, cellErr f X P G j
  have hE : 0 ≤ E := Finset.sum_nonneg fun j _ => cellErr_nonneg _ _ _ _ _
  have hk0 : 0 ≤ k := by unfold k; positivity
  by_cases h : ∃ i ∈ S, L+2 ≤ ⌊X i*G⌋₊ ∧ ⌊X i*G⌋₊+2 ≤ U
  · obtain ⟨i,his,h1,h2⟩ := h

    have hcard := close_trim (X := X) (P := P) (Q := Q) (b := 4*b) (w := w)
      (O := O) (f := f) (cert i his h1 h2)
    have hc := mul_le_mul_of_nonneg_right hcard hk0
    have ht := close_transfer hl hu p hf hn hG hi hx hM bound hb hk hJ hw S loc hs good F mon jump
    have eq : G*E*k = (M+1)*n*E := by unfold k; field_simp
    unfold k E at eq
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
  have nn := mul_nonneg (show 0 ≤ 2*(Q:ℝ) + (certifiedSites X P f g A B a O G L U Q (4*b) w).card by
    positivity) hk0
  unfold E at left right
  unfold k at nn
  have nn₁ : 0 ≤ 6*b*(F U - F L) := by
    have : 0 ≤ b := by linarith
    have : 0 ≤ F U - F L := sub_nonneg.mpr (mon hl)
    positivity
  have nn₂ := mul_nonneg (mul_nonneg hM (Nat.cast_nonneg n)) hE
  unfold E at nn₂
  linarith


def certifiedCount (X : Fin n → ℝ) (P : Bins) (f g : ℝ → ℝ) (A B a : ℝ)
    (O : Set ℝ) (G m : ℕ) (t : ℕ → ℕ) (Q : ℕ) (r w : ℝ) : ℝ :=
  ∑ i ∈ fullIndices X G m t,
    ((certifiedSites X P f g A B a O G (t i) (t (i+1)) Q r w).card:ℝ)

theorem certified_height {L U j : ℕ} (hp : PartitionOn (OnGrid G) P)
    (hf : Continuous f) (hG : 0 < G) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (he : ((L:ℝ)/G,(U:ℝ)/G) ∈ P)
    (hj : j ∈ certifiedSites X P f g A B a O G L U Q b w) :
    sampleHeight X ((L:ℝ)/G) ((U:ℝ)/G) ≤ M+1 := by
  obtain ⟨x,hx,e⟩ := height_witness hp hf hG one_pos he (Finset.mem_filter.mp hj).1
  obtain ⟨_,hu⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).1).1
  have u : (U:ℝ)/G ≤ 1 := (hp.proper _ he).2.2
  have hu' := hx.2.trans ((grid_le G hu).trans u)
  linarith [bound x ⟨le_trans (by positivity) hx.1,hu'⟩,(abs_lt.mp e).1]

set_option maxHeartbeats 800000 in
theorem certified_transfer_potential (Q : ℕ) {d : ℕ} (hd : 0 < d) (hw : ((d:ℝ)+2)/G ≤ w) (s : GridSeq P G m t) (p : PartitionOn (OnGrid G) P)
    (hf : Continuous f) (hn : 0 < n) (hG : 0 < G) (hi : Function.Injective X)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hM : 0 ≤ M) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hb : 1 ≤ b) (hk : (M+1)*(n/G:ℝ) ≤ b)
    (S : Finset (Fin n)) (good : ∀ i ∈ S, SpotAt A B O G ⌊X i*G⌋₊) (hs : ∀ i ∈ S, |drift X P (X i)| ≤ b)
    (F : ℕ → ℝ) (mon : Monotone F)
    (jump : ∀ i ∈ S, F ⌊X i*G⌋₊ + 1 ≤ F (⌊X i*G⌋₊+d))
    (cert : ∀ i ∈ S, ∀ L U : ℕ, ((L:ℝ)/G,(U:ℝ)/G) ∈ P →
      L+2 ≤ ⌊X i*G⌋₊ → ⌊X i*G⌋₊+2 ≤ U →
      (A ≤ (L:ℝ)/G ∧ (U:ℝ)/G ≤ B) ∧ NearSlope g a ((L:ℝ)/G) ((U:ℝ)/G)) :
    let k := (M+1)*(n/G:ℝ)
    (S.card:ℝ) ≤ (16*b + 2*Q*k)*occupied X P + 6*b*(F G - F 0) +
      certifiedCount X P f g A B a O G m t Q (4*b) w*k + (M+2)*n*lossOf f X P := by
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
      ((I j).card:ℝ) ≤ 16*b + 2*Q*k + 6*b*(F (t (j+1)) - F (t j)) +
        (certifiedSites X P f g A B a O G (t j) (t (j+1)) Q (4*b) w).card*k + (M+2)*n*E j := by
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hu := (s.le_of_le (Nat.le_refl (j+1)) hj').trans
      ((s.le_of_le hj' le_rfl).trans_eq s.last)
    have step' := certified_bin (g := g) (a := a) Q (s.lt j hj').le hu p hf hn hG hi hx hM
      bound hb hk hd hw (I j) (fun i h => good i (Finset.mem_filter.mp h).1)
    have loc : ∀ i ∈ I j, ⌊X i*G⌋₊ ∈ Finset.Ico (t j) (t (j+1)) := by
      intro i h
      have h1 := (Finset.mem_filter.mp h).2
      exact Finset.mem_Ico.mpr ⟨Nat.le_floor ((div_le_iff₀ hg).mp h1.1),
        (Nat.floor_lt (mul_nonneg (hx i).1.le hg.le)).mpr ((lt_div_iff₀ hg).mp h1.2)⟩
    have pay := step' loc (fun i h => hs i (Finset.mem_filter.mp h).1) F mon
      (fun i h => jump i (Finset.mem_filter.mp h).1)
      (fun i h => cert i (Finset.mem_filter.mp h).1 _ _ (s.mem j hj'))
    unfold k E
    linarith only [pay]
  have hcard : S.card ≤ ∑ j ∈ J, (I j).card :=
    (Finset.card_le_card cov).trans Finset.card_biUnion_le
  have hreal := (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Nat.cast_sum] at hreal
  refine hreal.trans ((Finset.sum_le_sum step).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum,
    mul_comm (J.card:ℝ)]
  have hk0 : 0 ≤ k := by unfold k; positivity
  have hb0 : 0 ≤ b := by linarith
  have len : ∑ j ∈ J, (F (t (j+1)) - F (t j)) ≤ F G - F 0 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (show J ⊆ Finset.range m from
      Finset.filter_subset _ _) (fun j hj _ => sub_nonneg.mpr (mon
        (s.lt j (Finset.mem_range.mp hj)).le))).trans_eq ?_
    rw [Finset.sum_range_sub (fun i => F (t i)),s.last,s.zero]
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (fullIndices_le s hG)) (by positivity))
    (mul_le_mul_of_nonneg_left len (by positivity)))
    le_rfl) (mul_le_mul_of_nonneg_left total (by positivity))

theorem certified_transfer (Q : ℕ) {d : ℕ} (hd : 0 < d) (hw : ((d:ℝ)+2)/G ≤ w) (s : GridSeq P G m t) (p : PartitionOn (OnGrid G) P)
    (hf : Continuous f) (hn : 0 < n) (hG : 0 < G) (hi : Function.Injective X)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hM : 0 ≤ M) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hb : 1 ≤ b) (hk : (M+1)*(n/G:ℝ) ≤ b)
    (S : Finset (Fin n)) (good : ∀ i ∈ S, SpotAt A B O G ⌊X i*G⌋₊) (hs : ∀ i ∈ S, |drift X P (X i)| ≤ b)
    (cert : ∀ i ∈ S, ∀ L U : ℕ, ((L:ℝ)/G,(U:ℝ)/G) ∈ P →
      L+2 ≤ ⌊X i*G⌋₊ → ⌊X i*G⌋₊+2 ≤ U →
      (A ≤ (L:ℝ)/G ∧ (U:ℝ)/G ≤ B) ∧ NearSlope g a ((L:ℝ)/G) ((U:ℝ)/G)) :
    let k := (M+1)*(n/G:ℝ)
    (S.card:ℝ) ≤ (16*b + 2*Q*k)*occupied X P + 6*b*((G:ℝ)/d) +
      certifiedCount X P f g A B a O G m t Q (4*b) w*k + (M+2)*n*lossOf f X P := by
  have h := certified_transfer_potential Q hd hw s p hf hn hG hi hx hM bound hb hk S good hs
    (fun j => (j:ℝ)/d) (fun i j hij => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hij) (by positivity)) (fun i _ => by
        rw [Nat.cast_add,add_div,div_self (by positivity : (d:ℝ) ≠ 0)]) cert
  simpa only [Nat.cast_zero,zero_div,sub_zero] using h

open OracleCount.Dyadic

/-- Pay for each dyadic probability-time cell containing a selected observation
only once, even when the cell intersects several occupied bins. The dyadic
width ensures a block starting at the observation's grid cell reaches past the
right endpoint of its probability-time cell. -/
theorem certified_transfer_dyadic (Q N : ℕ) {lam : ℝ} {d : ℕ} (hd : 0 < d) (hw : ((d:ℝ)+2)/G ≤ w) (s : GridSeq P G m t) (p : PartitionOn (OnGrid G) P)
    (hf : PosDens f g lam) (depth : width N ≤ lam*((d:ℝ)-1)/G) (hn : 0 < n) (hG : 0 < G) (hi : Function.Injective X)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hM : 0 ≤ M) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hb : 1 ≤ b) (hk : (M+1)*(n/G:ℝ) ≤ b)
    (S : Finset (Fin n)) (good : ∀ i ∈ S, SpotAt A B O G ⌊X i*G⌋₊) (hs : ∀ i ∈ S, |drift X P (X i)| ≤ b)
    (cert : ∀ i ∈ S, ∀ L U : ℕ, ((L:ℝ)/G,(U:ℝ)/G) ∈ P →
      L+2 ≤ ⌊X i*G⌋₊ → ⌊X i*G⌋₊+2 ≤ U →
      (A ≤ (L:ℝ)/G ∧ (U:ℝ)/G ≤ B) ∧ NearSlope g a ((L:ℝ)/G) ((U:ℝ)/G)) :
    let k := (M+1)*(n/G:ℝ)
    (S.card:ℝ) ≤ (16*b + 2*Q*k)*occupied X P + 6*b*(S.image fun i => cellOf N (prim f (X i))).card +
      certifiedCount X P f g A B a O G m t Q (4*b) w*k + (M+2)*n*lossOf f X P := by
  intro k
  let A₀ := S.image fun i => cellOf N (prim f (X i))
  let idx (j : ℕ) := cellOf N (prim f ((j:ℝ)/G))
  let seen (j : ℕ) := A₀.filter fun l => l < idx j
  let F (j : ℕ) := ((seen j).card:ℝ)
  have hg : (0:ℝ) < G := by positivity
  have sub {i j : ℕ} (h : i ≤ j) : seen i ⊆ seen j := by
    exact Finset.monotone_filter_right _ fun _ _ h₀ => lt_of_lt_of_le h₀
      (cellOf_mono _ (hf.mono (grid_le G h)))
  have mon : Monotone F := fun _ _ h => Nat.cast_le.mpr (Finset.card_le_card (sub h))
  have jump (i : Fin n) (hi : i ∈ S) : F ⌊X i*G⌋₊+1 ≤ F (⌊X i*G⌋₊+d) := by
    let u := ⌊X i*G⌋₊
    let z := cellOf N (prim f (X i))
    have hl : (u:ℝ)/G ≤ X i := (div_le_iff₀ hg).mpr
      (Nat.floor_le (mul_nonneg (hx i).1.le hg.le))
    have hr : X i < ((u:ℝ)+1)/G := (lt_div_iff₀ hg).mpr (Nat.lt_floor_add_one _)
    have he : ((u:ℝ)+1)/G ≤ ((u+d:ℕ):ℝ)/G :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hd u) hg.le
    have lm := hf.pos
    have hz : 0 < prim f (X i) := prim_zero.symm.trans_lt (hf.strict (hx i).1)
    have sep : width N ≤ prim f (((u+d:ℕ):ℝ)/G) - prim f (X i) := by
      refine depth.trans (le_trans ?_ (hf.mass_ge (hr.le.trans he)))
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ lm.le
      rw [Nat.cast_add,sub_div,add_div]
      rw [add_div] at hr
      linarith
    have after : z < idx (u+d) := by
      refine lt_of_le_of_ne (cellOf_mono _ (hf.mono (hr.le.trans he))) ?_
      intro e
      have h1 := cellOf_mem (N := N) hz
      have h2 := cellOf_mem (N := N) (hz.trans_le (hf.mono (hr.le.trans he)))
      change cellOf N (prim f (X i)) = cellOf N (prim f (((u+d:ℕ):ℝ)/G)) at e
      rw [← e] at h2
      linarith only [h1.1,h2.2,sep,right_sub_left N (cellOf N (prim f (X i)))]
    have inc : seen u ⊂ seen (u+d) := by
      refine ⟨sub (Nat.le_add_right _ _),fun h => ?_⟩
      have mem : z ∈ seen (u+d) := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hi,after⟩
      exact (Finset.mem_filter.mp (h mem)).2.not_ge (cellOf_mono _ (hf.mono hl))
    unfold F
    exact_mod_cast Nat.succ_le_of_lt (Finset.card_lt_card inc)
  have cost : F G - F 0 ≤ A₀.card :=
    (sub_le_self _ (by unfold F; positivity)).trans
      (Nat.cast_le.mpr (Finset.card_filter_le _ _))
  have bp : 0 < b := by linarith
  refine (certified_transfer_potential Q hd hw s p hf.cont hn hG hi hx hM bound hb hk S
    good hs F mon jump cert).trans ?_
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left cost (by positivity))) le_rfl) le_rfl

end OracleCount.GridH1
