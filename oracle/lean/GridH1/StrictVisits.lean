module

public import GridH1.StrictChain
public import GridH1.VisitBound

/-! A strict fit has an occupied bin next to each knot. Short occupied
bins cost loss. The other endpoints separate into finitely many classes. -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ} {B : Bins}
  {M N lo hi w V : ℝ} {J : ℕ}

private theorem colors (hM : 1 ≤ M) (hN : 1 ≤ N) (hJ : 2*M*N+1 ≤ J)
    (hB : GridFit f X G B) (U : Finset ℝ)
    (gap : ∀ x ∈ U, ∀ y ∈ U, x < y → 1 ≤ 2*M*n*(y-x))
    (hv : ∀ P ⊆ posKnots B, (∀ x ∈ P, ∀ y ∈ P, x < y → N ≤ n*(y-x)) →
      ((P.image (stopCell g w)).card:ℝ) ≤ V) :
    (((posKnots B ∩ U).image (stopCell g w)).card:ℝ) ≤ J*V := by
  have hm : 0 < M := by linarith
  have hj : 0 < J := Nat.cast_pos (α := ℝ) |>.mp (by nlinarith)
  let k (x : ℝ) := ⌊2*M*n*x⌋₊
  let F (j : ℕ) := (posKnots B ∩ U).filter fun x => k x % J = j
  have sub : (posKnots B ∩ U).image (stopCell g w) ⊆
      (Finset.range J).biUnion fun j => (F j).image (stopCell g w) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr (Nat.mod_lt (k x) hj),
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,rfl⟩)⟩
  have b (j : ℕ) (_ : j ∈ Finset.range J) : (((F j).image (stopCell g w)).card:ℝ) ≤ V := by
    refine hv _ (fun x hx => (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).1) ?_
    intro x hx y hy hxy
    obtain ⟨hx,hxj⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hyj⟩ := Finset.mem_filter.mp hy
    obtain ⟨hx,hxu⟩ := Finset.mem_inter.mp hx
    obtain ⟨_,hyu⟩ := Finset.mem_inter.mp hy
    have hx0 := (posKnots_mem hB.1 hx).1
    have h1 : (k x:ℝ) ≤ 2*M*n*x := Nat.floor_le (by positivity)
    have h2 : 2*M*n*x < (k x:ℝ)+1 := Nat.lt_floor_add_one _
    have h3 : (k y:ℝ) ≤ 2*M*n*y := Nat.floor_le (by have := hx0.trans hxy; positivity)
    have h4 : 2*M*n*y < (k y:ℝ)+1 := Nat.lt_floor_add_one _
    have lt : k x < k y := by exact_mod_cast (show (k x:ℝ) < k y by linarith [gap x hxu y hyu hxy])
    have le : k x + J ≤ k y := by
      by_contra! h
      have eq : k x ≡ k y [MOD J] := hxj.trans hyj.symm
      exact lt.ne (eq.eq_of_abs_lt (by rw [abs_of_nonneg (by omega)]; omega))
    have h5 : (k x:ℝ) + J ≤ k y := by exact_mod_cast le
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*M)
    linarith
  refine (Nat.cast_le.mpr ((Finset.card_le_card sub).trans Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  simpa [nsmul_eq_mul] using Finset.sum_le_sum b

private theorem short_loss (hf : Dens f g) (s : Spot f lo hi 0 1) (hn : 0 < n)
    (hM : 1 ≤ M) (hh : hi ≤ M) {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hp : 0 < sampleMass X l r) (hw : 2*M*n*(r-l) < 1) :
    1 ≤ 2*n*binLossOf f X l r := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := (s.time hf.cont (zero_le_one' ℝ) hl hlr.le hr).2
  simp only [one_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hh
    (sub_nonneg.mpr hlr.le))) hn'.le
  have h3 : 1/2 ≤ n*massErr f X l r := by
    unfold massErr
    linarith [sampleMass_lower hn hp]
  have h4 : (n:ℝ)*(r-l) ≤ 1/2 := by
    linarith [mul_le_mul_of_nonneg_right hM (mul_nonneg hn'.le (sub_nonneg.mpr hlr.le))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (loss_ge hf.cont hlr) (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hlr)]
  apply le_of_mul_le_mul_left _ hn'
  nlinarith only [h4,pow_le_pow_left₀ (by norm_num) h3 2]

/-- At least one bin at each interior knot is occupied. -/
def OccupiedPairs (X : Fin n → ℝ) (G m : ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ i, i+2 ≤ m → 0 < sampleMass X ((k i:ℝ)/G) ((k (i+1):ℝ)/G) ∨
    0 < sampleMass X ((k (i+1):ℝ)/G) ((k (i+2):ℝ)/G)

theorem Unmergeable.occupiedPairs (hf : Continuous f) (hB : GridFit f X G B)
    (hs : Unmergeable f X B) {m : ℕ} {k : ℕ → ℕ} (seq : GridSeq B G m k) :
    OccupiedPairs X G m k := by
  intro i hi
  have hprev := seq.mem i (by omega)
  have he := seq.mem (i+1) (by omega)
  by_contra! h
  have h₁ : (k i:ℝ)/G < (k (i+1):ℝ)/G := (hB.1.proper _ hprev).2.1
  have h₂ : (k (i+1):ℝ)/G < (k (i+2):ℝ)/G := (hB.1.proper _ he).2.1
  have eq := empty_join hf X h₁ h₂
    (le_antisymm h.1 (mass_nonneg X _ _)) (le_antisymm h.2 (mass_nonneg X _ _))
  rw [bin_gain hf h₁ h₂] at eq
  exact (div_pos (mul_pos (sub_pos.mpr (h₁.trans h₂)) (hs _ _ _ hprev he))
    (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂))).ne eq.symm

/-- Adjacent occupancy suffices for the visit estimate. On grids with G ≤ n
there are no bins short enough to incur the loss term. -/
theorem occupied_visits (hf : Dens f g) (s : Spot f lo hi 0 1) (hn : 0 < n)
    (hM : 1 ≤ M) (hh : hi ≤ M) (hN : 1 ≤ N) (hJ : 2*M*N+1 ≤ J)
    (hB : GridFit f X G B) {m : ℕ} {k : ℕ → ℕ} (seq : GridSeq B G m k)
    (hs : OccupiedPairs X G m k)
    (hv : ∀ P ⊆ posKnots B, (∀ x ∈ P, ∀ y ∈ P, x < y → N ≤ n*(y-x)) →
      ((P.image (stopCell g w)).card:ℝ) ≤ V) :
    (((posKnots B).image (stopCell g w)).card:ℝ) ≤
      2*J*V + 4*(if n < G then n*lossOf f X B else 0) := by
  let U := B.filter fun e => 1 ≤ 2*M*n*(e.2-e.1)
  let S := B.filter fun e => 0 < sampleMass X e.1 e.2 ∧ 2*M*n*(e.2-e.1) < 1
  have small : (S.card:ℝ) ≤ 2*(if n < G then n*lossOf f X B else 0) := by
    split
    swap
    · next h =>
      have hG : (0:ℝ) < G := by exact_mod_cast gridFit_pos hB
      have h₁ : (G:ℝ) ≤ n := by exact_mod_cast le_of_not_gt h
      have hempty : S = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun e he => ?_
        obtain ⟨he,_,hw⟩ := Finset.mem_filter.mp he
        obtain ⟨i,hi,rfl⟩ := seq.all _ he
        have h₂ : 1 ≤ (k (i+1):ℝ)-k i := by
          rw [le_sub_iff_add_le,add_comm]; exact_mod_cast seq.lt i hi
        dsimp only at hw
        rw [← sub_div,← mul_div_assoc,div_lt_iff₀ hG,one_mul] at hw
        refine hw.not_ge (h₁.trans ?_)
        calc (n:ℝ) ≤ 2*1*n*1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          _ ≤ 2*M*n*((k (i+1):ℝ)-k i) := by gcongr
      simp [hempty]
    rw [← mul_assoc]
    have aux (e) (he : e ∈ S) : (1:ℝ) ≤ 2*n*binLossOf f X e.1 e.2 := by
      obtain ⟨he,hp,hw⟩ := Finset.mem_filter.mp he
      obtain ⟨hl,hlr,hr⟩ := hB.1.proper _ he
      exact short_loss hf s hn hM hh hl hlr hr hp hw
    have h := Finset.sum_le_sum aux
    rw [Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun e he _ => binLossOf_nonneg (hB.1.proper _ he).2.1.le)
      (by positivity))
  have hm : 0 < M := by linarith
  have left := colors hM hN hJ hB (U.image Prod.fst) (by
    intro x hx y hy hxy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨he,hw⟩ := Finset.mem_filter.mp he
    have hu := (Finset.mem_filter.mp hu).1
    refine hw.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases hB.1.sep _ he _ hu with rfl|h|h <;> linarith [(hB.1.proper _ hu).2.1]) hv
  have right := colors hM hN hJ hB (U.image Prod.snd) (by
    intro x hx y hy hxy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hu,hw⟩ := Finset.mem_filter.mp hu
    have he := (Finset.mem_filter.mp he).1
    refine hw.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases hB.1.sep _ he _ hu with rfl|h|h <;> linarith [(hB.1.proper _ he).2.1]) hv
  let L := posKnots B ∩ U.image Prod.fst
  let R := posKnots B ∩ U.image Prod.snd
  have sub : posKnots B ⊆ L ∪ R ∪ (S.image Prod.fst ∪ S.image Prod.snd) := by
    intro x hx
    have hx0 := (posKnots_mem hB.1 hx).1
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    have hx := Finset.mem_image_of_mem Prod.fst he
    have he := (Finset.mem_filter.mp he).1
    obtain ⟨i,hi,rfl⟩ := seq.all _ he
    cases i with
    | zero => simp [seq.zero] at hx0
    | succ i =>
      have hprev := seq.mem i (by omega)
      rcases hs i (by omega) with o|o
      · by_cases h : 1 ≤ 2*M*n*((k (i+1):ℝ)/G-(k i:ℝ)/G)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨hx,Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨hprev,h⟩,rfl⟩⟩))
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨_,Finset.mem_filter.mpr ⟨hprev,o,lt_of_not_ge h⟩,rfl⟩))
      by_cases h : 1 ≤ 2*M*n*((k (i+2):ℝ)/G-(k (i+1):ℝ)/G)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨hx,Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨he,h⟩,rfl⟩⟩))
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨_,Finset.mem_filter.mpr ⟨he,o,lt_of_not_ge h⟩,rfl⟩))
  have h := Finset.card_le_card (Finset.image_mono (stopCell g w) sub)
  simp only [Finset.image_union] at h
  have h1 := h.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_union_le _ _) ((Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans Finset.card_image_le) (Finset.card_image_le.trans Finset.card_image_le)))))
  have h2 := Nat.cast_le (α := ℝ) |>.mpr h1
  push_cast at h2
  unfold L R at h2
  linarith

theorem strict_visits (hf : Dens f g) (s : Spot f lo hi 0 1) (hn : 0 < n)
    (hM : 1 ≤ M) (hh : hi ≤ M) (hN : 1 ≤ N) (hJ : 2*M*N+1 ≤ J)
    (hB : GridFit f X G B) (hs : Unmergeable f X B)
    (hv : ∀ P ⊆ posKnots B, (∀ x ∈ P, ∀ y ∈ P, x < y → N ≤ n*(y-x)) →
      ((P.image (stopCell g w)).card:ℝ) ≤ V) :
    (((posKnots B).image (stopCell g w)).card:ℝ) ≤ 2*J*V + 4*(n*lossOf f X B) := by
  obtain ⟨m,k,seq⟩ := hB.1.gridSeq (gridFit_pos hB)
  refine (occupied_visits hf s hn hM hh hN hJ hB seq
    (hs.occupiedPairs hf.cont hB seq) hv).trans (add_le_add le_rfl ?_)
  have hl : 0 ≤ lossOf f X B :=
    Finset.sum_nonneg fun e he => binLossOf_nonneg (hB.1.proper _ he).2.1.le
  split
  · exact le_rfl
  · rw [mul_zero]; positivity

end OracleCount.GridH1
