module

public import PhiFinite.SlopesBlocks

/-! # Step 2 on one path

Section 8 of `oracle/notes/phi-law-finite.md`. `path_bound` bounds the sum of the differences of the
slopes of two partitions by second differences, excesses, the number of the blocks without a pin,
and the costs. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh

section
variable {δ γ : ℝ} {W : ℕ → ℝ} {π π' : Finset ℕ} {G Λ N H b z m : ℕ}

theorem block_end {i : ℕ} (hi : i < m/H/b) : (i+1)*(b*H) ≤ m := by
  have h1 : (i+1)*b ≤ m/H := (Nat.mul_le_mul_right b hi).trans (Nat.div_mul_le_self _ _)
  calc (i+1)*(b*H) = (i+1)*b*H := (mul_assoc _ _ _).symm
    _ ≤ m/H*H := Nat.mul_le_mul_right H h1
    _ ≤ m := Nat.div_mul_le_self _ _

/-- The slopes on a set of intervals, with a weight τ in place of Cauchy and Schwarz. -/
theorem rest_bound (hδ : 0 < δ) (W : ℕ → ℝ) (π : Finset ℕ) {X : Finset ℕ}
    (hX : ∀ k ∈ X, k < m/H) {τ : ℝ} (hτ : 0 < τ) :
    ∑ k ∈ X, |cellSlope δ W π (k*H) H| ≤
      δ*(H*X.card)/(4*τ) + τ * tot (cst δ W) π 0 m := by
  set U := X.biUnion fun k => Finset.Ico (k*H) (k*H+H) with hU
  have hd : (X : Set ℕ).PairwiseDisjoint fun k => Finset.Ico (k*H) (k*H+H) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 fun k h1 h2 => ?_
    rw [Finset.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hij with h | h
    · have := Nat.mul_le_mul_right H (show i+1 ≤ j from h)
      rw [Nat.add_mul, one_mul] at this
      omega
    · have := Nat.mul_le_mul_right H (show j+1 ≤ i from h)
      rw [Nat.add_mul, one_mul] at this
      omega
  have hUm : ∀ x ∈ U, x < m := fun x hx => by
    obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.1 hx
    rw [Finset.mem_Ico] at hx
    have h1 : (k+1)*H ≤ m := (Nat.mul_le_mul_right H (hX k hk)).trans (Nat.div_mul_le_self _ _)
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hc : (U.card : ℝ) ≤ H*X.card := by
    have : U.card ≤ X.card*H := Finset.card_biUnion_le_card_mul _ _ _ fun k _ => by
      rw [Nat.card_Ico]; omega
    rw [mul_comm]
    exact_mod_cast this
  have h1 : ∑ k ∈ X, |cellSlope δ W π (k*H) H| ≤ ∑ x ∈ U, δ * |Slp δ W π x| := by
    rw [hU, Finset.sum_biUnion hd]
    refine Finset.sum_le_sum fun k _ => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_pos hδ]
  have h2 := rest_cells hδ W π hUm
  have hF := tot_cst_nonneg (W := W) hδ π 0 m
  set F := tot (cst δ W) π 0 m
  set u := √(δ * U.card)
  set v := √F
  have hu : u^2 = δ * U.card := Real.sq_sqrt (by positivity)
  have hv : v^2 = F := Real.sq_sqrt hF
  have h3 : u*v ≤ u^2/(4*τ) + τ*v^2 := by
    have e : u^2/(4*τ) + τ*v^2 - u*v = (u - 2*τ*v)^2/(4*τ) := by field_simp; ring
    have : 0 ≤ (u - 2*τ*v)^2/(4*τ) := by positivity
    linarith
  rw [hu, hv] at h3
  have h4 : δ * U.card/(4*τ) ≤ δ*(H*X.card)/(4*τ) := by gcongr
  linarith

open scoped Classical in
/-- The blocks that are not good. -/
theorem lost_blocks (hδ : 0 < δ) (hπ : Part π m) (hπ' : Part π' m) (hH : 0 < H) (hb : 0 < b)
    (hΛ : 0 < Λ) (A A' : Set ℕ) (I : Finset ℕ)
    (hI : ∀ i < m/H/b, i ∉ A → i ∉ A' → NoLong δ Λ (b*H) π i → NoLong δ Λ (b*H) π' i → i ∈ I) :
    ((Finset.range (m/H/b) \ I).card : ℝ) ≤
      ∑ i ∈ Finset.range (m/H/b), A.indicator 1 i +
      ∑ i ∈ Finset.range (m/H/b), A'.indicator 1 i +
        12 * (1 / ((Λ*δ/2)^2 * ((b*H : ℕ)*δ)) + 2 / (Λ*δ/2)^3) *
          (tot (cst δ W) π 0 m + tot (cst δ W) π' 0 m) := by
  set J := m/H/b with hJ
  have hB : 0 < b*H := Nat.mul_pos hb hH
  have hJB : J*(b*H) ≤ m := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h]; omega
    · have := block_end (m := m) (H := H) (b := b) (i := J-1) (by omega)
      rwa [Nat.sub_add_cancel h] at this
  have hr : 0 < Λ*δ/2 := by
    have : (0:ℝ) < Λ := Nat.cast_pos.2 hΛ
    positivity
  have long {ρ : Finset ℕ} (hρ : Part ρ m) :
      (((Finset.range J).filter fun i => ¬ NoLong δ Λ (b*H) ρ i).card : ℝ) ≤
        12 * (1 / ((Λ*δ/2)^2 * ((b*H : ℕ)*δ)) + 2 / (Λ*δ/2)^3) * tot (cst δ W) ρ 0 m := by
    refine long_blocks hδ hρ hB hJB hr _ fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    refine ⟨Finset.mem_range.1 h1, ?_⟩
    unfold NoLong at h2
    push Not at h2
    exact h2
  have cnt (S : Set ℕ) : (((Finset.range J).filter fun i => i ∈ S).card : ℝ) =
      ∑ i ∈ Finset.range J, S.indicator 1 i := by
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by simp [Set.indicator_apply]
  have hsub : Finset.range J \ I ⊆ ((Finset.range J).filter (fun i => i ∈ A) ∪
      (Finset.range J).filter (fun i => i ∈ A')) ∪
      ((Finset.range J).filter (fun i => ¬ NoLong δ Λ (b*H) π i) ∪
        (Finset.range J).filter (fun i => ¬ NoLong δ Λ (b*H) π' i)) := fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
    simp only [Finset.mem_union, Finset.mem_filter, h1, true_and]
    by_contra hc
    push Not at hc
    exact h2 (hI i (Finset.mem_range.1 h1) hc.1.1 hc.1.2 hc.2.1 hc.2.2)
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  have h2 : ((Finset.range J \ I).card : ℝ) ≤
      (((Finset.range J).filter fun i => i ∈ A).card : ℝ) +
        ((Finset.range J).filter fun i => i ∈ A').card +
      ((((Finset.range J).filter fun i => ¬ NoLong δ Λ (b*H) π i).card : ℝ) +
        ((Finset.range J).filter fun i => ¬ NoLong δ Λ (b*H) π' i).card) := by exact_mod_cast h1
  rw [cnt, cnt] at h2
  have h3 := long hπ
  have h4 := long hπ'
  rw [mul_add]
  linarith

/-- **Step 2 on one path.** -/
theorem path_bound (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (hγ : 0 < γ) (hγ1 : γ ≤ 1/64)
    (hG : γ/2 ≤ G*δ) (hG1 : G*δ ≤ γ) (hGΛ : 2*G ≤ Λ) (hN : 0 < N) (hΛ : Even Λ) (hH : 0 < H)
    (hb : 0 < b) (hbe : Even b) (hz : 2*z ≤ b) (hZ : 2*N*Λ = z*H) (hπ : Part π m)
    (hπ' : Part π' m) {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m/H), |cellSlope δ (path δ g) π (k*H) H -
        cellSlope δ (path δ g) π' (k*H) H| ≤
      (∑ i ∈ Finset.range (m/H/b), ∑ k ∈ blockCore b z i, second δ (path δ g) t (k*H) H
          (pinL δ γ Λ N (b*H) g i) (pinR δ γ Λ N (b*H) (z*H) g i) +
        b * (tot (cst δ (path δ g)) π 0 m + tot (cst δ (path δ g)) π' 0 m -
          2 * best (cst δ (path δ g)) 0 m + 24*γ*(m/H/b : ℕ)))/(2*t) +
      δ*(H*(b + 2*z*(m/H/b : ℕ) + b*(
        ∑ i ∈ Finset.range (m/H/b), (NoPin δ γ Λ N (i*(b*H))).indicator 1 g +
        ∑ i ∈ Finset.range (m/H/b), (NoPin δ γ Λ N (i*(b*H)+(b*H-z*H))).indicator 1 g +
          12 * (1 / ((Λ*δ/2)^2 * ((b*H : ℕ)*δ)) + 2 / (Λ*δ/2)^3) *
            (tot (cst δ (path δ g)) π 0 m + tot (cst δ (path δ g)) π' 0 m))))/(2*τ) +
      τ * (tot (cst δ (path δ g)) π 0 m + tot (cst δ (path δ g)) π' 0 m) := by
  classical
  have hG0 : 0 < G := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hG; linarith
  set W := path δ g
  set J := m/H/b
  set B := b*H with hBdef
  have hZB : 2*(z*H) ≤ B := by rw [← mul_assoc]; exact Nat.mul_le_mul_right H hz
  have hBe : Even B := hbe.mul_right H
  set I := (Finset.range J).filter fun i => g ∉ NoPin δ γ Λ N (i*B) ∧
    g ∉ NoPin δ γ Λ N (i*B+(B-z*H)) ∧ NoLong δ Λ B π i ∧ NoLong δ Λ B π' i with hIdef
  have hI : ∀ i ∈ I, i < J ∧ g ∉ NoPin δ γ Λ N (i*B) ∧ g ∉ NoPin δ γ Λ N (i*B+(B-z*H)) ∧
      NoLong δ Λ B π i ∧ NoLong δ Λ B π' i := fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    exact ⟨Finset.mem_range.1 h1, h2⟩
  set P := pinL δ γ Λ N B g
  set Q := pinR δ γ Λ N B (z*H) g
  have l (i : ℕ) : i*B + Λ ≤ P i ∧ P i + Λ ≤ i*B + z*H := pinL_mem hN hZ i
  have r (i : ℕ) : i*B + (B-z*H) + Λ ≤ Q i ∧ Q i + Λ ≤ (i+1)*B := pinR_mem hN hZ hZB i
  have hs1 : ∀ i, (i+1)*B = i*B + B := fun i => by rw [Nat.add_mul, one_mul]
  have hY (i k : ℕ) (hk : k ∈ blockCore b z i) : P i + Λ ≤ k*H ∧ k*H + H + Λ ≤ Q i := by
    rw [blockCore, Finset.mem_Ico] at hk
    have h1 := Nat.mul_le_mul_right H hk.1
    have h2 := Nat.mul_le_mul_right H (show k+1 ≤ i*b + (b-z) from hk.2)
    have h3 := l i
    have h4 := r i
    have e1 : (i*b+z)*H = i*B + z*H := by rw [hBdef]; ring
    have e2 : (i*b+(b-z))*H = i*B + (B-z*H) := by
      rw [Nat.add_mul, Nat.sub_mul, mul_assoc]
    rw [e1] at h1
    rw [e2, Nat.add_mul, one_mul] at h2
    omega
  -- the good blocks
  have good := good_cells (W := W) hδ hδ1 hγ hγ1 hG hG1 (show G ≤ Λ by omega) hπ hπ' I P Q
    (fun i _ => by have := l i; have := r i; omega)
    (fun i _ j _ hij => by
      have h1 : (i+1)*B ≤ j*B := Nat.mul_le_mul_right B hij
      have := l j; have := r i; omega)
    (good_pinned hδ hπ hG0 hGΛ hN hΛ hZ hBe hZB I fun i hi =>
      ⟨block_end (hI i hi).1, (hI i hi).2.1, (hI i hi).2.2.1, (hI i hi).2.2.2.1⟩)
    (good_pinned hδ hπ' hG0 hGΛ hN hΛ hZ hBe hZB I fun i hi =>
      ⟨block_end (hI i hi).1, (hI i hi).2.1, (hI i hi).2.2.1, (hI i hi).2.2.2.2⟩)
    (H := H) (n := b) (fun i => (blockCore b z i).image (· * H))
    (fun i _ y hy => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
      exact hY i k hk)
    (fun i _ => Finset.card_image_le.trans (by rw [blockCore, Nat.card_Ico]; omega)) ht.le
  have im (i : ℕ) (f : ℕ → ℝ) : ∑ y ∈ (blockCore b z i).image (· * H), f y =
      ∑ k ∈ blockCore b z i, f (k*H) :=
    Finset.sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hH h
  simp only [im] at good
  set D : ℕ → ℝ := fun k => |cellSlope δ W π (k*H) H - cellSlope δ W π' (k*H) H| with hD
  have hIJ : I ⊆ Finset.range J := Finset.filter_subset _ _
  have hIc : (I.card : ℝ) ≤ J := by
    have := Finset.card_le_card hIJ
    rw [Finset.card_range] at this
    exact Nat.cast_le.2 this
  have sec : ∑ i ∈ I, ∑ k ∈ blockCore b z i, second δ W t (k*H) H (P i) (Q i) ≤
      ∑ i ∈ Finset.range J, ∑ k ∈ blockCore b z i, second δ W t (k*H) H (P i) (Q i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hIJ fun i _ _ => Finset.sum_nonneg fun k hk =>
      second_nonneg hδ (by have := hY i k hk; omega) (by have := hY i k hk; omega) t
  have good' : ∑ i ∈ I, ∑ k ∈ blockCore b z i, D k ≤
      (∑ i ∈ Finset.range J, ∑ k ∈ blockCore b z i, second δ W t (k*H) H (P i) (Q i) +
        b * (tot (cst δ W) π 0 m + tot (cst δ W) π' 0 m - 2 * best (cst δ W) 0 m +
          24*γ*J))/(2*t) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine good.trans (add_le_add sec ?_)
    gcongr
  -- the other intervals
  have hK : ∀ k ∈ restSet b z (m/H) I, k < m/H := fun k hk =>
    Finset.mem_range.1 (Finset.mem_sdiff.1 hk).1
  have b1 := rest_bound hδ W π hK hτ
  have b2 := rest_bound hδ W π' hK hτ
  have b3 : ∑ k ∈ restSet b z (m/H) I, D k ≤
      ∑ k ∈ restSet b z (m/H) I, |cellSlope δ W π (k*H) H| +
        ∑ k ∈ restSet b z (m/H) I, |cellSlope δ W π' (k*H) H| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => abs_sub _ _
  have b4 : ((restSet b z (m/H) I).card : ℝ) ≤
      b + 2*z*J + b*(Finset.range J \ I).card := by
    exact_mod_cast rest_card (K := m/H) hb hz I
  have b5 := lost_blocks (W := W) hδ hπ hπ' hH hb (show 0 < Λ by omega)
    {i | g ∈ NoPin δ γ Λ N (i*B)} {i | g ∈ NoPin δ γ Λ N (i*B+(B-z*H))} I
    fun i hi h1 h2 h3 h4 => Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h1, h2, h3, h4⟩
  have e1 (A : ℕ → Set (ℕ → ℝ)) (i : ℕ) :
      ({i | g ∈ A i} : Set ℕ).indicator (1 : ℕ → ℝ) i = (A i).indicator 1 g := by
    simp [Set.indicator_apply]
  simp only [e1 fun i => NoPin δ γ Λ N (i*B), e1 fun i => NoPin δ γ Λ N (i*B+(B-z*H))] at b5
  have b6 := sum_split (K := m/H) hz I (f := D) fun k => abs_nonneg _
  refine b6.trans ?_
  have b7 : δ*(H*(restSet b z (m/H) I).card)/(4*τ) + δ*(H*(restSet b z (m/H) I).card)/(4*τ) =
      δ*(H*(restSet b z (m/H) I).card)/(2*τ) := by field_simp; ring
  have b8 := b4.trans (add_le_add_right (mul_le_mul_of_nonneg_left b5 (Nat.cast_nonneg b)) _)
  have b9 : δ*(H*(restSet b z (m/H) I).card)/(2*τ) ≤ δ*(H*(b + 2*z*J + b*(
      ∑ i ∈ Finset.range J, (NoPin δ γ Λ N (i*B)).indicator 1 g +
      ∑ i ∈ Finset.range J, (NoPin δ γ Λ N (i*B+(B-z*H))).indicator 1 g +
        12 * (1 / ((Λ*δ/2)^2 * (B*δ)) + 2 / (Λ*δ/2)^3) *
          (tot (cst δ W) π 0 m + tot (cst δ W) π' 0 m))))/(2*τ) := by gcongr
  linarith

end

end OracleCount.PhiFinite
