module

public import SharpCount.LowerBlock

/-! # Few blocks fail

A block without many crossings allows a change that gains more than κ/n, or meets a long bin. All
these changes can be made at the same time, so their number is at most the excess loss. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {T κ L a b w K : ℝ} {P : Bins}

/-- A change between two knots with times in (a,b) that gains more than κ/n. -/
def BlockMove (f : ℝ → ℝ) (X : Fin n → ℝ) (P : Bins) (T κ a b : ℝ) : Prop :=
  ∃ k₁ k₂ C, 0 ≤ k₁ ∧ k₁ < k₂ ∧ k₂ ≤ 1 ∧ OracleCount.IsKnot P k₁ ∧ OracleCount.IsKnot P k₂ ∧
    a < T*prim f k₁ ∧ T*prim f k₂ < b ∧ Patch (fun _ => True) k₁ k₂ C ∧
    κ < n*(lossOf f X (insideBins P k₁ k₂) - lossOf f X C)

/-- A bin that covers a stretch of length 2L in (a,b), with a large gain at the middle x. -/
def BlockBin (f : ℝ → ℝ) (X : Fin n → ℝ) (P : Bins) (T L a b : ℝ) : Prop :=
  ∃ e ∈ P, ∃ x ∈ Ioo e.1 e.2, a ≤ T*prim f x - L ∧ T*prim f x + L ≤ b ∧
    T*prim f e.1 ≤ T*prim f x - L ∧ T*prim f x + L ≤ T*prim f e.2 ∧
    (T*prim f e.2 - T*prim f e.1)/(2*L) ≤
      n*(binLossOf f X e.1 e.2 - binLossOf f X e.1 x - binLossOf f X x e.2)

/-- Disjoint intervals of length w in one interval. -/
theorem pack_card {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hw : 0 ≤ w) (hab : a ≤ b)
    (h : ∀ i ∈ s, a ≤ c i ∧ c i + w ≤ b)
    (hd : (s : Set ι).PairwiseDisjoint fun i => Ioc (c i) (c i + w)) : s.card*w ≤ b-a := by
  have h1 : volume.real (⋃ i ∈ s, Ioc (c i) (c i + w)) = ∑ _i ∈ s, w := by
    rw [measureReal_biUnion_finset hd fun _ _ => measurableSet_Ioc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have h2 : volume.real (⋃ i ∈ s, Ioc (c i) (c i + w)) ≤ volume.real (Ioc a b) :=
    measureReal_mono (iUnion₂_subset fun i hi => Ioc_subset_Ioc (h i hi).1 (h i hi).2)
  rw [h1, Finset.sum_const, nsmul_eq_mul, Real.volume_real_Ioc_of_le hab] at h2
  exact h2

theorem Ioc_order {a b c d : ℝ} (hab : a < b) (hcd : c < d) (h : Disjoint (Ioc a b) (Ioc c d)) :
    b ≤ c ∨ d ≤ a := by
  rw [Ioc_disjoint_Ioc] at h
  by_contra! hn
  exact h.not_gt (max_lt (lt_min hab hn.2) (lt_min hn.1 hcd))

/-- **Few blocks fail.** -/
theorem moves_card (hP : FreePartition P) (hD : Dens f g) (hT : 0 < T) (hL : 0 < L)
    (hK : ∀ Q, FreePartition Q → K ≤ lossOf f X Q) {α β : ℝ → ℝ} (s₂ s₃ : Finset ℝ)
    (h23 : Disjoint s₂ s₃) (h2 : ∀ p ∈ s₂, BlockMove f X P T κ (α p) (β p))
    (h3 : ∀ p ∈ s₃, BlockBin f X P T L (α p) (β p)) (hab : ∀ p, α p < β p)
    (hd : ((s₂ ∪ s₃ : Finset ℝ) : Set ℝ).PairwiseDisjoint fun p => Ioc (α p) (β p)) :
    κ*s₂.card + s₃.card ≤ n*(lossOf f X P - K) := by
  have hmo {x y : ℝ} (hxy : x ≤ y) : T*prim f x ≤ T*prim f y :=
    mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le
  have hle {x y : ℝ} (h : T*prim f x < T*prim f y) : x ≤ y :=
    le_of_not_gt fun hlt => h.not_ge (hmo hlt.le)
  choose! k₁ k₂ C k0 k12 k1 kk₁ kk₂ t₁ t₂ hC hgain using h2
  choose! e he x hx a1 a2 b1 b2 hbin using h3
  have order (p) (hp : p ∈ s₂ ∪ s₃) (q) (hq : q ∈ s₂ ∪ s₃) (hne : p ≠ q) :
      β p ≤ α q ∨ β q ≤ α p := Ioc_order (hab p) (hab q)
    (hd (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq) hne)
  let E := s₃.image e
  have hrep : ∀ b ∈ E, ∃ p ∈ s₃, e p = b := fun b hb => Finset.mem_image.mp hb
  choose! y hy hye using hrep
  let l : ℝ ⊕ (ℝ × ℝ) → ℝ := Sum.elim k₁ Prod.fst
  let r : ℝ ⊕ (ℝ × ℝ) → ℝ := Sum.elim k₂ Prod.snd
  let C' : ℝ ⊕ (ℝ × ℝ) → Bins := Sum.elim C fun b => {(b.1, x (y b))} ∪ {(x (y b), b.2)}
  have hEP (b) (hb : b ∈ E) : b ∈ P := hye b hb ▸ he _ (hy b hb)
  have hEx (b) (hb : b ∈ E) : x (y b) ∈ Ioo b.1 b.2 := by
    have := hx _ (hy b hb); rwa [hye b hb] at this
  -- an interval of the first kind and a bin of the second kind are disjoint
  have mixed (p) (hp : p ∈ s₂) (b) (hb : b ∈ E) : k₂ p ≤ b.1 ∨ b.2 ≤ k₁ p := by
    by_contra! hn
    have h4 : k₁ p ≤ b.1 := le_of_not_gt fun h => (kk₁ p hp b (hEP b hb) h).not_gt hn.2
    have h5 := kk₂ p hp b (hEP b hb) hn.1
    have h6 := hEx b hb
    have h7 := hmo (h4.trans h6.1.le)
    have h8 := hmo (h6.2.le.trans h5)
    have h9 := hy b hb
    have c1 := a1 _ h9
    have c2 := a2 _ h9
    have c3 := t₁ p hp
    have c4 := t₂ p hp
    rcases order p (Finset.mem_union_left _ hp) (y b) (Finset.mem_union_right _ h9)
      (fun e => Finset.disjoint_left.mp h23 hp (e ▸ h9)) with h | h <;> linarith
  have hsum := gains_le (X := X) hK (l := l) (r := r) (C := C') (s₂.disjSum E) hP
    (fun i hi => by
      rcases i with p | b
      · have hp := Finset.inl_mem_disjSum.mp hi
        exact ⟨k0 p hp, k12 p hp, k1 p hp, kk₁ p hp, kk₂ p hp, hC p hp⟩
      · have hb := Finset.inr_mem_disjSum.mp hi
        obtain ⟨c1, c2, c3⟩ := hP.proper b (hEP b hb)
        obtain ⟨c4, c5, -⟩ := bin_knots hP (hEP b hb)
        exact ⟨c1, c2, c3, c4, c5,
          (split_patch (f := f) (X := X) (hEx b hb).1 (hEx b hb).2).1⟩)
    (fun i hi j hj hij => by
      rcases i with p | b <;> rcases j with q | c
      · have hp := Finset.inl_mem_disjSum.mp hi
        have hq := Finset.inl_mem_disjSum.mp hj
        refine (order p (Finset.mem_union_left _ hp) q (Finset.mem_union_left _ hq)
          (fun e => hij (by rw [e]))).imp (fun h => hle ?_) (fun h => hle ?_)
        · exact (t₂ p hp).trans_le (h.trans (t₁ q hq).le)
        · exact (t₂ q hq).trans_le (h.trans (t₁ p hp).le)
      · exact mixed p (Finset.inl_mem_disjSum.mp hi) c (Finset.inr_mem_disjSum.mp hj)
      · exact (mixed q (Finset.inl_mem_disjSum.mp hj) b (Finset.inr_mem_disjSum.mp hi)).symm
      · exact (hP.sep b (hEP b (Finset.inr_mem_disjSum.mp hi)) c
          (hEP c (Finset.inr_mem_disjSum.mp hj))).resolve_left fun e => hij (by rw [e]))
  rw [Finset.sum_disjSum] at hsum
  have h4 : κ*s₂.card ≤ n*∑ p ∈ s₂, (lossOf f X (insideBins P (k₁ p) (k₂ p)) -
      lossOf f X (C p)) := by
    rw [Finset.mul_sum, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp => (hgain p hp).le
  have h5 : (s₃.card:ℝ) ≤ n*∑ b ∈ E, (lossOf f X (insideBins P b.1 b.2) -
      lossOf f X ({(b.1, x (y b))} ∪ {(x (y b), b.2)})) := by
    rw [Finset.card_eq_sum_card_image e s₃, Finset.mul_sum]
    push_cast
    refine Finset.sum_le_sum fun b hb => ?_
    have h6 := hbin _ (hy b hb)
    rw [hye b hb] at h6
    rw [(bin_knots hP (hEP b hb)).2.2, (split_patch (f := f) (X := X) (hEx b hb).1
      (hEx b hb).2).2, lossOf, Finset.sum_singleton, ← sub_sub]
    refine le_trans ?_ h6
    rw [le_div_iff₀ (by positivity)]
    refine pack_card _ (fun p => T*prim f (x p) - L) (by positivity)
      (hmo (hP.proper b (hEP b hb)).2.1.le) (fun p hp => ?_) ?_
    · obtain ⟨hp, hpb⟩ := Finset.mem_filter.mp hp
      have c1 := b1 p hp
      have c2 := b2 p hp
      rw [hpb] at c1 c2
      exact ⟨c1, by linarith⟩
    · intro p hp q hq hpq
      have hp := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
      have hq := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
      have := hd (Finset.mem_coe.mpr (Finset.mem_union_right s₂ hp))
        (Finset.mem_coe.mpr (Finset.mem_union_right s₂ hq)) hpq
      exact this.mono (Ioc_subset_Ioc (a1 p hp) (by linarith [a2 p hp]))
        (Ioc_subset_Ioc (a1 q hq) (by linarith [a2 q hq]))
  have h6 := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [mul_add] at h6
  exact (add_le_add h4 h5).trans h6

end OracleCount.SharpCount
