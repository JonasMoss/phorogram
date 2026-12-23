module

public import PhiFinite.PinReplace

/-! # Excess, good cells, long bins

The bounds on every path for Step 2 in section 8 of `oracle/notes/phi-law-finite.md`. `good_cells`
compares the slopes of two partitions between their pins. `long_blocks` counts the blocks with a
long bin by the cost of the long bins. `rest_cells` bounds the slopes on all other cells. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh

section
variable {δ γ : ℝ} {W : ℕ → ℝ} {π : Finset ℕ} {G Λ m : ℕ}

/-- The excesses between pairs of knots add up to at most the whole excess. -/
theorem excess_sum {F : ℕ → ℕ → ℕ → ℝ} (hπ : Part π m) (I : Finset ℕ) (P Q : ℕ → ℕ)
    (h1 : ∀ i ∈ I, P i ∈ π ∧ Q i ∈ π ∧ P i ≤ Q i) (h2 : ∀ i ∈ I, ∀ j ∈ I, i < j → Q i ≤ P j) :
    ∑ i ∈ I, (tot F π (P i) (Q i) - best F (P i) (Q i)) ≤ tot F π 0 m - best F 0 m := by
  suffices h : ∀ r ∈ π, (∀ i ∈ I, Q i ≤ r) →
      ∑ i ∈ I, (tot F π (P i) (Q i) - best F (P i) (Q i)) ≤ tot F π 0 r - best F 0 r from
    h m hπ.2.1 fun i hi => hπ.2.2 _ (h1 i hi).2.1
  induction I using Finset.induction_on_max with
  | empty =>
    intro r hr _
    have := best_le_tot (G := F) hπ.1 hr (Nat.zero_le r)
    simpa using this
  | insert a I hlt ih =>
    intro r hr hQ
    have ha := Finset.mem_insert_self a I
    obtain ⟨a1, a2, a3⟩ := h1 a ha
    have a4 := hQ a ha
    have b := ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => h2 i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (P a) a1 fun i hi => h2 i (Finset.mem_insert_of_mem hi) a ha (hlt i hi)
    rw [Finset.sum_insert fun h => (hlt a h).false]
    have c1 := tot_add F π (Nat.zero_le (P a)) (a3.trans a4)
    have c2 := tot_add F π a3 a4
    have d1 := best_add F (Nat.zero_le (P a)) (a3.trans a4)
    have d2 := best_add F a3 a4
    have e := best_le_tot (G := F) a2 hr a4
    linarith

/-- The second difference is even in t. -/
theorem second_neg (δ : ℝ) (W : ℕ → ℝ) (t : ℝ) (y H p q : ℕ) :
    second δ W (-t) y H p q = second δ W t y H p q := by
  unfold second
  rw [neg_neg, neg_sq]
  ring

/-- Slopes do not see knots outside of an interval with knots at its ends. -/
theorem cellSlope_congr {π' : Finset ℕ} {u v y H : ℕ} (hu : u ∈ π) (hv : v ∈ π)
    (h : ∀ k, u ≤ k → k ≤ v → (k ∈ π ↔ k ∈ π')) (h1 : u ≤ y) (h2 : y + H ≤ v) :
    cellSlope δ W π y H = cellSlope δ W π' y H := by
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_Ico] at hx
  have a1 := lo_le π x
  have a2 := le_lo hu (show u ≤ x by omega)
  have a3 := hi_le hv (show x < v by omega)
  have a4 := lt_hi hv (show x < v by omega)
  have a5 : ∀ k ∈ π', lo π x < k → hi π x ≤ k := fun k hk h6 => by
    by_contra h7
    exact no_knot ((h k (by omega) (by omega)).2 hk) h6 (not_le.1 h7)
  rw [Slp, Slp, lo_eq ((h _ a2 (by omega)).1 (lo_mem hu (by omega))) a1 a4 a5,
    hi_eq ((h _ (by omega) a3).1 (hi_mem hv (by omega))) a1 a4 a5]

theorem lo_mono (hπ : 0 ∈ π) {x y : ℕ} (h : x ≤ y) : lo π x ≤ lo π y :=
  le_lo (lo_mem hπ (Nat.zero_le x)) ((lo_le π x).trans h)

theorem hi_mono (hπ : m ∈ π) {x y : ℕ} (h : x ≤ y) (hy : y < m) : hi π x ≤ hi π y :=
  hi_le (hi_mem hπ hy) (h.trans_lt (lt_hi hπ hy))

/-- One partition with its pins: the slopes on the cells stay, and the excess of the blocks is
small. -/
theorem pinned_excess (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (hγ : 0 < γ) (hγ1 : γ ≤ 1/64)
    (hG : γ/2 ≤ G*δ) (hG1 : G*δ ≤ γ) (hGΛ : G ≤ Λ) (hπ : Part π m)
    (I : Finset ℕ) (P Q : ℕ → ℕ) (hPQ : ∀ i ∈ I, P i + 2*Λ ≤ Q i)
    (hQP : ∀ i ∈ I, ∀ j ∈ I, i < j → Q i + 2*Λ ≤ P j)
    (hC : Pinned δ γ G Λ W π m (I.image P ∪ I.image Q)) :
    ∃ π₁ : Finset ℕ, (∀ i ∈ I, P i ∈ π₁ ∧ Q i ∈ π₁) ∧
      (∀ i ∈ I, ∀ y H, P i + Λ ≤ y → y + H + Λ ≤ Q i →
        cellSlope δ W π y H = cellSlope δ W π₁ y H) ∧
      ∑ i ∈ I, (tot (cst δ W) π₁ (P i) (Q i) - best (cst δ W) (P i) (Q i)) ≤
        tot (cst δ W) π 0 m - best (cst δ W) 0 m + 12*γ*I.card := by
  have hG0 : 0 < G := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hG; linarith
  obtain ⟨π₁, p1, p2, -, p4, -, p6⟩ := pin_all hδ hδ1 hγ hγ1 hG hG1 hGΛ hπ hC
  have mP : ∀ i ∈ I, P i ∈ I.image P ∪ I.image Q := fun i hi =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem P hi)
  have mQ : ∀ i ∈ I, Q i ∈ I.image P ∪ I.image Q := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem Q hi)
  refine ⟨π₁, fun i hi => ⟨p2 (mP i hi), p2 (mQ i hi)⟩, fun i hi y H h1 h2 => ?_, ?_⟩
  · obtain ⟨-, a2, a3, -, a5, a6, -⟩ := hC _ (mP i hi)
    obtain ⟨-, b2, b3, -, b5, b6, -⟩ := hC _ (mQ i hi)
    refine cellSlope_congr (u := SharpCount.Mesh.hi π (P i + G - 1)) (v := lo π (Q i - G))
      (hi_mem hπ.2.1 (show P i + G - 1 < m by omega)) (lo_mem hπ.1 (Nat.zero_le _))
      (fun k k1 k2 => ?_) (by omega) (by omega)
    refine (p4 k fun c hc => ?_).symm
    obtain ⟨-, c2, c3, -⟩ := hC c hc
    have key : c ≤ P i ∨ Q i ≤ c := by
      have := hPQ i hi
      rcases Finset.mem_union.1 hc with hc | hc <;>
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc <;> have := hPQ j hj <;>
        rcases lt_trichotomy i j with h | h | h
      · have := hQP i hi j hj h; omega
      · subst h; omega
      · have := hQP j hj i hi h; omega
      · have := hQP i hi j hj h; omega
      · subst h; omega
      · have := hQP j hj i hi h; omega
    rcases key with h | h
    · exact .inr ((hi_mono hπ.2.1 (by omega) (by omega)).trans k1)
    · exact .inl (k2.trans (lo_mono hπ.1 (by omega)))
  · have h := excess_sum (F := cst δ W) p1 I P Q
      (fun i hi => ⟨p2 (mP i hi), p2 (mQ i hi), by have := hPQ i hi; omega⟩)
      fun i hi j hj hij => by have := hQP i hi j hj hij; omega
    have hc : ((I.image P ∪ I.image Q).card : ℝ) ≤ 2*I.card := by
      have h1 := Finset.card_union_le (I.image P) (I.image Q)
      have h2 : (I.image P).card ≤ I.card := Finset.card_image_le
      have h3 : (I.image Q).card ≤ I.card := Finset.card_image_le
      exact_mod_cast (show _ ≤ 2*I.card by omega)
    have h3 : 6*γ*((I.image P ∪ I.image Q).card : ℝ) ≤ 6*γ*(2*I.card) := by gcongr
    linarith

/-- **The slopes on the good cells.** P i and Q i are the pins of the block i, Y i is a set of
first points of cells between them, at most n of them. -/
theorem good_cells (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (hγ : 0 < γ) (hγ1 : γ ≤ 1/64) (hG : γ/2 ≤ G*δ)
    (hG1 : G*δ ≤ γ) (hGΛ : G ≤ Λ) {π' : Finset ℕ} (hπ : Part π m) (hπ' : Part π' m)
    (I : Finset ℕ) (P Q : ℕ → ℕ) (hPQ : ∀ i ∈ I, P i + 2*Λ ≤ Q i)
    (hQP : ∀ i ∈ I, ∀ j ∈ I, i < j → Q i + 2*Λ ≤ P j)
    (hC : Pinned δ γ G Λ W π m (I.image P ∪ I.image Q))
    (hC' : Pinned δ γ G Λ W π' m (I.image P ∪ I.image Q)) {H n : ℕ} (Y : ℕ → Finset ℕ)
    (hY : ∀ i ∈ I, ∀ y ∈ Y i, P i + Λ ≤ y ∧ y + H + Λ ≤ Q i) (hn : ∀ i ∈ I, (Y i).card ≤ n)
    {t : ℝ} (_ht : 0 ≤ t) :
    2*t * ∑ i ∈ I, ∑ y ∈ Y i, |cellSlope δ W π y H - cellSlope δ W π' y H| ≤
      ∑ i ∈ I, ∑ y ∈ Y i, second δ W t y H (P i) (Q i) +
        n * (tot (cst δ W) π 0 m + tot (cst δ W) π' 0 m - 2 * best (cst δ W) 0 m +
          24*γ*I.card) := by
  obtain ⟨π₁, p1, p2, p3⟩ := pinned_excess hδ hδ1 hγ hγ1 hG hG1 hGΛ hπ I P Q hPQ hQP hC
  obtain ⟨π₂, q1, q2, q3⟩ := pinned_excess hδ hδ1 hγ hγ1 hG hG1 hGΛ hπ' I P Q hPQ hQP hC'
  set z : ℕ → ℝ := fun i => tot (cst δ W) π₁ (P i) (Q i) - best (cst δ W) (P i) (Q i) with hz
  set z' : ℕ → ℝ := fun i => tot (cst δ W) π₂ (P i) (Q i) - best (cst δ W) (P i) (Q i) with hz'
  have z0 : ∀ i ∈ I, 0 ≤ z i := fun i hi =>
    sub_nonneg.2 (best_le_tot (p1 i hi).1 (p1 i hi).2 (by have := hPQ i hi; omega))
  have z0' : ∀ i ∈ I, 0 ≤ z' i := fun i hi =>
    sub_nonneg.2 (best_le_tot (q1 i hi).1 (q1 i hi).2 (by have := hPQ i hi; omega))
  have one (i : ℕ) (hi : i ∈ I) (y : ℕ) (hy : y ∈ Y i) :
      2*t * |cellSlope δ W π y H - cellSlope δ W π' y H| ≤
        second δ W t y H (P i) (Q i) + (z i + z' i) := by
    obtain ⟨h1, h2⟩ := hY i hi y hy
    rw [p2 i hi y H h1 h2, q2 i hi y H h1 h2]
    have a := slope_compare (W := W) hδ (p1 i hi).1 (p1 i hi).2 (q1 i hi).1 (q1 i hi).2
      (show P i ≤ y by omega) (show y + H ≤ Q i by omega) (z := z i) (z' := z' i)
      (by simp only [hz]; linarith) (by simp only [hz']; linarith)
    have a1 := a t
    have a2 := a (-t)
    rw [second_neg] at a2
    rcases abs_cases (cellSlope δ W π₁ y H - cellSlope δ W π₂ y H) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [h] <;> linarith
  rw [Finset.mul_sum]
  calc ∑ i ∈ I, 2*t * ∑ y ∈ Y i, |cellSlope δ W π y H - cellSlope δ W π' y H|
      ≤ ∑ i ∈ I, (∑ y ∈ Y i, second δ W t y H (P i) (Q i) + n * (z i + z' i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum (one i hi)).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have h1 : ((Y i).card : ℝ) ≤ n := Nat.cast_le.2 (hn i hi)
        have h2 := add_nonneg (z0 i hi) (z0' i hi)
        gcongr
    _ = ∑ i ∈ I, ∑ y ∈ Y i, second δ W t y H (P i) (Q i) +
          n * (∑ i ∈ I, z i + ∑ i ∈ I, z' i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (add_le_add p3 q3) (Nat.cast_nonneg (α := ℝ) n)
        linarith

/-- The number of the blocks of B cells that meet a bin of length at least r. A bin of length L
costs at least L³/12 and meets at most L/(Bδ) + 2 blocks. -/
theorem long_blocks (hδ : 0 < δ) (hπ : Part π m) {B n : ℕ} (hB : 0 < B) (hn : n*B ≤ m) {r : ℝ}
    (hr : 0 < r) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < n ∧ ∃ x, i*B ≤ x ∧ x < (i+1)*B ∧ r ≤ wid δ (lo π x) (hi π x)) :
    (I.card : ℝ) ≤ 12 * (1 / (r^2 * (B*δ)) + 2 / r^3) * tot (cst δ W) π 0 m := by
  classical
  have hB' : (0:ℝ) < B := Nat.cast_pos.2 hB
  set K : ℝ := 12 * (1 / (r^2 * (B*δ)) + 2 / r^3) with hK
  have hK0 : 0 ≤ K := by positivity
  suffices h : ∀ q ∈ π, 0 ≤ q → ∀ I' : Finset ℕ, (∀ i ∈ I', ∃ x, i*B ≤ x ∧ x < (i+1)*B ∧
      x < q ∧ r ≤ wid δ (lo π x) (hi π x)) → (I'.card : ℝ) ≤ K * tot (cst δ W) π 0 q by
    refine h m hπ.2.1 (Nat.zero_le m) I fun i hi => ?_
    obtain ⟨h1, x, h2, h3, h4⟩ := hI i hi
    exact ⟨x, h2, h3, h3.trans_le ((Nat.mul_le_mul_right B h1).trans hn), h4⟩
  refine chain_induct hπ.1 (fun I' hI' => ?_) fun s e hs he _ hse hne ih I' hI' => ?_
  · have : I' = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      obtain ⟨x, -, -, h, -⟩ := hI' i hi
      omega
    rw [this, tot_self]; simp
  · rw [tot_add _ π (Nat.zero_le s) hse.le, mul_add]
    have bin {x : ℕ} (h1 : s ≤ x) (h2 : x < e) : lo π x = s ∧ hi π x = e :=
      ⟨lo_eq hs h1 h2 hne, hi_eq he h1 h2 hne⟩
    let A : ℕ → Prop := fun i => ∃ x, i*B ≤ x ∧ x < (i+1)*B ∧ x < s ∧
      r ≤ wid δ (lo π x) (hi π x)
    have h1 := ih (I'.filter A) fun i hi => (Finset.mem_filter.1 hi).2
    have h0 := tot_cst_nonneg (W := W) hδ π s e
    have h2 : ((I'.filter fun i => ¬ A i).card : ℝ) ≤ K * tot (cst δ W) π s e := by
      have wit : ∀ i ∈ I'.filter (fun i => ¬ A i), ∃ x, i*B ≤ x ∧ x < (i+1)*B ∧ s ≤ x ∧ x < e ∧
          r ≤ wid δ s e := fun i hi => by
        obtain ⟨hi, hA⟩ := Finset.mem_filter.1 hi
        obtain ⟨x, x1, x2, x3, x4⟩ := hI' i hi
        have h5 : s ≤ x := by
          by_contra h5
          exact hA ⟨x, x1, x2, not_le.1 h5, x4⟩
        rw [(bin h5 x3).1, (bin h5 x3).2] at x4
        exact ⟨x, x1, x2, h5, x3, x4⟩
      rcases (I'.filter fun i => ¬ A i).eq_empty_or_nonempty with h3 | ⟨i₀, h3⟩
      · rw [h3, Finset.card_empty, Nat.cast_zero]; positivity
      obtain ⟨-, -, -, -, -, hw⟩ := wit i₀ h3
      set w := wid δ s e with hwe
      have hw0 : 0 < w := hr.trans_le hw
      have h4 : I'.filter (fun i => ¬ A i) ⊆ Finset.Icc (s/B) ((e-1)/B) := fun i hi => by
        obtain ⟨x, x1, x2, x3, x4, -⟩ := wit i hi
        rw [Finset.mem_Icc]
        constructor
        · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hB).2 (x3.trans_lt x2))
        · exact (Nat.le_div_iff_mul_le hB).2 (by omega)
      have h5 : ((I'.filter fun i => ¬ A i).card : ℝ) ≤ w/(B*δ) + 2 := by
        have a1 := Finset.card_le_card h4
        rw [Nat.card_Icc] at a1
        have a2 : (e-1)/B*B ≤ e-1 := Nat.div_mul_le_self _ _
        have a3 : s < (s/B+1)*B := by
          have := Nat.lt_div_mul_add (a := s) hB
          rw [Nat.add_mul, one_mul]; exact this
        have a4 : (I'.filter fun i => ¬ A i).card*B ≤ e - s + 2*B := by
          have a5 : s/B ≤ (e-1)/B := Nat.div_le_div_right (by omega)
          have a6 : (I'.filter fun i => ¬ A i).card*B ≤ ((e-1)/B+1-s/B)*B :=
            Nat.mul_le_mul_right B a1
          rw [Nat.sub_mul, Nat.add_mul] at a6
          rw [Nat.add_mul] at a3
          omega
        have a5 : ((I'.filter fun i => ¬ A i).card : ℝ)*B ≤ e - s + 2*B := by
          have : (((I'.filter fun i => ¬ A i).card*B : ℕ):ℝ) ≤ ((e - s + 2*B : ℕ):ℝ) :=
            Nat.cast_le.2 a4
          push_cast [Nat.cast_sub hse.le] at this
          exact this
        have a6 : w/(B*δ) = (e - s)/B := by
          rw [hwe, wid]; field_simp
        rw [a6, ← sub_le_iff_le_add, le_div_iff₀ hB']
        linarith
      have h6 : w^3/12 ≤ tot (cst δ W) π s e := by
        rw [tot_bin hs he hne, stepOf_cst hδ hse, ← hwe]
        have : 0 ≤ (W e - W s)^2/w := by positivity
        linarith
      refine h5.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h6 hK0))
      have h7 : w/(B*δ) ≤ w^3/(r^2*(B*δ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : r^2 ≤ w^2 := by gcongr
        calc w*(r^2*(B*δ)) ≤ w*(w^2*(B*δ)) := by gcongr
          _ = w^3*(B*δ) := by ring
      have h8 : 2 ≤ 2*w^3/r^3 := by
        rw [le_div_iff₀ (by positivity)]
        gcongr
      have h9 : K*(w^3/12) = w^3/(r^2*(B*δ)) + 2*w^3/r^3 := by rw [hK]; ring
      rw [h9]
      linarith
    have h3 := Finset.card_filter_add_card_filter_not (s := I') A
    have h4 : (I'.card : ℝ) = (I'.filter A).card + (I'.filter fun i => ¬ A i).card := by
      exact_mod_cast h3.symm
    linarith

/-- The other cells, by Cauchy and Schwarz. -/
theorem rest_cells (hδ : 0 < δ) (W : ℕ → ℝ) (π : Finset ℕ) {X : Finset ℕ} (hX : ∀ x ∈ X, x < m) :
    ∑ x ∈ X, δ * |Slp δ W π x| ≤ √(δ * X.card) * √(tot (cst δ W) π 0 m) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := sq_sum_le_card_mul_sum_sq (s := X) (f := fun x => |Slp δ W π x|)
  simp only [sq_abs] at h1
  have h2 : ∑ x ∈ X, δ * Slp δ W π x ^ 2 ≤ tot (cst δ W) π 0 m := by
    refine le_trans ?_ (energy_le hδ π 0 m)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_Ico.2 ⟨Nat.zero_le x, hX x hx⟩) fun _ _ _ => by positivity
  rw [← Finset.mul_sum] at h2 ⊢
  calc (δ * ∑ x ∈ X, |Slp δ W π x|)^2 = δ^2 * (∑ x ∈ X, |Slp δ W π x|)^2 := by ring
    _ ≤ δ^2 * (X.card * ∑ x ∈ X, Slp δ W π x ^ 2) := by gcongr
    _ = δ * X.card * (δ * ∑ x ∈ X, Slp δ W π x ^ 2) := by ring
    _ ≤ _ := by gcongr

end

end OracleCount.PhiFinite
