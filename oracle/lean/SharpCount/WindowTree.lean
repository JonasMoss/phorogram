module

public import SharpCount.WindowEnergy

/-! # Bisecting one window

A count of crossings on a window is bounded by the counts on the cells where a dyadic search stops.
It stops at energy one or at the last depth. If the energy E of the window exceeds one, at most 3E
cells stop at each depth. The factor A moves cost from the moments to the energy. -/

open MeasureTheory Set OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

/-- A monotone subadditive set function. Both the number of up-crossings and the tube mass are
of this kind. -/
structure SubCount (N : Set ℝ → ℝ) : Prop where
  empty : N ∅ = 0
  mono : ∀ {A B : Set ℝ}, A ⊆ B → N A ≤ N B
  union : ∀ A B : Set ℝ, N (A ∪ B) ≤ N A + N B

variable {N : Set ℝ → ℝ} {v : ℝ → ℝ} {a b E R A : ℝ} {K : ℕ → ℕ → ℝ} {J : ℕ}

theorem SubCount.nonneg (h : SubCount N) (S : Set ℝ) : 0 ≤ N S := by
  rw [← h.empty]; exact h.mono (empty_subset S)

theorem SubCount.biUnion {ι : Type*} (h : SubCount N) (s : Finset ι) (F : ι → Set ℝ) :
    N (⋃ i ∈ s, F i) ≤ ∑ i ∈ s, N (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.empty]
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (h.union _ _).trans (add_le_add le_rfl ih)

/-- A measure of a preimage is of this kind. -/
theorem SubCount.of_measure (μ : Measure ℝ) [IsFiniteMeasure μ] (F : ℝ → ℝ) :
    SubCount fun S => μ.real (F ⁻¹' S) :=
  ⟨by simp, fun h => measureReal_mono (preimage_mono h),
    fun A B => by rw [preimage_union]; exact measureReal_union_le _ _⟩

/-- The cell with index k at depth j of the window from a to a+b. -/
def treeCell (a b : ℝ) (j k : ℕ) : Set ℝ :=
  Ioc (a + b*left j k) (a + b*left j k + b*width j)

/-- Energy at most one on this cell. -/
def CalmCell (v : ℝ → ℝ) (a b : ℝ) (j k : ℕ) : Prop :=
  HasEnergyOn v (a + b*left j k) (a + b*left j k + b*width j) 1

/-- `energy_stopping` for a window. -/
theorem window_stopping (hb : 0 < b) (hv : HasEnergyOn v a (a+b) E) (J : ℕ) :
    ∃ s : ℕ → Finset ℕ, (∀ j ≤ J, ((s j).card:ℝ) ≤ 1 + 2*E) ∧
      (∀ j ≤ J, ∀ i ∈ s j, i < 2^j ∧ (j = J ∨ CalmCell v a b j i)) ∧
      Ioc a (a+b) ⊆ ⋃ j ∈ Finset.range (J+1), ⋃ i ∈ s j, treeCell a b j i := by
  have hu : HasEnergyOn (fun x => v (a+b*x)/√b) 0 1 E := by simpa using hv.rescale hb 0
  obtain ⟨s, h1, h2, h3⟩ := energy_stopping hu 0 J
  refine ⟨fun j => (s j).image Fin.val, fun j hj => ?_, fun j hj i hi => ?_, fun x hx => ?_⟩
  · rw [Finset.card_image_of_injective _ Fin.val_injective]
    simpa using h1 j hj
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    refine ⟨by simpa only [zero_add] using k.isLt, (h2 j hj k hk).imp id fun h => ?_⟩
    have := energy_affine hb h
    simp only [zero_add] at this
    unfold CalmCell
    rwa [add_assoc, ← mul_add]
  · have hx' : (x-a)/b ∈ Ioc (0:ℝ) 1 := by
      refine ⟨div_pos (by linarith [hx.1]) hb, ?_⟩
      rw [div_le_one hb]; linarith [hx.2]
    obtain ⟨j, hj, i, hi, hm⟩ := h3 _ hx'
    simp only [zero_add] at hm
    refine mem_iUnion₂.mpr ⟨j, Finset.mem_range_succ_iff.mpr hj, mem_iUnion₂.mpr
      ⟨i, Finset.mem_image_of_mem _ hi, ?_⟩⟩
    obtain ⟨h4, h5⟩ := hm
    rw [lt_div_iff₀ hb] at h4
    rw [div_le_iff₀ hb] at h5
    exact ⟨by linarith, by linarith⟩

/-- The variable that collects the third powers of the constants. -/
def treeSum (J : ℕ) (K : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J+1), (9/10:ℝ)^j * ((∑ k ∈ Finset.range (2^j), K j k ^ 3) / 2^j)

theorem treeSum_nonneg (hK : ∀ j k, 0 ≤ K j k) : 0 ≤ treeSum J K :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (div_nonneg
    (Finset.sum_nonneg fun k _ => pow_nonneg (hK j k) 3) (by positivity))

theorem geom_nine (J : ℕ) : ∑ j ∈ Finset.range J, (9/10:ℝ)^j ≤ 10 := by
  linarith only [geom_sum_mul (9/10:ℝ) J, show (0:ℝ) ≤ (9/10:ℝ)^J by positivity]

/-- Either K is small or its third power pays for it. -/
theorem split_cube {K x : ℝ} (hK : 0 ≤ K) (hx : 0 < x) : K ≤ x + K^3/x^2 := by
  by_cases h : K ≤ x
  · linarith [show 0 ≤ K^3/x^2 by positivity]
  · have h1 : x^2 ≤ K^2 := pow_le_pow_left₀ hx.le (not_le.mp h).le 2
    have h2 : K ≤ K^3/x^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith

/-- The two weights at depth j. -/
theorem tree_weights (j : ℕ) : (63/50:ℝ)^j/√((2:ℝ)^j) ≤ (9/10)^j ∧
    1/(√((2:ℝ)^j)*((63/50:ℝ)^j)^2) ≤ (9/10)^j/2^j := by
  have h2 : (1.41:ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2' : √2^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : √((2:ℝ)^j) = √2^j := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, ← sq, h2']
  constructor
  · rw [hs, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ j
    rw [div_le_iff₀ (by positivity)]; linarith
  · rw [hs, ← pow_mul, mul_comm j 2, pow_mul, ← mul_pow, ← one_div_pow, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ j
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-- The cost of the chosen cells at one depth. -/
theorem level_bound (hR : 0 ≤ R) (hA : 1 ≤ A) (hK : ∀ j k, 0 ≤ K j k) (j : ℕ) {s : Finset ℕ}
    (hs : ∀ i ∈ s, i < 2^j) {D : ℝ} (hD : (s.card:ℝ) ≤ D) :
    ∑ i ∈ s, R/√((2:ℝ)^j)*K j i ≤ R*((9/10)^j*(D*A) +
      (9/10)^j*((∑ k ∈ Finset.range (2^j), K j k ^ 3) / 2^j)/A^2) := by
  have hA0 : 0 < A := by linarith
  obtain ⟨w1, w2⟩ := tree_weights j
  have h1 (i : ℕ) : R/√((2:ℝ)^j)*K j i ≤ R*((9/10)^j*A) + R*((9/10)^j/2^j/A^2*K j i^3) := by
    have hx : 0 < A*(63/50:ℝ)^j := by positivity
    have hK3 := pow_nonneg (hK j i) 3
    calc R/√((2:ℝ)^j)*K j i ≤ R/√((2:ℝ)^j)*(A*(63/50:ℝ)^j + K j i^3/(A*(63/50:ℝ)^j)^2) :=
          mul_le_mul_of_nonneg_left (split_cube (hK j i) hx) (by positivity)
      _ = R*((63/50:ℝ)^j/√((2:ℝ)^j)*A) +
          R*(1/(√((2:ℝ)^j)*((63/50:ℝ)^j)^2)/A^2*K j i^3) := by field_simp
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
  refine add_le_add ?_ ?_
  · calc (s.card:ℝ)*(R*((9/10)^j*A)) ≤ D*(R*((9/10)^j*A)) := by gcongr
      _ = _ := by ring
  · have h2 : ∑ i ∈ s, K j i^3 ≤ ∑ k ∈ Finset.range (2^j), K j k ^ 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.mpr (hs i hi))
        fun i _ _ => pow_nonneg (hK j i) 3
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    calc _ ≤ R*((9/10)^j/2^j/A^2*∑ k ∈ Finset.range (2^j), K j k ^ 3) := by gcongr
      _ = _ := by ring

/-- The bound for one window, given a bound for every cell of energy at most one and for every cell
at the last depth. -/
theorem tree_bound (hN : SubCount N) (hb : 0 < b) (hv : HasEnergyOn v a (a+b) E) (hR : 0 ≤ R)
    (hA : 1 ≤ A) (hK : ∀ j k, 0 ≤ K j k)
    (hc : ∀ j ≤ J, ∀ k < 2^j, (j = J ∨ CalmCell v a b j k) →
      N (treeCell a b j k) ≤ R/√((2:ℝ)^j)*K j k) :
    N (Ioc a (a+b)) ≤ R*((if E ≤ 1 then K 0 0 else 30*A*E) + treeSum J K/A^2) := by
  have hV := treeSum_nonneg (J := J) hK
  have hA0 : 0 < A := by linarith
  split_ifs with hE
  · have h0 : treeCell a b 0 0 = Ioc a (a+b) := by simp [treeCell, left, width]
    have h1 : CalmCell v a b 0 0 := by
      unfold CalmCell; simpa [left, width] using hv.mono le_rfl le_rfl hE
    have h2 := hc 0 (Nat.zero_le _) 0 (by simp) (.inr h1)
    rw [h0] at h2
    simp only [pow_zero, Real.sqrt_one, div_one] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hR)
    exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨s, h1, h2, h3⟩ := window_stopping hb hv J
    refine (hN.mono h3).trans ((hN.biUnion _ _).trans ?_)
    have hE' : 1 < E := not_le.mp hE
    calc _ ≤ ∑ j ∈ Finset.range (J+1), R*((9/10)^j*(3*E*A) +
          (9/10)^j*((∑ k ∈ Finset.range (2^j), K j k ^ 3) / 2^j)/A^2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj := Finset.mem_range_succ_iff.mp hj
          refine (hN.biUnion _ _).trans ((Finset.sum_le_sum fun i hi =>
            hc j hj i (h2 j hj i hi).1 (h2 j hj i hi).2).trans ?_)
          exact level_bound hR hA hK j (fun i hi => (h2 j hj i hi).1)
            ((h1 j hj).trans (by linarith))
      _ = R*((∑ j ∈ Finset.range (J+1), (9/10:ℝ)^j)*(3*E*A) + treeSum J K/A^2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul, treeSum, Finset.sum_div]
      _ ≤ R*(10*(3*E*A) + treeSum J K/A^2) := by
          have := geom_nine (J+1)
          gcongr
      _ = _ := by ring

end OracleCount.SharpCount
