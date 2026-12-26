module

public import RegularSecond.LineGap.Resample
public import RegularSecond.Shared.Reduce

/-! # The loss as a function of the observations in one unit interval

With Z fixed and y the new observations in (j,j+1], shifted to (0,1], the count minus its mean in
bin k is $U_k+rq_k+D_k$. Here $U_k$ belongs to the observations outside, $r=N-np$, $q_k$ is the mass
of the bin under g, and $D_k$ the count of y minus its mean. So the noise is a term that does not
depend on y, plus $\frac1{n^2h}\sum_k[2(U_k+rq_k)D_k+D_k^2]$. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

variable {f : ℝ → ℝ} {j : ℤ} {n N : ℕ} {h a : ℝ}

/-- The count minus its mean in one bin, for draws from g. -/
def dev (g : ℝ → ℝ) (h a : ℝ) (y : Fin N → ℝ) (k : ℤ) : ℝ := count h a y k - N * mass g h a k

/-- The part of the observations outside the interval. -/
def outer (f : ℝ → ℝ) (j : ℤ) (h a : ℝ) (Z : Fin n → ℝ) (k : ℤ) : ℝ :=
  (∑ i ∈ (inside j Z)ᶜ, if bin h a (Z i) = k then (1:ℝ) else 0) -
    n * ∫ x in cell h a k \ Ioc (j:ℝ) (j + 1), f x

/-- N - np -/
def excess (f : ℝ → ℝ) (j : ℤ) (Z : Fin n → ℝ) : ℝ := num j Z - n * pj f j

theorem bin_shift (h a : ℝ) (j : ℤ) (x : ℝ) : bin h a (j + x) = bin h (a - j) x := by
  unfold bin; congr 3; ring

theorem mass_bar (hp : 0 < pj f j) (h a : ℝ) (k : ℤ) :
    pj f j * mass (bar f j (pj f j)) h (a - j) k = ∫ x in cell h a k ∩ Ioc (j:ℝ) (j + 1), f x := by
  have h1 : mass (bar f j (pj f j)) h (a - j) k =
      ∫ x, (cell h (a - j) k ∩ Ioc (0:ℝ) 1).indicator (fun x => f (j + x) / pj f j) x := by
    rw [mass, ← integral_indicator (measurableSet_cell _ _ _)]
    refine integral_congr_ae ?_
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with x hx
    by_cases h2 : x ∈ cell h (a - j) k
    · rw [indicator_of_mem h2]
      by_cases h3 : x ∈ Ioc (0:ℝ) 1
      · rw [indicator_of_mem (show x ∈ _ ∩ _ from ⟨h2, h3⟩), bar,
          ite_eq_left (Ioc_subset_Icc_self h3)]
      · rw [indicator_of_notMem (show x ∉ cell h (a - j) k ∩ Ioc (0:ℝ) 1 from fun h4 => h3 h4.2),
          bar, ite_eq_right fun h4 => h3 ⟨lt_of_le_of_ne h4.1 hx.symm, h4.2⟩]
    · rw [indicator_of_notMem h2,
        indicator_of_notMem (show x ∉ cell h (a - j) k ∩ Ioc (0:ℝ) 1 from fun h4 => h2 h4.1)]
  have h2 : ∫ x, (cell h (a - j) k ∩ Ioc (0:ℝ) 1).indicator (fun x => f (j + x) / pj f j) x =
      ∫ x, (cell h a k ∩ Ioc (j:ℝ) (j + 1)).indicator (fun x => f x / pj f j) x := by
    rw [← integral_add_left_eq_self
      (fun x => (cell h a k ∩ Ioc (j:ℝ) (j + 1)).indicator (fun x => f x / pj f j) x) (j:ℝ)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e : x ∈ cell h (a - j) k ∩ Ioc (0:ℝ) 1 ↔ (j:ℝ) + x ∈ cell h a k ∩ Ioc (j:ℝ) (j + 1) := by
      simp only [cell, mem_inter_iff, mem_Ioc]
      constructor <;> rintro ⟨⟨a1, a2⟩, a3, a4⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    beta_reduce
    by_cases hx : x ∈ cell h (a - j) k ∩ Ioc (0:ℝ) 1
    · rw [indicator_of_mem hx, indicator_of_mem (e.1 hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun hx' => hx (e.2 hx')]
  rw [h1, h2, integral_indicator ((measurableSet_cell _ _ _).inter measurableSet_Ioc),
    integral_div, mul_div_cancel₀ _ hp.ne']

theorem count_fill (Z : Fin n → ℝ) (y : Fin (num j Z) → ℝ) (h a : ℝ) (k : ℤ) :
    (count h a (fill j Z y) k : ℝ) = (∑ i ∈ (inside j Z)ᶜ, if bin h a (Z i) = k then (1:ℝ) else 0) +
      count h (a - j) y k := by
  classical
  have h1 := fill_count Z y {x | bin h a x = k}
  simp only [mem_ofPred_eq, bin_shift] at h1
  rw [count_eq_sum, h1, count_eq_sum]

theorem dev_fill (hf : WeakDensity f) (hp : 0 < pj f j) (Z : Fin n → ℝ)
    (y : Fin (num j Z) → ℝ) (h a : ℝ) (k : ℤ) :
    count h a (fill j Z y) k - n * mass f h a k = outer f j h a Z k +
      excess f j Z * mass (bar f j (pj f j)) h (a - j) k + dev (bar f j (pj f j)) h (a - j) y k := by
  have h1 : mass f h a k = (∫ x in cell h a k ∩ Ioc (j:ℝ) (j + 1), f x) +
      ∫ x in cell h a k \ Ioc (j:ℝ) (j + 1), f x :=
    (integral_inter_add_sdiff measurableSet_Ioc hf.integrable.integrableOn).symm
  rw [h1, ← mass_bar hp, count_fill, outer, excess, dev]; ring

/-- The part of the noise that depends on y. -/
def alive (f : ℝ → ℝ) (j : ℤ) (h a : ℝ) (Z : Fin n → ℝ) (W : Finset ℤ) (y : Fin (num j Z) → ℝ) : ℝ :=
  ∑ k ∈ W, (2 * (outer f j h a Z k + excess f j Z * mass (bar f j (pj f j)) h (a - j) k) *
    dev (bar f j (pj f j)) h (a - j) y k + dev (bar f j (pj f j)) h (a - j) y k ^ 2)

/-- The part that does not. -/
def frozen (f : ℝ → ℝ) (j : ℤ) (h a : ℝ) (Z : Fin n → ℝ) : ℝ :=
  bias f h a + ∑' k, (outer f j h a Z k +
    excess f j Z * mass (bar f j (pj f j)) h (a - j) k) ^ 2 / (n ^ 2 * h)

theorem frozen_nonneg (hh : 0 < h) (Z : Fin n → ℝ) : 0 ≤ frozen f j h a Z :=
  add_nonneg (bias_nonneg _ _ _) (tsum_nonneg fun _ => by positivity)

theorem loss_fill (hf : WeakDensity f) (hp : 0 < pj f j) (hh : 0 < h) (hn : 0 < n) (Z : Fin n → ℝ)
    (y : Fin (num j Z) → ℝ) {W : Finset ℤ}
    (hW : ∀ k ∉ W, dev (bar f j (pj f j)) h (a - j) y k = 0) :
    loss f h a (fill j Z y) = frozen f j h a Z + alive f j h a Z W y / (n ^ 2 * h) := by
  have h1 := hasSum_noise hh hf.sq hn (fill j Z y) (a := a)
  simp only [dev_fill hf hp] at h1
  set g := bar f j (pj f j)
  let c (k : ℤ) : ℝ := outer f j h a Z k + excess f j Z * mass g h (a - j) k
  let D (k : ℤ) : ℝ := dev g h (a - j) y k
  have h2 : HasSum (fun k => (2 * c k * D k + D k ^ 2) / (n ^ 2 * h))
      (∑ k ∈ W, (2 * c k * D k + D k ^ 2) / (n ^ 2 * h)) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by simp only [D, hW k hk]; simp
  have h3 := h1.sub h2
  have e : (fun k => (c k + D k) ^ 2 / (n ^ 2 * h) - (2 * c k * D k + D k ^ 2) / (n ^ 2 * h)) =
      fun k => c k ^ 2 / (n ^ 2 * h) := by ext k; ring
  have h4 := h3.tsum_eq
  change ∑' k, ((c k + D k) ^ 2 / (n ^ 2 * h) - (2 * c k * D k + D k ^ 2) / (n ^ 2 * h)) = _ at h4
  rw [tsum_congr fun k => congrFun e k] at h4
  rw [loss_eq hh hf.sq, frozen, alive, Finset.sum_div]
  change _ = bias f h a + ∑' k, c k ^ 2 / (n ^ 2 * h) + _
  rw [h4]
  change _ = _ + (_ - ∑ k ∈ W, (2 * c k * D k + D k ^ 2) / (n ^ 2 * h)) +
    ∑ k ∈ W, (2 * c k * D k + D k ^ 2) / (n ^ 2 * h)
  ring

/-! ## The bins across the ends -/

/-- The observations next to the interval, on both sides, are close to their means. -/
def EndsGood (f : ℝ → ℝ) (j : ℤ) (h u : ℝ) (Z : Fin n → ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) h,
    |(∑ i, if Z i ∈ Ioc ((j:ℝ) - s) j then (1:ℝ) else 0) - n * ∫ x in Ioc ((j:ℝ) - s) j, f x| ≤ u ∧
    |(∑ i, if Z i ∈ Ioc ((j:ℝ) + 1) (j + 1 + s) then (1:ℝ) else 0) -
      n * ∫ x in Ioc ((j:ℝ) + 1) (j + 1 + s), f x| ≤ u

theorem outer_eq (hf : WeakDensity f) (hh : 0 < h) (Z : Fin n → ℝ) {k : ℤ}
    (h1 : (j:ℝ) ≤ a + (k + 1) * h) (h2 : a + k * h ≤ j + 1) :
    outer f j h a Z k =
      ((∑ i, if Z i ∈ Ioc (min (a + k * h) j) j then (1:ℝ) else 0) -
        n * ∫ x in Ioc (min (a + k * h) j) j, f x) +
      ((∑ i, if Z i ∈ Ioc ((j:ℝ) + 1) (max (a + (k + 1) * h) (j + 1)) then (1:ℝ) else 0) -
        n * ∫ x in Ioc ((j:ℝ) + 1) (max (a + (k + 1) * h) (j + 1)), f x) := by
  classical
  have e : cell h a k \ Ioc (j:ℝ) (j + 1) = Ioc (min (a + k * h) j) j ∪
      Ioc ((j:ℝ) + 1) (max (a + (k + 1) * h) (j + 1)) := by
    ext x
    simp only [cell, Set.mem_sdiff, mem_Ioc, mem_union, min_lt_iff, le_max_iff, not_and_or, not_lt, not_le]
    constructor
    · rintro ⟨⟨a1, a2⟩, a3 | a3⟩
      · exact .inl ⟨.inl a1, a3⟩
      · exact .inr ⟨a3, .inl a2⟩
    · rintro (⟨a1 | a1, a2⟩ | ⟨a1, a2 | a2⟩)
      · exact ⟨⟨a1, a2.trans h1⟩, .inl a2⟩
      · linarith
      · exact ⟨⟨by linarith, a2⟩, .inr a1⟩
      · linarith
  have hd : Disjoint (Ioc (min (a + k * h) (j:ℝ)) j)
      (Ioc ((j:ℝ) + 1) (max (a + (k + 1) * h) (j + 1))) :=
    Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
  rw [outer, e, setIntegral_union hd measurableSet_Ioc hf.integrable.integrableOn
    hf.integrable.integrableOn]
  have h3 : (∑ i ∈ (inside j Z)ᶜ, if bin h a (Z i) = k then (1:ℝ) else 0) =
      (∑ i, if Z i ∈ Ioc (min (a + k * h) j) j then (1:ℝ) else 0) +
        ∑ i, if Z i ∈ Ioc ((j:ℝ) + 1) (max (a + (k + 1) * h) (j + 1)) then (1:ℝ) else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_subset (Finset.subset_univ (inside j Z)ᶜ)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : Z i ∉ Ioc (j:ℝ) (j + 1) := fun h' => Finset.mem_compl.1 hi (mem_inside.2 h')
      have h4 : bin h a (Z i) = k ↔ Z i ∈ Ioc (min (a + k * h) (j:ℝ)) j ∪
          Ioc ((j:ℝ) + 1) (max (a + (k + 1) * h) (j + 1)) := by
        rw [bin_eq_iff hh, ← e]; exact ⟨fun h' => ⟨h', hi'⟩, fun h' => h'.1⟩
      by_cases h5 : Z i ∈ Ioc (min (a + k * h) (j:ℝ)) j
      · rw [ite_eq_left (h4.2 (.inl h5)), ite_eq_left h5, ite_eq_right (Set.disjoint_left.1 hd h5),
          add_zero]
      · by_cases h6 : Z i ∈ Ioc ((j:ℝ) + 1) (max (a + (k + 1) * h) (j + 1))
        · rw [ite_eq_left (h4.2 (.inr h6)), ite_eq_right h5, ite_eq_left h6, zero_add]
        · rw [ite_eq_right (fun h' => (h4.1 h').elim h5 h6), ite_eq_right h5, ite_eq_right h6,
            zero_add]
    · intro i _ hi
      have hi' : Z i ∈ Ioc (j:ℝ) (j + 1) := by
        by_contra h'
        exact hi (Finset.mem_compl.2 fun h'' => h' (mem_inside.1 h''))
      rw [ite_eq_right fun h' : Z i ∈ Ioc _ _ => by linarith [h'.2, hi'.1],
        ite_eq_right fun h' : Z i ∈ Ioc _ _ => by linarith [h'.1, hi'.2], add_zero]
  rw [h3]; ring

/-- The sum over the bins across the ends has at most two terms. -/
theorem outer_sum (hf : WeakDensity f) (hh : 0 < h) {Z : Fin n → ℝ} {u B : ℝ}
    (hu : EndsGood f j h u Z) (hB : 0 ≤ B) {D : ℤ → ℝ} (hD : ∀ k, |D k| ≤ B)
    (hD0 : ∀ k : ℤ, a + (k + 1) * h ≤ j ∨ (j:ℝ) + 1 ≤ a + k * h → D k = 0) (W : Finset ℤ) :
    |∑ k ∈ W, outer f j h a Z k * D k| ≤ 4 * u * B := by
  have hu0 : 0 ≤ u := (abs_nonneg _).trans (hu 0 ⟨le_rfl, hh.le⟩).1
  have h1 (k : ℤ) : |outer f j h a Z k * D k| ≤
      if k ∈ ({bin h a j, bin h a (j + 1)} : Finset ℤ) then 2 * u * B else 0 := by
    by_cases h0 : a + (k + 1) * h ≤ j ∨ (j:ℝ) + 1 ≤ a + k * h
    · rw [hD0 k h0, mul_zero, abs_zero]; split_ifs <;> positivity
    push Not at h0
    obtain ⟨h2, h3⟩ := h0
    have h4 := outer_eq hf hh Z h2.le h3.le
    have e : a + (k + 1) * h = a + k * h + h := by ring
    have h5 := (hu (j - min (a + k * h) j) ⟨by linarith [min_le_right (a + k * h) (j:ℝ)], by
      rcases le_total (a + k * h) (j:ℝ) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith⟩).1
    have h6 := (hu (max (a + (k + 1) * h) (j + 1) - (j + 1))
      ⟨by linarith [le_max_right (a + (k + 1) * h) ((j:ℝ) + 1)], by
      rcases le_total (a + (k + 1) * h) ((j:ℝ) + 1) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith⟩).2
    rw [sub_sub_cancel] at h5
    rw [add_sub_cancel] at h6
    split_ifs with h7
    · rw [abs_mul]
      gcongr
      · rw [h4]; exact (abs_add_le _ _).trans (by linarith)
      · exact hD k
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h7
      have h8 : (j:ℝ) ≤ a + k * h := by
        by_contra h'
        exact h7.1 ((bin_eq_iff hh).2 ⟨not_le.1 h', h2.le⟩).symm
      have h9 : a + (k + 1) * h ≤ j + 1 := by
        by_contra h'
        exact h7.2 ((bin_eq_iff hh).2 ⟨h3, (not_le.1 h').le⟩).symm
      rw [h4, min_eq_right h8, max_eq_right h9]; simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h1 k).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h2 : ((Finset.filter (fun k => k ∈ ({bin h a j, bin h a (j + 1)} : Finset ℤ)) W).card : ℝ) ≤ 2 := by
    have := (Finset.card_le_card (fun k hk => (Finset.mem_filter.1 hk).2 :
      Finset.filter (fun k => k ∈ ({bin h a j, bin h a (j + 1)} : Finset ℤ)) W ⊆ _)).trans
        Finset.card_le_two
    exact_mod_cast this
  calc _ ≤ 2 * (2 * u * B) := by gcongr
    _ = _ := by ring

end OracleCount.RegularSecond.LineGap
