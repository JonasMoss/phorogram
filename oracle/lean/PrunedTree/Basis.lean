import PrunedTree.Defs
import JumpRisk.Measurable

/-! # Leaves of a dyadic tree

`sum_leaves`: a sum over the leaves of a tree is a telescoping sum over the cuts. From it follow the identity for the
Haar coefficients (`haar_sum`, this is the orthonormality of 1 and the Haar functions of the tree), and that the leaves
cut [0,1) into bins (`leafBins_partition`). -/

open Set MeasureTheory
noncomputable section
namespace OracleCount.PrunedTree

/-- The left half. -/
def low (i : ℕ × ℕ) : ℕ × ℕ := (i.1+1, 2*i.2)
/-- The right half. -/
def high (i : ℕ × ℕ) : ℕ × ℕ := (i.1+1, 2*i.2+1)

/-- The leaves: [0,1] and the halves of the intervals that are cut, without those that are cut themselves. -/
def leaves (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := insert (0,0) (T.image low ∪ T.image high) \ T

/-- The dyadic interval as a bin of a histogram. Bins are closed on the left and open on the right. -/
def bin (i : ℕ × ℕ) : ℝ × ℝ := ((i.2:ℝ) / 2^i.1, ((i.2:ℝ)+1) / 2^i.1)

/-- The bins of a tree. -/
def leafBins (T : Finset (ℕ × ℕ)) : Bins := (leaves T).image bin

/-- The Haar coefficient that belongs to masses m. -/
def haar (m : ℕ × ℕ → ℝ) (i : ℕ × ℕ) : ℝ := √(2^i.1) * (m (high i) - m (low i))

theorem coef_eq (f : ℝ → ℝ) : coef f = haar (mass f) := rfl

theorem low_inj : Function.Injective low := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h; simp only [low, Prod.mk.injEq] at h ⊢; omega

theorem high_inj : Function.Injective high := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h; simp only [high, Prod.mk.injEq] at h ⊢; omega

theorem bin_lt (i : ℕ × ℕ) : (bin i).1 < (bin i).2 := by
  have : (0:ℝ) < 2^i.1 := by positivity
  exact div_lt_div_of_pos_right (by simp) this

theorem bin_length (i : ℕ × ℕ) : (bin i).2 - (bin i).1 = (2^i.1)⁻¹ := by
  simp only [bin]; ring

theorem bin_inj : Function.Injective bin := by
  intro i j h
  have h1 := bin_length i
  rw [h, bin_length j, inv_inj] at h1
  have h2 : i.1 = j.1 := (pow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num) h1).symm
  have h3 := congrArg Prod.fst h
  have : (2:ℝ)^j.1 ≠ 0 := by positivity
  simp only [bin, h2] at h3
  rw [div_left_inj₀ this] at h3
  exact Prod.ext h2 (by exact_mod_cast h3)

theorem low_fst (i : ℕ × ℕ) : (bin (low i)).1 = (bin i).1 := by
  simp only [bin, low]; push_cast; rw [pow_succ]; field_simp

theorem low_snd (i : ℕ × ℕ) : (bin (low i)).2 = (bin (high i)).1 := by
  simp only [bin, low, high]; push_cast; rfl

theorem high_snd (i : ℕ × ℕ) : (bin (high i)).2 = (bin i).2 := by
  simp only [bin, high]; push_cast; rw [pow_succ]; field_simp; ring

/-- An interval inside [0,1]. -/
def Inside (i : ℕ × ℕ) : Prop := i.2 < 2^i.1

theorem Inside.low {i : ℕ × ℕ} (h : Inside i) : Inside (low i) := by
  simp only [Inside, PrunedTree.low, pow_succ] at *; omega

theorem Inside.high {i : ℕ × ℕ} (h : Inside i) : Inside (high i) := by
  simp only [Inside, PrunedTree.high, pow_succ] at *; omega

theorem Inside.bin {i : ℕ × ℕ} (h : Inside i) : 0 ≤ (bin i).1 ∧ (bin i).2 ≤ 1 := by
  have h0 : (0:ℝ) < 2^i.1 := by positivity
  refine ⟨by simp only [PrunedTree.bin]; positivity, ?_⟩
  simp only [PrunedTree.bin]
  rw [div_le_one h0]
  have : i.2 + 1 ≤ 2^i.1 := h
  exact_mod_cast this

variable {n : ℕ} {T : Finset (ℕ × ℕ)}

theorem parent {i : ℕ × ℕ} (h : i.1 ≠ 0) : i = low (i.1-1, i.2/2) ∨ i = high (i.1-1, i.2/2) := by
  obtain ⟨a, b⟩ := i
  simp only [low, high, Prod.mk.injEq] at *; omega

theorem IsTree.sub (h : IsTree n T) : T ⊆ insert (0,0) (T.image low ∪ T.image high) := by
  intro i hi
  obtain ⟨⟨h1, -⟩, h2⟩ := h i hi
  by_cases h0 : i.1 = 0
  · rw [h0] at h1
    have : i = (0,0) := Prod.ext h0 (by simpa using h1)
    simp [this]
  · refine Finset.mem_insert_of_mem ?_
    rcases parent h0 with e | e
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h2 h0, e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h2 h0, e.symm⟩)

/-- **Telescoping.** A sum over the leaves. -/
theorem IsTree.sum_leaves (h : IsTree n T) (g : ℕ × ℕ → ℝ) :
    ∑ i ∈ leaves T, g i = g (0,0) + ∑ i ∈ T, (g (low i) + g (high i) - g i) := by
  have h1 := Finset.sum_sdiff (f := g) h.sub
  have h2 : Disjoint (T.image low) (T.image high) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hj
    simp only [low, high, Prod.mk.injEq] at hb; omega
  have h3 : ((0,0) : ℕ × ℕ) ∉ T.image low ∪ T.image high := by
    simp [low, high]
  rw [Finset.sum_insert h3, Finset.sum_union h2, Finset.sum_image low_inj.injOn,
    Finset.sum_image high_inj.injOn] at h1
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  unfold leaves
  linarith

theorem IsTree.leaf (h : IsTree n T) {i : ℕ × ℕ} (hi : i ∈ leaves T) : Inside i ∧ (i = (0,0) ∨ 2^i.1 ≤ 2*n^2) := by
  have h1 := (Finset.mem_sdiff.mp hi).1
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at h1
  rcases h1 with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact ⟨by simp [Inside], Or.inl rfl⟩
  · refine ⟨Inside.low (h a ha).1.1, Or.inr ?_⟩
    have := (h a ha).1.2
    simp only [low]; rw [pow_succ 2]; omega
  · refine ⟨Inside.high (h a ha).1.1, Or.inr ?_⟩
    have := (h a ha).1.2
    simp only [high]; rw [pow_succ 2]; omega

/-- Masses that add up over the halves. -/
def Adds (m : ℕ × ℕ → ℝ) : Prop := ∀ i, Inside i → m i = m (low i) + m (high i)

/-- **The Haar functions of a tree are orthonormal**, in the form that is used. -/
theorem IsTree.haar_sum (h : IsTree n T) {p q : ℕ × ℕ → ℝ} (hp : Adds p) (hq : Adds q) :
    ∑ i ∈ leaves T, 2^i.1 * (p i * q i) = p (0,0) * q (0,0) + ∑ i ∈ T, haar p i * haar q i := by
  rw [h.sum_leaves fun i => 2^i.1 * (p i * q i)]
  simp only [pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have e : √(2^i.1 : ℝ) * √(2^i.1) = 2^i.1 := Real.mul_self_sqrt (by positivity)
  rw [hp i (h i hi).1.1, hq i (h i hi).1.1, haar, haar]
  have l : (low i).1 = i.1+1 := rfl
  have r : (high i).1 = i.1+1 := rfl
  rw [l, r, pow_succ]
  linear_combination -(p (high i) - p (low i)) * (q (high i) - q (low i)) * e

theorem bin_split (i : ℕ × ℕ) (x : ℝ) : (Ico (bin i).1 (bin i).2).indicator (fun _ => (1:ℝ)) x =
    (Ico (bin (low i)).1 (bin (low i)).2).indicator (fun _ => 1) x +
      (Ico (bin (high i)).1 (bin (high i)).2).indicator (fun _ => 1) x := by
  have h1 := bin_lt (low i)
  have h2 := bin_lt (high i)
  rw [low_fst] at *
  rw [high_snd] at *
  rw [low_snd] at *
  rw [← Ico_union_Ico_eq_Ico h1.le h2.le, indicator_union_of_disjoint]
  rw [Set.disjoint_left]; intro y hy hz; exact hy.2.not_ge hz.1

/-- Each point of [0,1) lies in one leaf. -/
theorem IsTree.cover (h : IsTree n T) (x : ℝ) :
    ∑ i ∈ leaves T, (Ico (bin i).1 (bin i).2).indicator (fun _ => (1:ℝ)) x = (Ico 0 1).indicator (fun _ => 1) x := by
  rw [h.sum_leaves, Finset.sum_eq_zero fun i _ => by rw [bin_split i]; ring]
  simp [bin]

/-- **The leaves are a partition** of [0,1) into bins. -/
theorem IsTree.partition (h : IsTree n T) : FreePartition (leafBins T) := by
  have key : ∀ i ∈ leaves T, ∀ j ∈ leaves T, ∀ x, x ∈ Ico (bin i).1 (bin i).2 → x ∈ Ico (bin j).1 (bin j).2 → i = j := by
    intro i hi j hj x hx hy
    by_contra hne
    have h1 := h.cover x
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i =>
      (Ico (bin i).1 (bin i).2).indicator (fun _ => (1:ℝ)) x) (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
      fun i _ _ => indicator_nonneg (fun _ _ => zero_le_one) x
    rw [Finset.sum_pair hne, indicator_of_mem hx, indicator_of_mem hy, h1] at h2
    have h3 : (Ico (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) x
    linarith
  refine ⟨fun e he => ?_, fun _ _ => ⟨trivial, trivial⟩, fun e he d hd => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact ⟨(h.leaf hi).1.bin.1, bin_lt i, (h.leaf hi).1.bin.2⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    by_contra! hc
    obtain ⟨h1, h2, h3⟩ := hc
    refine h1 (congrArg bin (key i hi j hj (max (bin i).1 (bin j).1) ?_ ?_))
    · exact ⟨le_max_left _ _, max_lt (bin_lt i) h2⟩
    · exact ⟨le_max_right _ _, max_lt h3 (bin_lt j)⟩
  · have h1 := h.cover x
    rw [indicator_of_mem hx] at h1
    obtain ⟨i, hi, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    exact ⟨bin i, Finset.mem_image_of_mem _ hi, mem_of_indicator_ne_zero h2⟩

end OracleCount.PrunedTree
