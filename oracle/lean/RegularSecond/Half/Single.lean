module

public import RegularSecond.Half.Mesh

/-! # One piece, wherever it is

A block of consecutive bins in one piece of the line depends on the grid only through h, the first
edge and the number of bins. So the list has polynomial length, however far away the piece is. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ}

/-- The window that contains all bins of piece i. -/
def pieceWindow (i : ℤ) : Set ℝ := Icc ((i:ℝ) - 2) (i + 4)

theorem cell_shift (h a : ℝ) (k j : ℤ) : cell h a (k + j) = cell h (a + k * h) j := by
  unfold cell
  congr 1 <;> push_cast <;> ring

theorem mass_shift (f : ℝ → ℝ) (h a : ℝ) (k j : ℤ) :
    mass f h a (k + j) = mass f h (a + k * h) j := by rw [mass, mass, cell_shift]

theorem count_shift {n : ℕ} {h : ℝ} (hh : 0 < h) (a : ℝ) (X : Fin n → ℝ) (k j : ℤ) :
    count h a X (k + j) = count h (a + k * h) X j := by
  rw [count_eq hh, count_eq hh, cell_shift]

/-- Bins in U hold at most the mass of U. -/
theorem sum_mass_le (hf : Density f f') {h a : ℝ} (hh : 0 < h) {J : Finset ℤ} {U : Set ℝ}
    (_hU : MeasurableSet U) (hJ : ∀ j ∈ J, cell h a j ⊆ U) :
    ∑ j ∈ J, mass f h a j ≤ ∫ x in U, f x := by
  unfold mass
  rw [← integral_biUnion_finset J (fun j _ => measurableSet_cell h a j)
    (fun i _ j _ hij => cell_disjoint hh hij) fun j _ => hf.integrable.integrableOn]
  exact setIntegral_mono_set hf.integrable.integrableOn (.of_forall fun x => hf.nonneg x)
    (Filter.EventuallySubset.of_subset (iUnion₂_subset hJ))

/-- The bound for a finite list T of pieces, uniformly over all grids and all blocks. -/
theorem single_bound (hf : Density f f') {F : ℝ} (hF1 : 1 ≤ F) (hF : ∀ x, f x ≤ F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} {T : Finset ℤ} {H s : ℝ} {φ Q : ℤ → ℝ}, 0 < n →
    1 / (n:ℝ) ≤ H → 0 ≤ s → (∀ i ∈ T, 0 < φ i ∧ 0 < Q i) →
    (∀ i ∈ T, ∀ x ∈ pieceWindow i, f x ≤ φ i) → (∀ i ∈ T, ∫ x in pieceWindow i, f x ≤ Q i) →
    ∃ E : Set (Fin n → ℝ), (sampleLaw f n).real E ≤ T.card * (K * n ^ 12 * exp (-2 * s)) ∧
      ∀ X ∉ E, ∀ h a, H ≤ h → h ≤ 1 → ∀ i ∈ T, ∀ (j₀ : ℤ) (m : ℕ), (i:ℝ) - 1 ≤ a + j₀ * h →
        a + (j₀ + m) * h ≤ i + 2 + h →
        ∑ j ∈ Finset.Ico j₀ (j₀ + m), binGain (n * mass f h a j) (count h a X j) ≤
          gainBound s (2 * (n * h * φ i)) (n * Q i) + 2 / n := by
  classical
  obtain ⟨K, hK, mesh⟩ := mesh_bound hf
  refine ⟨(6 * (120 * 25 * F) ^ 2) * K, by positivity, ?_⟩
  intro n T H s φ Q hn hnH hs hpos hφ hQ
  have hs' := hf.isProbability_sample n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hnH
  have hM : (1:ℝ) ≤ 5 * n := by linarith
  set η : ℝ := 1 / (12 * n ^ 3 * (5 * n) * F) with hη
  have hη4 : η ≤ 1/4 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h1 : (1:ℝ) ≤ n ^ 3 * n * F :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn') hn') hF1
    linarith
  let J (i : ℤ) : ℕ → ℝ → ℝ → Finset ℤ := fun k h₀ a₀ =>
    (Finset.Ico (0:ℤ) k).filter fun j => a₀ + j * h₀ ≤ i + 2 + 1/4
  have hbins (i : ℤ) (k : ℕ) (h₀ a₀ h a : ℝ) (h1 : H ≤ h₀) (h2 : h₀ ≤ 1)
      (h4 : (i:ℝ) - 1 ≤ a₀) (hk : k ∈ Finset.range (4 * n + 1))
      (hN : Near (5 * n) η h₀ a₀ h a) (j : ℤ) (hj : j ∈ J i k h₀ a₀) :
      cell h a j ⊆ pieceWindow i := by
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj3, hj4⟩ := Finset.mem_Ico.mp hj1
    have hj5 : (0:ℝ) ≤ j := by exact_mod_cast hj3
    have hj6 : (j:ℝ) + 1 ≤ 5 * n := by
      have h5 : j + 1 ≤ 4 * n := by have := Finset.mem_range.mp hk; omega
      have h6 : (j:ℝ) + 1 ≤ 4 * n := by exact_mod_cast h5
      linarith
    have g1 := abs_le.mp (hN.edge (j := j) (abs_le.mpr ⟨by linarith, by linarith⟩))
    have g2 := abs_le.mp (hN.edge (j := (j:ℝ) + 1) (abs_le.mpr ⟨by linarith, by linarith⟩))
    have g3 : 0 ≤ j * h₀ := mul_nonneg hj5 (hH.le.trans h1)
    rintro x ⟨hx1, hx2⟩
    exact ⟨by linarith, by linarith⟩
  have hone (i : ℤ) (hi : i ∈ T) := by
    obtain ⟨p1, p2⟩ := hpos i hi
    have hη0 : 0 ≤ η := by positivity
    exact mesh hF1 hF (κ := ℕ) (S := Finset.range (4 * n + 1)) (n := n) (J := J i) (M := 5 * n)
      (H := H) (p := (i:ℝ) - 1) (s := s) (φ := fun _ => φ i) (Q := fun _ => Q i) hn hnH hM hs
      (fun _ _ => ⟨p1, p2⟩)
      (fun k hk h a j hj => by
        obtain ⟨hj3, hj4⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
        have hj5 : (0:ℝ) ≤ j := by exact_mod_cast hj3
        have h5 : j + 1 ≤ 4 * n := by have := Finset.mem_range.mp hk; omega
        have h6 : (j:ℝ) + 1 ≤ 4 * n := by exact_mod_cast h5
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      (fun k hk h₀ a₀ h a h1 h2 _ h4 _ hN j hj x hx =>
        hφ i hi x (hbins i k h₀ a₀ h a h1 h2 h4 hk hN j hj hx))
      (fun k hk h₀ a₀ h1 h2 h4 _ => (sum_mass_le hf (hH.trans_le h1) measurableSet_Icc
        fun j hj => hbins i k h₀ a₀ h₀ a₀ h1 h2 h4 hk (by simpa [Near] using hη0) j hj).trans
          (hQ i hi))
  choose! E hE1 hE2 using hone
  refine ⟨⋃ i ∈ T, E i, ?_, ?_⟩
  · calc _ ≤ ∑ i ∈ T, (sampleLaw f n).real (E i) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ T, 6 * (120 * 25 * F) ^ 2 * K * n ^ 12 * exp (-2 * s) := by
          refine Finset.sum_le_sum fun i hi => (hE1 i hi).trans ?_
          have h1 : √(n:ℝ) ≤ n := by
            rw [sqrt_le_left (by linarith)]; nlinarith
          have h2 : (((Finset.range (4 * n + 1)).card : ℕ) : ℝ) ≤ 6 * n := by
            rw [Finset.card_range]; push_cast; linarith
          calc _ ≤ 6 * n * (120 * n ^ 3 * (5 * n) ^ 2 * F) ^ 2 * (K * n * exp (-2 * s)) := by
                gcongr
            _ = _ := by ring
      _ = _ := by simp
  · intro X hX h a h1 h2 i hi j₀ m h3 h4
    have hh : 0 < h := hH.trans_le h1
    have hX' : X ∉ E i := fun hx => hX (mem_iUnion₂.mpr ⟨i, hi, hx⟩)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨p1, p2⟩ := hpos i hi
      simp only [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty]
      unfold gainBound
      positivity
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have h5 : a + j₀ * h ≤ i - 1 + 3 := by nlinarith
    have hmn : m ≤ 4 * n := by
      have g1 : ((m:ℝ) - 1) * h ≤ 3 := by linarith
      have g2 : ((m:ℝ) - 1) * (1 / n) ≤ 3 :=
        (mul_le_mul_of_nonneg_left (hnH.trans h1) (by linarith)).trans g1
      rw [mul_one_div, div_le_iff₀ (by linarith)] at g2
      have : (m:ℝ) ≤ 4 * n := by linarith
      exact_mod_cast this
    have hk : m ∈ Finset.range (4 * n + 1) := Finset.mem_range.mpr (by omega)
    obtain ⟨h₀, a₀, -, -, -, -, hN, hg⟩ := hE2 i hi X hX' h (a + j₀ * h) h1 h2 h3 h5
    have hg := hg m hk
    have hJ : J i m h₀ a₀ = Finset.Ico (0:ℤ) m := by
      refine Finset.filter_true_of_mem fun j hj => ?_
      obtain ⟨hj3, hj4⟩ := Finset.mem_Ico.mp hj
      have hj5 : (0:ℝ) ≤ j := by exact_mod_cast hj3
      have hj6 : (j:ℝ) + 1 ≤ m := by exact_mod_cast hj4
      have hj7 : (m:ℝ) ≤ 4 * n := by exact_mod_cast hmn
      have g1 := abs_le.mp (hN.edge (j := j) (abs_le.mpr ⟨by linarith, by linarith⟩))
      nlinarith [mul_le_mul_of_nonneg_right hj6 hh.le]
    rw [hJ] at hg
    refine le_trans (le_of_eq ?_) hg
    rw [show Finset.Ico j₀ (j₀ + m) = (Finset.Ico (0:ℤ) m).image (fun j => j₀ + j) by
      rw [Finset.image_add_left_Ico, add_zero],
      Finset.sum_image fun _ _ _ _ h => add_left_cancel h]
    exact Finset.sum_congr rfl fun j _ => by rw [mass_shift, count_shift hh]

end OracleCount.RegularSecond
