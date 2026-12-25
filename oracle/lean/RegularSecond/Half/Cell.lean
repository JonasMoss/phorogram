module

public import RegularSecond.Half.CellBound
public import RegularSecond.Shared.Loss

/-! # All grids near a given one

The grids whose edges are within η of those of the grid (h₀, a₀) share a list of cores. Off one
event they all satisfy the same bound. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- The grid (h, a) is close to (h₀, a₀) at all edges with index at most M. -/
def Near (M η h₀ a₀ h a : ℝ) : Prop := |a - a₀| + M * |h - h₀| ≤ η

theorem Near.edge {M η h₀ a₀ h a : ℝ} (H : Near M η h₀ a₀ h a) {j : ℝ} (hj : |j| ≤ M) :
    |(a + j * h) - (a₀ + j * h₀)| ≤ η := by
  refine le_trans ?_ H
  rw [show (a + j * h) - (a₀ + j * h₀) = (a - a₀) + j * (h - h₀) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  gcongr

def core (h₀ a₀ η : ℝ) (j : ℤ) : Set ℝ := Ioc (a₀ + j * h₀ + η) (a₀ + (j + 1) * h₀ - η)

def rim (h₀ a₀ η : ℝ) (j : ℤ) : Set ℝ :=
  Ioc (a₀ + j * h₀ - η) (a₀ + j * h₀ + η) ∪
    Ioc (a₀ + (j + 1) * h₀ - η) (a₀ + (j + 1) * h₀ + η)

/-- The points that change bins inside the cell. -/
def outer (h₀ a₀ η : ℝ) (J : Finset ℤ) : Set ℝ :=
  (⋃ j ∈ J, rim h₀ a₀ η j) \ ⋃ j ∈ J, core h₀ a₀ η j

theorem measurableSet_core (h₀ a₀ η : ℝ) (j : ℤ) : MeasurableSet (core h₀ a₀ η j) :=
  measurableSet_Ioc

theorem measurableSet_rim (h₀ a₀ η : ℝ) (j : ℤ) : MeasurableSet (rim h₀ a₀ η j) :=
  measurableSet_Ioc.union measurableSet_Ioc

theorem measurableSet_outer (h₀ a₀ η : ℝ) (J : Finset ℤ) : MeasurableSet (outer h₀ a₀ η J) :=
  (Finset.measurableSet_biUnion J fun j _ => measurableSet_rim h₀ a₀ η j).diff
    (Finset.measurableSet_biUnion J fun j _ => measurableSet_core h₀ a₀ η j)

theorem core_subset {M η h₀ a₀ h a : ℝ} (H : Near M η h₀ a₀ h a) {j : ℤ}
    (hj : |(j:ℝ)| ≤ M) (hj' : |(j:ℝ) + 1| ≤ M) : core h₀ a₀ η j ⊆ cell h a j := by
  have h1 := abs_le.mp (H.edge hj)
  have h2 := abs_le.mp (H.edge hj')
  exact Ioc_subset_Ioc (by linarith) (by linarith)

theorem cell_diff_subset {M η h₀ a₀ h a : ℝ} (hh : 0 < h) (H : Near M η h₀ a₀ h a) {J : Finset ℤ}
    (hJ : ∀ j ∈ J, |(j:ℝ)| ≤ M ∧ |(j:ℝ) + 1| ≤ M) {j : ℤ} (hj : j ∈ J) :
    cell h a j \ core h₀ a₀ η j ⊆ outer h₀ a₀ η J := by
  rintro x ⟨hx, hxc⟩
  have h1 := abs_le.mp (H.edge (hJ j hj).1)
  have h2 := abs_le.mp (H.edge (hJ j hj).2)
  refine ⟨mem_iUnion₂.mpr ⟨j, hj, ?_⟩, fun hx' => ?_⟩
  · obtain ⟨hx1, hx2⟩ := hx
    rcases le_or_gt x (a₀ + j * h₀ + η) with h3 | h3
    · exact Or.inl ⟨by linarith, h3⟩
    · refine Or.inr ⟨?_, by linarith⟩
      by_contra h4
      exact hxc ⟨h3, not_lt.mp h4⟩
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx'
    rcases eq_or_ne i j with rfl | hij
    · exact hxc hxi
    · exact Set.disjoint_left.mp (cell_disjoint hh hij)
        (core_subset H (hJ i hi).1 (hJ i hi).2 hxi) hx

variable {f f' : ℝ → ℝ}

/-- The law of one observation. -/
def law (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f x)

theorem setIntegral_le_length (hf : Density f f') {F : ℝ} (hF : ∀ x, f x ≤ F) {u v : ℝ}
    (huv : u ≤ v) : ∫ x in Ioc u v, f x ≤ (v - u) * F := by
  calc _ ≤ ∫ _ in Ioc u v, F := setIntegral_mono hf.integrable.integrableOn
        (integrableOn_const measure_Ioc_lt_top.ne) hF
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc_of_le huv, smul_eq_mul]

theorem law_outer_le (hf : Density f f') {F : ℝ} (hF : ∀ x, f x ≤ F) {h₀ a₀ η : ℝ} (hη : 0 ≤ η)
    (J : Finset ℤ) : (law f).real (outer h₀ a₀ η J) ≤ J.card * (4 * η * F) := by
  have := hf.isProbability
  have : IsProbabilityMeasure (law f) := this
  calc _ ≤ (law f).real (⋃ j ∈ J, rim h₀ a₀ η j) := measureReal_mono sdiff_subset (measure_ne_top _ _)
    _ ≤ ∑ j ∈ J, (law f).real (rim h₀ a₀ η j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ J, 4 * η * F := Finset.sum_le_sum fun j _ => by
        refine (measureReal_union_le _ _).trans ?_
        rw [law, hf.law_real measurableSet_Ioc, hf.law_real measurableSet_Ioc]
        have h1 := setIntegral_le_length hf hF
          (show a₀ + j * h₀ - η ≤ a₀ + j * h₀ + η by linarith)
        have h2 := setIntegral_le_length hf hF
          (show a₀ + (j + 1) * h₀ - η ≤ a₀ + (j + 1) * h₀ + η by linarith)
        linarith
    _ = _ := by simp

/-- **A cell of grids.** Off one event of small probability the gain of the bins in J is bounded
for all grids in the cell. -/
theorem near_bound (hf : Density f f') : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {F : ℝ}, (∀ x, f x ≤ F) → ∀ {n : ℕ} {J : Finset ℤ} {M η h₀ a₀ s m L : ℝ}, 0 < n →
    0 < h₀ → 0 ≤ η → (∀ j ∈ J, |(j:ℝ)| ≤ M ∧ |(j:ℝ) + 1| ≤ M) → 0 ≤ s → 0 < m → 0 < L →
    n * (J.card * (4 * η * F)) ≤ 1 / (n:ℝ) ^ 2 →
    (∀ h a, 0 < h → Near M η h₀ a₀ h a → ∀ j ∈ J, n * mass f h a j ≤ m) →
    ∑ j ∈ J, n * mass f h₀ a₀ j ≤ L →
    ∃ E : Set (Fin n → ℝ), (sampleLaw f n).real E ≤ K * √n * exp (-2 * s) ∧
      ∀ X ∉ E, ∀ h a, 0 < h → Near M η h₀ a₀ h a →
        ∑ j ∈ J, binGain (n * mass f h a j) (count h a X j) ≤ gainBound s m L + 2 / n := by
  have hp := hf.isProbability
  have : IsProbabilityMeasure (law f) := hp
  obtain ⟨K, hK, H⟩ := core_tail (law f)
  refine ⟨K, hK, ?_⟩
  intro F hF n J M η h₀ a₀ s m L hn hh₀ hη hJ hs hm0 hL0 hκ hm hL
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hN₀ : Near M η h₀ a₀ h₀ a₀ := by simpa [Near] using hη
  have hmr (h a : ℝ) (j : ℤ) : (law f).real (cell h a j) = mass f h a j :=
    hf.law_real (measurableSet_cell h a j)
  have hsub (j) (hj : j ∈ J) : core h₀ a₀ η j ⊆ cell h₀ a₀ j :=
    core_subset hN₀ (hJ j hj).1 (hJ j hj).2
  have hcm (j) (hj : j ∈ J) : n * (law f).real (core h₀ a₀ η j) ≤ n * mass f h₀ a₀ j := by
    rw [← hmr]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (hsub j hj)) (Nat.cast_nonneg n)
  have hO : n * (law f).real (outer h₀ a₀ η J) ≤ 1 / (n:ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (law_outer_le hf hF hη J) (Nat.cast_nonneg n)).trans hκ
  refine ⟨_, H (C := core h₀ a₀ η) (O := outer h₀ a₀ η J) (J := J) (s := s) (m := m) (L := L) hn
    (measurableSet_core h₀ a₀ η) (measurableSet_outer h₀ a₀ η J)
    (fun i hi j hj hij => (cell_disjoint hh₀ hij).mono (hsub i hi) (hsub j hj))
    (fun j hj => Set.disjoint_left.mpr fun x hx hx' => hx'.2 (mem_iUnion₂.mpr ⟨j, hj, hx⟩))
    hs hm0 hL0 (fun j hj => (hcm j hj).trans (hm h₀ a₀ hh₀ hN₀ j hj))
    ((Finset.sum_le_sum hcm).trans hL) (hO.trans ?_), ?_⟩
  · exact (div_le_one (by positivity)).mpr (one_le_pow₀ hn')
  · intro X hX h a hh hNear
    have h1 := gain_le_core (μ := law f) (B := cell h a) (C := core h₀ a₀ η)
      (O := outer h₀ a₀ η J) (m := m) (κ := 1 / (n:ℝ) ^ 2)
      (fun i _ j _ hij => cell_disjoint hh hij)
      (fun j hj => core_subset hNear (hJ j hj).1 (hJ j hj).2)
      (fun j hj => cell_diff_subset hh hNear hJ hj)
      (fun j hj => by rw [hmr]; exact hm h a hh hNear j hj) hm0.le
      (fun j hj => by
        rw [← mul_sub, ← measureReal_sdiff (core_subset hNear (hJ j hj).1 (hJ j hj).2)
          (measurableSet_core h₀ a₀ η j)]
        exact (mul_le_mul_of_nonneg_left (measureReal_mono (cell_diff_subset hh hNear hJ hj))
          (Nat.cast_nonneg n)).trans hO) (by positivity) X
    simp only [hmr] at h1
    simp only [count_eq hh]
    have h2 : coreSum (law f) n J (core h₀ a₀ η) (outer h₀ a₀ η J) m (draw n X) <
      gainBound s m L := not_le.mp hX
    have h3 : 2 * (1 / (n:ℝ) ^ 2) * n = 2 / n := by field_simp
    linarith

end OracleCount.RegularSecond
