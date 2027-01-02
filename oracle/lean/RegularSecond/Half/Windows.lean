module

public import RegularSecond.Half.Energy
public import RegularSecond.Half.Single

/-! # Mass, energy and height of a piece -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ}

/-- A window with some room on both sides. -/
def wide (i : ℤ) : Set ℝ := Icc ((i:ℝ) - 3) (i + 5)

/-- The mass of the wide window. -/
def pMass (f : ℝ → ℝ) (i : ℤ) : ℝ := ∫ x in wide i, f x

/-- The energy of the wide window. -/
def pEnergy (f f' : ℝ → ℝ) (i : ℤ) : ℝ :=
  (∫ p in wide i ×ˢ wide i, quot f' p ^ 2) + 8 * ∫ x in wide i, f x ^ 2

/-- The bound for f on the window. -/
def height (P E : ℝ) : ℝ := 3/2 * √(P * √E)

/-- Every point lies in boundedly many windows. -/
theorem summable_wide {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → ℝ} {pr : α → ℝ}
    (hq : Measurable pr) (hg : Integrable g ν) (h0 : ∀ x, 0 ≤ g x) :
    Summable fun i : ℤ => ∫ x in pr ⁻¹' wide i, g x ∂ν := by
  let S : ℤ → Set α := fun i => pr ⁻¹' Ico (i:ℝ) (i + 1)
  have hS (i) : MeasurableSet (S i) := hq measurableSet_Ico
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => hij ?_
    rw [← Int.floor_eq_iff.mpr ⟨hi.1, hi.2⟩, ← Int.floor_eq_iff.mpr ⟨hj.1, hj.2⟩]
  have h1 : Summable fun i : ℤ => ∫ x in S i, g x ∂ν :=
    (hasSum_integral_iUnion hS hd hg.integrableOn).summable
  have h2 : Summable fun i : ℤ => ∑ k ∈ Finset.Icc (-3:ℤ) 5, ∫ x in S (i + k), g x ∂ν :=
    summable_sum fun k _ => h1.comp_injective (add_left_injective k)
  refine .of_nonneg_of_le (fun i => integral_nonneg h0) (fun i => ?_) h2
  rw [← integral_biUnion_finset _ (fun k _ => hS (i + k))
    (fun a _ b _ hab => hd fun h => hab (add_left_cancel h)) fun _ _ => hg.integrableOn]
  refine setIntegral_mono_set hg.integrableOn (.of_forall h0)
    (Filter.EventuallySubset.of_subset fun x hx => ?_)
  obtain ⟨h3, h4⟩ : pr x ∈ wide i := hx
  refine mem_iUnion₂.mpr ⟨⌊pr x⌋ - i, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · have : i - 3 ≤ ⌊pr x⌋ := Int.le_floor.mpr (by push_cast; exact h3)
    omega
  · have : ⌊pr x⌋ ≤ i + 5 := by
      have := (Int.floor_le (pr x)).trans h4
      exact_mod_cast this
    omega
  · change pr x ∈ Ico _ _
    rw [add_sub_cancel]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem pMass_nonneg (hf : Density f f') (i : ℤ) : 0 ≤ pMass f i :=
  integral_nonneg fun x => hf.nonneg x

theorem pEnergy_nonneg (f f' : ℝ → ℝ) (i : ℤ) : 0 ≤ pEnergy f f' i :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))

variable (hf : DensityHalf f f')
include hf

theorem summable_energy : Summable (pEnergy f f') := by
  refine Summable.add ?_ (Summable.mul_left 8 ?_)
  · have h1 := summable_wide (ν := volume.prod volume) measurable_fst hf.half fun _ => sq_nonneg _
    refine .of_nonneg_of_le (fun i => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_) h1
    exact setIntegral_mono_set hf.half.integrableOn (.of_forall fun _ => sq_nonneg _)
      (Filter.EventuallySubset.of_subset fun p hp => hp.1)
  · exact summable_wide (ν := volume) (pr := id) measurable_id hf.sq.integrable_sq
      fun _ => sq_nonneg _

theorem pMass_le (i : ℤ) : pMass f i ≤ √(pEnergy f f' i) := by
  have : IsFiniteMeasure (volume.restrict (wide i)) := ⟨by simp [wide]⟩
  have h1 := sq_integral_le (hf.sq.restrict (wide i))
  have h2 : (volume.restrict (wide i)).real univ = 8 := by
    rw [measureReal_restrict_apply_univ, wide, Real.volume_real_Icc_of_le (by linarith)]; ring
  rw [h2] at h1
  refine le_sqrt_of_sq_le (h1.trans (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)))

/-- **Height of a piece.** -/
theorem le_height {i : ℤ} {x : ℝ} (hx : x ∈ pieceWindow i) :
    f x ≤ height (pMass f i) (pEnergy f f' i) := by
  set P := pMass f i
  set A := √(pEnergy f f' i)
  have hP : 0 ≤ P := pMass_nonneg hf.toDensity i
  have hPA : P ≤ A := pMass_le hf i
  have key {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) : f x ≤ P / (2 * l) + l * A := by
    have hI : Icc (x - l) (x + l) ⊆ wide i :=
      Icc_subset_Icc (by linarith [hx.1]) (by linarith [hx.2])
    refine (hf.le_mass_add (x := x) hl).trans ?_
    gcongr
    · exact setIntegral_mono_set hf.integrable.integrableOn (.of_forall hf.nonneg)
        (Filter.EventuallySubset.of_subset hI)
    · refine sqrt_le_sqrt ((setIntegral_mono_set hf.half.integrableOn (.of_forall fun _ => sq_nonneg _)
        (Filter.EventuallySubset.of_subset (prod_mono hI hI))).trans ?_)
      exact le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))
  unfold height
  rcases hP.eq_or_lt with h | h
  · rw [← h] at key ⊢
    simp only [zero_mul, sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hA : 0 ≤ A := sqrt_nonneg _
    have h1 := key (l := min 1 (ε / (A + 1))) (by positivity) (min_le_left _ _)
    have h2 : min 1 (ε / (A + 1)) * A ≤ ε := by
      calc _ ≤ ε / (A + 1) * (A + 1) := by
            gcongr
            · exact min_le_right _ _
            · linarith
        _ = ε := by field_simp
    simp only [zero_div, zero_add] at h1 ⊢
    linarith
  · have hA : 0 < A := h.trans_le hPA
    have hr : 0 < √(P * A) := sqrt_pos.mpr (by positivity)
    have hs : √(P * A) ^ 2 = P * A := sq_sqrt (by positivity)
    have h1 := key (l := √(P * A) / A) (by positivity) (by
      rw [div_le_one hA, sqrt_le_left hA.le]; nlinarith)
    have h2 : P / (2 * (√(P * A) / A)) = √(P * A) / 2 := by
      field_simp; linarith
    have h3 : √(P * A) / A * A = √(P * A) := by field_simp
    rw [h2, h3] at h1
    linarith

/-- A density in $H^{3/2}$ is bounded. -/
theorem exists_sup : ∃ F : ℝ, 1 ≤ F ∧ ∀ x, f x ≤ F := by
  refine ⟨1 + √(∫ p, quot f' p ^ 2), by linarith [sqrt_nonneg (∫ p, quot f' p ^ 2)], fun x => ?_⟩
  refine (hf.le_mass_add (x := x) one_pos).trans (add_le_add ?_ ?_)
  · have h1 : ∫ u in Icc (x - 1) (x + 1), f u ≤ 1 := by
      rw [← hf.mass]
      exact setIntegral_le_integral hf.integrable (.of_forall hf.nonneg)
    linarith
  · rw [one_mul]
    exact sqrt_le_sqrt (setIntegral_le_integral hf.half (.of_forall fun _ => sq_nonneg _))

end OracleCount.RegularSecond
