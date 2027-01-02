module

public import PseudoRegular.PositiveOverlap
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! # Simultaneous starting values across separated windows

The starting level on each window is the sum of the preceding gap increments,
up to a shift determined by the observed window paths. The cumulative sum
map is triangular, so a gap law with a density suffices even if the observable
of the window paths kept in the final pair loses information.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {n : ℕ}
local notation "V" => (Fin n → ℝ)

private def negPrefix (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun z i := - ∑ j ∈ Finset.Iic i, z j
  map_add' x y := by
    ext i
    simp [Finset.sum_add_distrib,add_comm]
  map_smul' r x := by
    ext i
    simp [Finset.mul_sum]

private theorem negPrefix_det (n : ℕ) : LinearMap.det (negPrefix n) ≠ 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
  apply eq_bot_iff.mpr
  intro x hx
  have h : negPrefix n x = 0 := hx
  change x = 0
  funext i
  refine (wellFounded_lt (α := Fin n)).induction (C := fun k => x k = 0) i ?_
  · intro i ih
    have he : -(∑ j ∈ Finset.Iic i, x j) = 0 := congrFun h i
    rw [Finset.sum_eq_single i (fun j hj hne =>
      ih j (lt_of_le_of_ne (Finset.mem_Iic.mp hj) hne)) (by simp), neg_eq_zero] at he
    exact he

private theorem negPrefix_null {A : Set V} (hs : MeasurableSet A)
    (hz : volume A = 0) (t : V) : volume ((fun g => t + negPrefix n g) ⁻¹' A) = 0 := by
  have hm : Measurable (negPrefix n) := (negPrefix n).continuous_of_finiteDimensional.measurable
  have ha : MeasurableSet ((fun z => t + z) ⁻¹' A) := (measurable_const.add measurable_id) hs
  change volume (negPrefix n ⁻¹' ((fun z => t + z) ⁻¹' A)) = 0
  rw [← Measure.map_apply hm ha, Real.map_linearMap_volume_pi_eq_smul_volume_pi (negPrefix_det n),
    smul_apply, measure_preimage_add, hz, smul_zero]

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Fin n → ℝ} {c : X → Fin n → ℝ} {k : X → Y}

/-- Any observable of the window paths, paired with the negated vector
of starting values, has a law absolutely continuous with respect to
its own marginal times Lebesgue measure. -/
theorem gap_start_ac (hf : AEMeasurable F P) (hg : AEMeasurable G P)
    (hi : IndepFun F G P) (ha : P.map G ≪ volume) (hc : Measurable c) (hk : Measurable k) :
    (P.map fun ω => (k (F ω), -(fun i => c (F ω) i + ∑ j ∈ Finset.Iic i, G ω j))) ≪
      (P.map (k ∘ F)).prod volume := by
  let T : X × V → Y × V := fun p => (k p.1, -c p.1 + negPrefix n p.2)
  have hT : Measurable T :=
    (hk.comp measurable_fst).prodMk ((hc.comp measurable_fst).neg.add
      ((negPrefix n).continuous_of_finiteDimensional.measurable.comp measurable_snd))
  have he : (fun ω => (k (F ω), -(fun i => c (F ω) i + ∑ j ∈ Finset.Iic i, G ω j))) =
      T ∘ (fun ω => (F ω, G ω)) := by
    ext ω i <;> simp [T, negPrefix, add_comm]
  rw [he, ← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable (hf.prodMk hg),
    hi.map_prod_eq_prod_map_map hf hg, ← AEMeasurable.map_map_of_aemeasurable hk.aemeasurable hf]
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  have hz : ∀ᵐ x ∂P.map F, volume (Prod.mk (k x) ⁻¹' A) = 0 :=
    ae_of_ae_map hk.aemeasurable (Measure.measure_ae_null_of_prod_null hzero)
  rw [Measure.map_apply hT hA, Measure.prod_apply (hT hA)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hz] with x hx
  exact ha (negPrefix_null (measurable_prodMk_left hA) hx (-c x))

/-- Gaussian gap version with an a.s. identity for the starting levels.
The conditional shift may depend on the full collection of window paths.
The statistic k need only be measurable. -/
theorem gap_start_gaussian (hf : AEMeasurable F P) (hg : AEMeasurable G P)
    (hi : IndepFun F G P) {m : Fin n → ℝ} {v : Fin n → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) (hl : P.map G = Measure.pi fun i => gaussianReal (m i) (v i))
    (hc : Measurable c) (hk : Measurable k) {S : Ω → Fin n → ℝ}
    (hs : ∀ᵐ ω ∂P, ∀ i, S ω i = c (F ω) i + ∑ j ∈ Finset.Iic i, G ω j) :
    (P.map fun ω => (k (F ω), -S ω)) ≪ (P.map (k ∘ F)).prod volume := by
  have ha : P.map G ≪ volume := hl.symm ▸ (gap_equivalent m hv).2
  have he : (fun ω => (k (F ω), -S ω)) =ᵐ[P]
      (fun ω => (k (F ω), -(fun i => c (F ω) i + ∑ j ∈ Finset.Iic i, G ω j))) := by
    filter_upwards [hs] with ω h
    exact congrArg (fun y => (k (F ω), -y)) (funext h)
  rw [Measure.map_congr he]
  exact gap_start_ac hf hg hi ha hc hk

end OracleCount.PseudoRegular
