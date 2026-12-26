module
public import Penalised.Rare
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem cap_nonneg (θ p : ℝ) (n : ℕ) (W : Path) : 0 ≤ cap θ p n W :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (value_mono θ p n W
    (show (-1/2:ℝ) ≤ 1/2 by norm_num)))

theorem fourCap_int (θ : ℝ) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    Integrable (fourCap θ p n) wiener := by
  have h := cap_int θ hp
  have g (i : ℕ) := (stationary_shift 1).integrable_comp_of_integrable (h i)
  exact ((h (n+2)).add (h (n+1))).add ((g (n+1)).add (g n))

/-- Exponential decay of the probability of missing a common cut suffices.
No independence between the failure event and any cost is required. -/
theorem deriv_of_rare_failures (θ : ℝ) {p : ℝ} (hp : 0 ≤ p) (ha : Agreement θ p)
    (s : ℕ → Set Path) {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 < ρ) (hu : ρ < 1)
    (hs : ∀ n, MeasurableSet (s n) ∧ wiener.real (s n) ≤ A*(ρ^n)^2 ∧
      ∀ W, ¬Good θ p n W → W ∈ s n) :
    ∃ c, HasDerivAt (J θ p) c 0 ∧ HasDerivAt (H θ p) c 0 := by
  let B := fun n => (s n).indicator (fourCap θ p n)
  have hB (n : ℕ) (W : Path) : 0 ≤ B n W ∧ (¬ Good θ p n W → fourCap θ p n W ≤ B n W) := by
    constructor
    · exact Set.indicator_nonneg (fun x _ =>
        add_nonneg (add_nonneg (cap_nonneg _ _ _ _) (cap_nonneg _ _ _ _))
          (add_nonneg (cap_nonneg _ _ _ _) (cap_nonneg _ _ _ _))) W
    · intro h
      exact le_of_eq (Set.indicator_of_mem ((hs n).2.2 W h) _).symm
  apply deriv_of_summable_cuts θ hp ha B
    (fun n => (fourCap_int θ hp n).indicator (hs n).1) (fun n => Eventually.of_forall (hB n))
  apply (poly_geom (capConstant θ p) (A+moment4) hρ hu).of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (integral_nonneg fun W => (hB n W).1)]
  unfold B
  rw [integral_indicator (hs n).1]
  exact rare_cap θ hp n hA (pow_pos hρ n) (pow_le_one₀ hρ.le hu.le) (hs n).2.1

theorem deriv_of_marks (θ : ℝ) {p : ℝ} (hp : 0 ≤ p) (ha : Agreement θ p)
    (E : ℕ → Set Path) (hm : ∀ i, MeasurableSet (E i)) (hi : iIndepSet E wiener)
    {δ : ℝ} (hd : 0 < δ) (ht : ∀ i, δ ≤ wiener.real (E i))
    (hg : ∀ n i : ℕ, 12*(i+1) ≤ n → ∀ W ∈ E i, Good θ p n W) :
    ∃ c, HasDerivAt (J θ p) c 0 ∧ HasDerivAt (H θ p) c 0 := by
  obtain ⟨s,_,_,hA,hρ,hu,hs⟩ := marks_bound θ p E hm hi hd ht hg
  exact deriv_of_rare_failures θ hp ha s hA hρ hu hs

end OracleCount.Penalised.Local
