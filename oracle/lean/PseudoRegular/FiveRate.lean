module

public import PseudoRegular.LevelNoFour
public import PseudoRegular.FiveSaving
public import PseudoRegular.ThinningRate
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Both strictness witnesses give inequalities on the very same level
set, even though their marked blocks need not coincide. -/
theorem five_pointwise (h : IsBrownianReal W P) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ v : ℝ × Ω ∂volume.prod P,
      let Z := levelSet W v (28*n)
      thinCost false 1 Z / 2 + (fiveMarks h false n v).card / 2 ≤ thinCost true 1 Z ∧
      thinCost true 1 Z + (fiveMarks h true n v).card / 2 ≤ thinCost false 1 Z := by
  have hN : 0 < 28*(n:ℝ) := by positivity
  filter_upwards [levelSet_compact h hN,levelSet_noFour h hN,
    fiveMarks_pattern h false n,fiveMarks_pattern h true n] with v hc hz hf hs
  have he : ∀ t ∈ Icc (0:ℝ) (28*n), t ∈ levelSet W v (28*n) ↔
      v.1 + W t.toNNReal v.2 = 0 := fun _ ht => and_iff_right ht
  exact ⟨five_forced_cost hc hz (hf _ he),five_saving_cost hc (hs _ he)⟩

/-- The mass of successful blocks of either kind, with Lebesgue initial
height restricted to the fixed finite band. -/
def fiveMass (h : IsBrownianReal W P) (s : Bool) : ℝ :=
  (volume.prod (P.map (windowMk h 0 28))).real (fiveTest s)

theorem fiveMass_pos (h : IsBrownianReal W P) (s : Bool) : 0 < fiveMass h s :=
  fiveTest_pos h s

theorem five_integrated (h : IsBrownianReal W P) {n : ℕ} (hn : 0 < n)
    (hint : ∀ r, Integrable (fun v => thinCost r 1 (levelSet W v (28*n))) (volume.prod P)) :
    let N := 28*(n:ℝ)
    N * thinRate W P false N / 2 + n * fiveMass h false / 2 ≤ N * thinRate W P true N ∧
    N * thinRate W P true N + n * fiveMass h true / 2 ≤ N * thinRate W P false N := by
  let N := 28*(n:ℝ)
  let f := fun r v => thinCost r 1 (levelSet W v N)
  let g := fun s v => ((fiveMarks h s n v).card : ℝ)
  let μ := (volume : Measure ℝ).prod P
  have hN : 0 < N := by unfold N; positivity
  have hf (r) : Integrable (f r) μ := hint r
  have hg (s) : Integrable (g s) μ := fiveMarks_integrable h s n
  have hr (r) : N * thinRate W P r N = ∫ v, f r v ∂μ :=
    mul_div_cancel₀ _ hN.ne'
  have hm (s) : (∫ v, g s v ∂μ) = n * fiveMass h s := fiveMarks_integral h s n
  have h1 := integral_mono_ae (((hf false).div_const 2).add ((hg false).div_const 2))
    (hf true) ((five_pointwise h hn).mono fun _ h => h.1)
  have h2 := integral_mono_ae ((hf true).add ((hg true).div_const 2))
    (hf false) ((five_pointwise h hn).mono fun _ h => h.2)
  simp only [Pi.add_apply] at h1 h2
  rw [integral_add ((hf false).div_const 2) ((hg false).div_const 2),
    integral_div,integral_div,hm false] at h1
  rw [integral_add (hf true) ((hg true).div_const 2),integral_div,hm true] at h2
  dsimp only
  rw [hr false,hr true]
  exact ⟨h1,h2⟩

/-- Quantified separation at the limiting rates, given the tiling estimate. -/
theorem five_separation (h : IsBrownianReal W P)
    (hint : ∀ r, ∀ d : ℝ, 0 < d →
      Integrable (fun v => thinCost r 1 (levelSet W v d)) (volume.prod P))
    (ht : ∀ r, ∃ C, TilingEstimate (thinRate W P r) C) :
    ∃ a b : ℝ, Tendsto (thinRate W P true) atTop (𝓝 a) ∧
      Tendsto (thinRate W P false) atTop (𝓝 b) ∧
      b/2 + fiveMass h false/(2*28) ≤ a ∧ a + fiveMass h true/(2*28) ≤ b ∧
      0 < b ∧ b/2 < a ∧ a < b := by
  obtain ⟨_,h₁⟩ := ht true
  obtain ⟨_,h₂⟩ := ht false
  refine thinning_separation h₁ h₂ (by norm_num : (0:ℝ) < 28)
    (fiveMass_pos h false) (fiveMass_pos h true) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact five_integrated h hn (fun r => hint r _ (by positivity))

end OracleCount.PseudoRegular
