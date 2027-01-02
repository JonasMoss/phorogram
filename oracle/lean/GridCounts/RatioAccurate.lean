module
public import GridCounts.RatioLocal
public import GridCounts.RatioPhysical
import Mathlib.Tactic

/-! # Accuracy of all tied window fits

For oracle/notes/ratio-one-general.md §5, conclusion of Theorem 1.
Add the absolute discrepancies of Step 3a, the signed fluctuations
from Step 4 and the mean errors from (5.3).
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope
open GeneralPilot

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {n : ℕ} {G R ε η C A : ℝ}
  {ι : Type} [Fintype ι] {w : ι → CountWindow (cubeTime n) (G/cubeTime n) R}
  (a : CountExperiment f n C A w) {g : (Fin n → ℝ) → ℝ → ℝ}
  {S : ι → (Fin n → ℝ) → ℝ}

omit [IsProbabilityMeasure (densLaw f)] in
theorem CountExperiment.accurate_of_bounds (hf : H1Density f) (hε : 0 < ε)
    (hc : Fintype.card ι ≤ cubeTime n) (hl : ∀ i, (w i).l ∈ latticeSites 0 (1/G))
    (z : (Fin n → ℝ) × (∀ i, (w i).Path))
    (he : EqOn (leftCDF z.1) (observedMass n (draw n z.1)) (latticeSites 0 (1/G)))
    (hm : ∀ i, WindowMeans f (cubeTime n) (G/cubeTime n) (w i).x R (S i z.1) 0 ε)
    (hg : (∑ i, windowGap f n G (w i).l (w i).r (w i).x g (S i) (z.1,z.2 i)) ≤ ε*cubeTime n)
    (hfl : |∑ i, a.fluctuation S (fun _ => 0) i z| ≤ ε*cubeTime n) :
    WindowAccurate f G w (g z.1) (3*ε) z.1 := by
  intro m h
  let F := fun i => (G/cubeTime n)^(-(1:ℝ)/5) * ((m i:ℝ)-1) - (w i).reference f -
    a.fluctuation S (fun _ => 0) i z
  have hp (i : ι) : |F i| ≤
      windowGap f n G (w i).l (w i).r (w i).x g (S i) (z.1,z.2 i) + ε := by
    have ho : m i ∈ optimalCounts (latticeSites 0 (1/G))
        (histogramFee (leftCDF z.1) (g z.1) 0) (w i).l (w i).r := by
      obtain ⟨x,j,hx,hy,hbest,hcard⟩ := h i
      refine ⟨x,j,hx,hy,hbest.recost ?_,hcard⟩
      intro u hu v hv _
      simp only [windowFee,samplePrice,zero_mul,zero_div,histogramFee,he hu,he hv]
    have h₁ := abs_le.mp ((w i).gap hf (hl i) (Y := z.2 i) (S := S i) (g := g) ho)
    have h₂ := abs_le.mp (a.mean_error hf i z (S := S) (hm i))
    unfold F
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  have hu := (Finset.abs_sum_le_sum_abs F Finset.univ).trans
    (Finset.sum_le_sum fun i _ => hp i)
  unfold F at hu
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one] at hu
  rw [abs_le] at hu hfl ⊢
  constructor <;> linarith only [hu.1,hu.2,hfl.1,hfl.2,hg,mul_le_mul_of_nonneg_right hc hε.le]

theorem CountExperiment.accurate (hf : H1Density f) (ht : 0 < cubeTime n)
    (hε : 0 < ε) (hη : 0 < η)
    (hc : Fintype.card ι ≤ cubeTime n) (hl : ∀ i, (w i).l ∈ latticeSites 0 (1/G))
    (hgap : ∀ i, WindowGapBound f n G (w i).l (w i).r (w i).x (ε*η) g (S i) (a.J i))
    (hfl : a.law.real {z | ε*cubeTime n < |∑ i, a.fluctuation S (fun _ => 0) i z|} ≤ η)
    (hm : ∃ bad, MeasurableSet bad ∧ (iidLaw (densLaw f) n).real bad ≤ η ∧
      ∀ X ∉ bad, ∀ i, WindowMeans f (cubeTime n) (G/cubeTime n) (w i).x R (S i X) 0 ε) :
    (iidLaw (densLaw f) n).real {X | ¬ WindowAccurate f G w (g X) (3*ε) X} ≤ 3*η := by
  obtain ⟨bad,hbad,hprob,hgood⟩ := hm
  have h₁ : a.law.real (Prod.fst ⁻¹' bad) ≤ η := by
    rw [← map_measureReal_apply measurable_fst hbad,a.sample.map_eq]
    exact hprob
  have h₂ := a.gap_tail ht hε hη hc hgap
  have union {E F : Set ((Fin n → ℝ) × (∀ i, (w i).Path))} {x y : ℝ}
      (hE : a.law.real E ≤ x) (hF : a.law.real F ≤ y) :
      a.law.real (E ∪ F) ≤ x+y :=
    (measureReal_union_le _ _).trans (add_le_add hE hF)
  rw [ratio_outer (iidLaw (densLaw f) n)
    (jointStepKernel (l := fun i => (w i).l) (r := fun i => (w i).r) n a.J)]
  refine le_trans ?_ ((union h₁ (union h₂ hfl)).trans_eq (by ring))
  refine ENNReal.toReal_mono (measure_ne_top a.law _) (measure_mono_ae ?_)
  filter_upwards [a.sample.quasiMeasurePreserving.ae (step_budget_ae f n 0 G)] with z he
  intro hn
  by_contra hu
  simp only [mem_union,mem_preimage,mem_ofPred_eq,not_or,not_lt] at hu
  exact hn (a.accurate_of_bounds hf hε hc hl z he (hgood _ hu.1) hu.2.1 hu.2.2)

end OracleCount.GridCone
