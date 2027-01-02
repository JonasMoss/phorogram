module

public import PseudoRegular.FixedFamily
public import PseudoRegular.WindowSum
import AlmostSure.RegProb
import Mathlib.Tactic

/-! The two exceptional events for moving the left and right knots. -/
open MeasureTheory ProbabilityTheory Real Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

def DensityBound (μ : Measure ℝ) (M : ℝ) : Prop :=
  ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 → μ.real (Ico l r) ≤ M*(r-l)

theorem densityBound_exists {f : ℝ → ℝ} (h : H1Density f) :
    ∃ M, 0 < M ∧ DensityBound (densLaw f) M := by
  obtain ⟨F,hF⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image h.dens.cont.continuousOn
  refine ⟨max 1 F,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro l r hl hlr hr
  rw [← h.law_ext,densLaw_Ico h.dens hl hlr hr]
  exact AlmostSure.prim_le h.dens (fun x hx => (hF ⟨x,hx,rfl⟩).trans (le_max_right _ _)) hl hlr hr

variable {μ : Measure ℝ} {M δ v T B : ℝ} {n : ℕ} {ι : Type} [Fintype ι]

def endpointBad (μ : Measure ℝ) (n : ℕ) (δ v T B : ℝ) (z : ι → ℝ) : Set Batch :=
  {w | ∃ t : ι → ℝ, (∀ i, t i ∈ Icc (z i) (min 1 (z i+δ))) ∧
    16*v*((24*B+2)*T) ≤ ∑ i, residual μ n w (z i) (t i) ^ 2}

theorem DensityBound.short [IsProbabilityMeasure μ] (h : DensityBound μ M)
    (hm : 0 < M) (hv : (n:ℝ)*(M*δ) ≤ v) {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1)
    (hw : r-l ∈ Ico (0:ℝ) δ) : n*μ.real (Ico l r) ≤ v :=
  le_trans (mul_le_mul_of_nonneg_left ((h l r hl (sub_nonneg.mp hw.1) hr).trans
    (mul_le_mul_of_nonneg_left hw.2.le hm.le)) (Nat.cast_nonneg n)) hv

theorem endpoint_prob [IsProbabilityMeasure μ] (h : DensityBound μ M)
    (hm : 0 < M) (hv : (n:ℝ)*(M*δ) ≤ v) (ht : 0 < T) (hb : 0 < B)
    (htv : T ≤ v) (hδ : 0 < δ) (hn : (Fintype.card ι:ℝ) ≤ B*T)
    (z : ι → ℝ) (hz : ∀ i, z i ∈ Icc (0:ℝ) 1)
    (hd : Pairwise (fun i j => Disjoint (Ico (z i) (min 1 (z i+δ)))
      (Ico (z j) (min 1 (z j+δ))))) :
    (poissonSample μ n).real (endpointBad μ n δ v T B z) ≤ (1+4*B)*exp (-(T/2)) := by
  have hl (i) : z i ≤ min 1 (z i+δ) := le_min (hz i).2 (by linarith)
  refine window_sum_exp ht hb htv hn hl hd (M := M) ?_ ?_
  · exact fun i a b ha hab hb' => h a b ((hz i).1.trans ha) hab (hb'.trans (min_le_left _ _))
  · intro i
    apply le_trans _ hv
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    refine (h _ _ (hz i).1 (hl i) (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left ?_ hm.le)
    linarith [min_le_right (1:ℝ) (z i+δ)]

end OracleCount.PseudoRegular
