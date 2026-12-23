module

public import SharpCount.Perturbed
public import SharpCount.TwoBlocks
public import SharpCount.RegionFamily

/-! # Two-sided bounds for the tube mass of a near fit

The perturbed comparison with a tilt η and with -η bounds the tube mass of every partition of small
excess, on the blocks inside the atlas, from below and from above. The error is the slack of the
comparison without tilt, divided by η. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n N m : ℕ} {X : Fin n → ℝ} {a ε e η Err Err' : ℝ}
  {I : Finset (ℝ × ℝ × ℝ)}

/-- Some partition has excess at most e. -/
theorem exists_excess (hn : 0 < n) (he : 0 < e) : ∃ B, Excess f X B e := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : Nonempty {C : Bins // FreePartition C} := ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
  have h : oracleLoss f X < oracleLoss f X + e*(n:ℝ)^(1/3:ℝ)/n :=
    lt_add_of_pos_right _ (by positivity)
  obtain ⟨C, hC⟩ := exists_lt_of_ciInf_lt h
  refine ⟨C.1, C.2, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hC.le hn'.le
  refine h1.trans_eq ?_
  field_simp

/-- The slack of the comparison without tilt. -/
def slack (f : ℝ → ℝ) (X : Fin n → ℝ) (ε : ℝ) (N m : ℕ) (Err : ℝ) : ℝ :=
  (1+3*ε)*(n*oracleLoss f X) - ∑ J ∈ Finset.range N, blockOpt f X N m J + Err

theorem slack_nonneg (h : TiltBound f X a ε I N m Err Err') (hn : 0 < n) (hε : 0 < ε) :
    0 ≤ slack f X ε N m Err := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  refine le_of_forall_pos_le_add fun s hs => ?_
  let e := min 1 (s/((1+3*ε)*(n:ℝ)^(1/3:ℝ)))
  have he : 0 < e := by positivity
  obtain ⟨B, hB, hloss⟩ := exists_excess (f := f) (X := X) hn he
  have h1 := h B ⟨hB, hloss.trans (by
    have := mul_le_mul_of_nonneg_right (min_le_left 1 (s/((1+3*ε)*(n:ℝ)^(1/3:ℝ)))) hT.le
    linarith)⟩ ∅ (by simp) 0
  simp only [Finset.sdiff_empty, Finset.sum_empty, add_zero, zero_mul, abs_zero, mul_zero] at h1
  have h2 := mul_le_mul_of_nonneg_left hloss (by positivity : 0 ≤ 1+3*ε)
  have h3 : (1+3*ε)*(e*(n:ℝ)^(1/3:ℝ)) ≤ s := by
    have : e ≤ s/((1+3*ε)*(n:ℝ)^(1/3:ℝ)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  unfold slack
  linarith

/-- **The two-sided bound.** -/
theorem tilt_sandwich (h : TiltBound f X a ε I N m Err Err') (hε0 : 0 < ε) (hε1 : ε ≤ 1/3)
    (he0 : 0 ≤ e) (he : e ≤ 1) (hη : 0 < η) {B : Bins} (hB : Excess f X B e) :
    (∑ J ∈ insideBlocks I N, (tiltOpt a η f X N m J - blockOpt f X N m J)/η) -
        (slack f X ε N m Err + 2*e*(n:ℝ)^(1/3:ℝ))/η - Err' ≤
      ∑ J ∈ insideBlocks I N, histTube a f X B ((J:ℝ)/N) (((J:ℝ)+1)/N) ∧
    ∑ J ∈ insideBlocks I N, histTube a f X B ((J:ℝ)/N) (((J:ℝ)+1)/N) ≤
      (∑ J ∈ insideBlocks I N, (tiltOpt a (-η) f X N m J - blockOpt f X N m J)/(-η)) +
        (slack f X ε N m Err + 2*e*(n:ℝ)^(1/3:ℝ))/η + Err' := by
  have hT : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  have hB1 : Excess f X B 1 := ⟨hB.1, hB.2.trans (by
    have := mul_le_mul_of_nonneg_right he hT; linarith)⟩
  have hsub : insideBlocks I N ⊆ Finset.range N := fun J hJ =>
    Finset.mem_range.mpr (mem_insideBlocks.mp hJ).1
  have hin : ∀ J ∈ insideBlocks I N, J < N ∧ Inside I N J := fun J hJ => mem_insideBlocks.mp hJ
  have hs := Finset.sum_sdiff (f := fun J => blockOpt f X N m J) hsub
  set Φ := ∑ J ∈ insideBlocks I N, histTube a f X B ((J:ℝ)/N) (((J:ℝ)+1)/N)
  have key (θ : ℝ) : ∑ J ∈ insideBlocks I N, (tiltOpt a θ f X N m J - blockOpt f X N m J) ≤
      slack f X ε N m Err + 2*e*(n:ℝ)^(1/3:ℝ) + θ*Φ + |θ| * Err' := by
    have h1 := h B hB1 (insideBlocks I N) hin θ
    have h2 := hB.2
    have hx : 0 ≤ e*(n:ℝ)^(1/3:ℝ) := by positivity
    have hε : (1+3*ε)*(n*histLoss f X B) ≤
        (1+3*ε)*(n*oracleLoss f X) + 2*e*(n:ℝ)^(1/3:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1+3*ε)]
    rw [Finset.sum_sub_distrib]
    unfold slack
    linarith
  have k1 := key η
  have k2 := key (-η)
  rw [abs_of_pos hη] at k1
  rw [abs_neg, abs_of_pos hη] at k2
  rw [← Finset.sum_div, ← Finset.sum_div]
  constructor
  · rw [← sub_div, sub_le_iff_le_add, div_le_iff₀ hη]
    linarith
  · rw [div_neg, ← neg_div, ← add_div, ← sub_le_iff_le_add, le_div_iff₀ hη]
    linarith

end OracleCount.SharpCount
