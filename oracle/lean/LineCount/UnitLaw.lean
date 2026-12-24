module

public import LineCount.Deficit
import Mathlib.Tactic

/-! # Count and contents on [0,1]

For partitions of [0,1] with small excess that are near optimal between two knots close to the ends.
Theorems A and B of `SharpCount` are the case of near optimality on all of [0,1]. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {f : ℝ → ℝ}

/-- What the window argument needs to know about a partition of [0,1]. -/
structure UnitNear (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (d e : ℝ) (B : Bins) : Prop where
  excess : Excess f X B e
  between : ∃ c a b τ : ℝ, 1/2 ≤ c ∧ c ≤ 2 ∧ 0 ≤ a ∧ a ≤ d ∧ 1-d ≤ b ∧ b ≤ 1 ∧
    (n:ℝ)^3*τ ≤ 1 ∧ NearBetween (fun x => c*f x) X B a b τ

/-- Count and contents, for the sizes up to K. -/
def UnitLaw (f : ℝ → ℝ) (ε : ℝ) (K : ℕ) {n : ℕ} (X : Fin n → ℝ) (B : Bins) : Prop :=
  |(occupied X B : ℝ) - countC * (∫ x in (0:ℝ)..1, rate f x) * (n:ℝ)^(2/3:ℝ)| ≤
      ε * (n:ℝ)^(2/3:ℝ) ∧
    ∀ k < K, |(sizeCount X B (k+1) : ℝ) - borelMass (k+1) * occupied X B| ≤ ε * (n:ℝ)^(2/3:ℝ)

theorem unit_law (h : H1Density f) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (K : ℕ) :
    ∃ d e : ℝ, 0 < d ∧ d ≤ 1/4 ∧ 0 < e ∧ Mostly f δ fun _ X => ∀ B, UnitNear f X d e B →
      UnitLaw f ε K X B := by
  obtain ⟨e₀, he₀, hups⟩ := ups_limit h (show 0 < ε/4 by positivity) (show 0 < δ/3 by positivity)
  obtain ⟨d, e₁, hd, hd1, he₁, he11, hdef⟩ := deficit_between h (show 0 < ε/4 by positivity)
    (show 0 < δ/3 by positivity)
  have hball := WHP.ball (Finset.range K) fun k _ =>
    completed_borel (k := k+1) h (by omega) (show 0 < ε/4 by positivity)
  refine ⟨d, min e₀ e₁, hd, hd1, lt_min he₀ he₁, (hups.and (hdef.and ((hball.and
    (WHP.of_ae (sample_regular h))).mostly (show 0 < δ/3 by positivity)))).transfer
      (by linarith) ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨h1, h2, h3, hreg, _⟩ B hB
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos hn' _
  have hX (i) : X i ∈ Ioo (0:ℝ) 1 := hreg.mem i
  have hinj := reg_injective hreg
  obtain ⟨c, a, b, τ, hc1, hc2, ha0, had, hbd, hb1, hτ, hN⟩ := hB.between
  have hE1 := hB.excess.mono (min_le_right e₀ e₁)
  have k1 := h1 B (hB.excess.mono (min_le_left _ _))
  have k2 := h2 B c a b τ hE1 hc1 hc2 ha0 had hbd hb1 hτ hN
  have k3 : (occupied X B : ℝ) ≤ ups X B univ := by
    rw [ups_eq hB.excess.1 hX hinj]; push_cast
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  set R := (n:ℝ)^(2/3:ℝ)
  have k4 : |(ups X B univ : ℝ) - countC * (∫ x in (0:ℝ)..1, rate f x) * R| ≤ ε/4*R := by
    have : (ups X B univ : ℝ) - countC * (∫ x in (0:ℝ)..1, rate f x) * R =
        ((ups X B univ : ℝ)/R - countC * (∫ x in (0:ℝ)..1, rate f x))*R := by field_simp
    rw [this, abs_mul, abs_of_pos hT]
    exact mul_le_mul_of_nonneg_right k1 hT.le
  have hεR : 0 < ε*R := by positivity
  constructor
  · rw [abs_le] at k4 ⊢
    constructor <;> linarith [k4.1, k4.2]
  intro k hk
  obtain ⟨C, hC, hh, hCo, -, hCs⟩ := exists_completion hB.excess.1 hX hinj
  have h6 := h3 k (Finset.mem_range.mpr hk) B C (hE1.mono he11) hC hh hCo
  have h7 := hCs (k+1) (by omega)
  have hd : (occupied X C : ℝ) - occupied X B ≤ ε/4*R := by rw [hCo]; linarith
  have hd0 : (occupied X B : ℝ) ≤ occupied X C := by rw [hCo]; exact k3
  have hp1 := mul_le_mul_of_nonneg_right (borelMass_le_one (k := k+1) (by omega))
    (sub_nonneg.mpr hd0)
  have hp2 := mul_nonneg (borelMass_nonneg (k+1)) (sub_nonneg.mpr hd0)
  rw [abs_le] at h6 h7 ⊢
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]

end OracleCount.LineCount
