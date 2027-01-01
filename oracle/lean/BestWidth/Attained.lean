module
public import BestWidth.Continuous
public import WidthLog.Profile
import Mathlib.Tactic

/-! The least loss for Brownian motion with slope one is attained at some width and price. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {δ p : ℝ}

theorem scaled_continuous {L : ℝ × ℝ → ℝ} (hL : ContinuousOn L region) :
    ContinuousOn (fun z : ℝ × ℝ => L (z.1^(3/2:ℝ),z.2)/z.1) region := by
  have h0 : ContinuousOn (fun z : ℝ × ℝ => z.1^(3/2:ℝ)) region :=
    ContinuousOn.rpow_const continuousOn_fst fun z hz => Or.inl (ne_of_gt (And.left hz))
  have h1 : ContinuousOn (fun z : ℝ × ℝ => L (z.1^(3/2:ℝ),z.2)) region :=
    ContinuousOn.comp hL (h0.prodMk continuousOn_snd)
      fun z hz => ⟨Real.rpow_pos_of_pos (And.left hz) _,And.right hz⟩
  exact h1.div continuousOn_fst fun z hz => ne_of_gt (And.left hz)

theorem unitRisk_continuous : ContinuousOn (fun z : ℝ × ℝ => unitRisk z.1 z.2) region :=
  scaled_continuous loss_continuous

/-- The loss is large at large or small widths and at large prices. -/
theorem coercive (M : ℝ) : ∃ a b P : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ b ∧ 0 ≤ P ∧ ∀ δ p : ℝ, 0 < δ → 0 ≤ p →
    unitRisk δ p ≤ M → a ≤ δ ∧ δ ≤ b ∧ p ≤ P := by
  obtain ⟨b₁,hb₁,h₁⟩ := WidthLog.price_cost
  obtain ⟨b₂,hb₂,h₂⟩ := WidthLog.noise_cost
  set M' := max M 1
  have hM : 1 ≤ M' := le_max_right _ _
  set P := (M'/b₁)^(3/2:ℝ)
  have hP : 0 ≤ P := by positivity
  refine ⟨min 1 (b₂*Real.exp (-3*P)/M'),12*M',P,by positivity,min_le_left _ _,by linarith,hP,
    fun δ p hδ hp h => ?_⟩
  have h' : lossConstant (δ^(3/2:ℝ)) p ≤ M'*δ := by
    rw [← div_le_iff₀ hδ]; exact h.trans (le_max_left _ _)
  have hpP : p ≤ P := by
    have h3 := h₁ (δ^(3/2:ℝ)) p hp
    rw [abs_of_pos (by positivity),← Real.rpow_mul hδ.le] at h3
    norm_num at h3
    have h4 : p^(2/3:ℝ) ≤ M'/b₁ := by
      rw [le_div_iff₀ hb₁]
      have := h3.trans h'
      have := le_of_mul_le_mul_right this hδ
      linarith
    have h5 := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0:ℝ) ≤ 3/2)
    rw [← Real.rpow_mul hp] at h5
    norm_num at h5
    simpa [P] using h5
  refine ⟨(min_le_right _ _).trans ?_,?_,hpP⟩
  · rw [div_le_iff₀ (by linarith),mul_comm δ]
    refine le_trans ?_ ((h₂ (δ^(3/2:ℝ)) p hp).trans h')
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hb₂.le
  · have h3 := WidthLog.loss_bias (δ^(3/2:ℝ)) hp
    rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le,show (3/2:ℝ)*(2:ℕ) = (3:ℕ) by norm_num,Real.rpow_natCast] at h3
    have h4 : δ*(δ^2) ≤ δ*(12*M') := by nlinarith [h3.trans h']
    have h5 := le_of_mul_le_mul_left h4 hδ
    by_contra h6
    nlinarith [not_le.mp h6]

/-- **The minimum is attained.** Some width and some price have the least loss for slope one. -/
theorem best_attained : ∃ δ p : ℝ, 0 < δ ∧ 0 ≤ p ∧ unitRisk δ p = bestUnitRisk := by
  obtain ⟨a,b,P,ha,ha1,hb,hP,h⟩ := coercive (unitRisk 1 0)
  have hsub : Icc a b ×ˢ Icc 0 P ⊆ region := fun z hz => ⟨ha.trans_le hz.1.1,hz.2.1⟩
  obtain ⟨z,hz,hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨((1:ℝ),(0:ℝ)),⟨ha1,hb⟩,le_rfl,hP⟩ (unitRisk_continuous.mono hsub)
  refine ⟨z.1,z.2,(hsub hz).1,(hsub hz).2,le_antisymm (le_ciInf fun y => ?_) (bestUnitRisk_le (hsub hz).1 (hsub hz).2)⟩
  rcases le_total (unitRisk y.1.1 y.1.2) (unitRisk 1 0) with h1|h1
  · obtain ⟨c1,c2,c3⟩ := h _ _ y.2.1 y.2.2 h1
    exact hmin (show y.1 ∈ Icc a b ×ˢ Icc 0 P from ⟨⟨c1,c2⟩,y.2.2,c3⟩)
  · exact (hmin (show ((1:ℝ),(0:ℝ)) ∈ Icc a b ×ˢ Icc 0 P from ⟨⟨ha1,hb⟩,le_rfl,hP⟩)).trans h1

/-- A strict bound at every width and price gives a strict bound for the minimum. -/
theorem lt_best_iff {r : ℝ} : r < bestUnitRisk ↔ ∀ δ p : ℝ, 0 < δ → 0 ≤ p → r < unitRisk δ p := by
  refine ⟨fun h δ p h1 h2 => h.trans_le (bestUnitRisk_le h1 h2),fun h => ?_⟩
  obtain ⟨δ,p,h1,h2,h3⟩ := best_attained
  exact h3 ▸ h δ p h1 h2

end OracleCount.BestWidth
