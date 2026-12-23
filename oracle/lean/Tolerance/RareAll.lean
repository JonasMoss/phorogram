module

public import Tolerance.RareEvent
import Mathlib.Tactic

/-! # The time in a small set with the exponent 11/50, for all sets

The steps from weights to all sets and to one variable are as in `GridH1/RareSet.lean`. If ε is
above μ^(39/50), then the measure μ of the set is at most μ^(11/50) ε and there is nothing to prove.
So the condition on ε is not needed in the final statement `wide_rare`. -/

open MeasureTheory ProbabilityTheory Set Filter Real OracleCount.Dyadic OracleCount.GridH1
open scoped Topology Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ε y μ : ℝ} {τ : Ω → Finset ℝ} {S : Set ℝ}

def secondRare : ℝ := 34 * (3 + 2*secondFactor)

theorem secondRare_ge : 1 ≤ secondRare := by
  have := secondFactor_nonneg
  unfold secondRare; linarith

/-- The bound for the k-th moment. -/
def secondMoment (k : ℕ) : ℝ := max 1 (Tube.momentBound 150 secondRare k)

/-- The bound for an arbitrary fixed set S, on one event. -/
theorem second_set (h : MeshLaws P ε τ) (hS : volume.real (S ∩ Icc 0 1) ≤ μ)
    (hεμ : ε^2 ≤ μ) (hμ1 : μ ≤ 1) (hεμ' : ε ≤ μ^(39/50:ℝ)) (hy : 1 ≤ y) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 150 * exp (-y) ∧
      ∀ w ∈ G, ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1,
        volume.real (S ∩ timeTubeSet (preState ε (τ w)) u a) ≤
          secondRare * y^12 * (a*μ^(11/50:ℝ)) := by
  have he := h.positive
  have hμ : 0 < μ := lt_of_lt_of_le (by positivity) hεμ
  obtain ⟨U, hU, hSU, hUμ⟩ := open_cover hμ hS
  obtain ⟨D, hDm, hDme, hDw, hDU⟩ := open_exhaustion hU
  let ν := min (2*μ) 1
  have hν (n : ℕ) : volume.real (D n ∩ Ico 0 1) ≤ ν := by
    refine le_min ?_ ?_
    · refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (measure_mono ?_) hUμ)
      exact inter_subset_left.trans ((subset_iUnion D n).trans hDU.le)
    · refine (measureReal_mono inter_subset_right measure_Ico_lt_top.ne).trans ?_
      simp
  have hν0 : ε^2 ≤ ν := le_min (by linarith) (hεμ.trans hμ1)
  have hν1 : ε ≤ ν^(39/50:ℝ) := hεμ'.trans
    (rpow_le_rpow hμ.le (le_min (by linarith) hμ1) (by norm_num))
  choose G hG hp hs using fun n => second_tube h (hDme n) (hDw n) (hν n) hν0 (min_le_right _ _)
    hν1 hy
  obtain ⟨H, hH, hpH, hsH⟩ := infinitely_often hG hp
  refine ⟨H, hH, hpH, fun w hw u hu a ha => ?_⟩
  let T := timeTubeSet (preState ε (τ w)) u a
  have hT : volume T < ⊤ := timeTubeSet_finite _ _ _
  have hfin : volume (⋃ n, D n ∩ T) ≠ ⊤ :=
    ((measure_mono (iUnion_subset fun n => inter_subset_right)).trans_lt hT).ne
  have hlim := (ENNReal.tendsto_toReal hfin).comp (tendsto_measure_iUnion_atTop (μ := volume)
    (s := fun n => D n ∩ T) fun m n hmn => inter_subset_inter_left _ (hDm hmn))
  have hbound := le_of_tendsto_of_frequently hlim
    ((hsH w hw).mono fun n hn => hs n w hn u hu a ha)
  have hsub : S ∩ T ⊆ ⋃ n, D n ∩ T := by
    rw [← iUnion_inter, hDU]
    exact fun t ht => ⟨hSU ⟨ht.1, Ioc_subset_Icc_self ht.2.1⟩, ht.2⟩
  have hrate : ν^(11/50:ℝ) ≤ 2*μ^(11/50:ℝ) := by
    calc ν^(11/50:ℝ) ≤ (2*μ)^(11/50:ℝ) :=
          rpow_le_rpow ((by positivity : (0:ℝ) ≤ ε^2).trans hν0) (min_le_left _ _) (by norm_num)
      _ = 2^(11/50:ℝ)*μ^(11/50:ℝ) := mul_rpow (by norm_num) hμ.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_self' (by norm_num) (by norm_num))
        (rpow_nonneg hμ.le _)
  refine (measureReal_mono hsub hfin).trans (hbound.trans ?_)
  have hK := secondFactor_nonneg
  have ha0 : 0 < a := he.trans_le ha.1
  have hy0 : 0 < y := by linarith
  calc 17*(3 + 2*secondFactor) * y^12 * a * ν^(11/50:ℝ) ≤
      17*(3 + 2*secondFactor) * y^12 * a * (2*μ^(11/50:ℝ)) :=
        mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = _ := by unfold secondRare; ring

/-- The envelope for the case ε ≤ μ^(39/50). -/
theorem second_envelope (h : MeshLaws P ε τ) (hεμ' : ε ≤ μ^(39/50:ℝ))
    (hεμ : ε^2 ≤ μ) (hμ1 : μ ≤ 1) (hS : volume.real (S ∩ Icc 0 1) ≤ μ) :
    ∃ R : Ω → ℝ, Measurable R ∧ (∀ w, 1 ≤ R w) ∧
      (∀ k : ℕ, Integrable (fun w => R w ^ k) P ∧
        (∫ w, R w ^ k ∂P) ≤ Tube.momentBound 150 (secondRare) k) ∧
      ∀ᵐ w ∂P, ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1,
        volume.real (S ∩ timeTubeSet (preState ε (τ w)) u a) ≤ R w * a * μ^(11/50:ℝ) := by
  have hy (n : ℕ) : 1 ≤ (n:ℝ)+1 := by simp
  choose G hm hp hs using fun n => second_set h hS hεμ hμ1 hεμ' (hy n)
  let bad (n : ℕ) := (G n)ᶜ
  have hm' (n) : MeasurableSet (bad n) := (hm n).compl
  have hK := secondRare_ge
  refine ⟨Tube.envelope bad (secondRare), Tube.envelope_measurable bad hm' _,
    Tube.envelope_ge_one bad hK,
    Tube.envelope_moment bad (by norm_num) (zero_le_one.trans hK) hm' hp, ?_⟩
  filter_upwards [Tube.firstGood_success bad hp] with w hw u hu a ha
  exact (hs (Tube.firstGood bad w) w (not_not.mp hw) u hu a ha).trans_eq (mul_assoc _ _ _).symm

/-- **The time in a small set S within distance a of a curve is at most R a μ^(11/50)**, for all
curves of energy one and all a between ε and 1. -/
theorem wide_rare (h : MeshLaws P ε τ) (hεμ : ε^2 ≤ μ) (hμ1 : μ ≤ 1)
    (hS : volume.real (S ∩ Icc 0 1) ≤ μ) :
    ∃ R : Ω → ℝ, Measurable R ∧ (∀ w, 1 ≤ R w) ∧
      (∀ k : ℕ, Integrable (fun w => R w ^ k) P ∧ (∫ w, R w ^ k ∂P) ≤ secondMoment k) ∧
      ∀ᵐ w ∂P, ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1,
        volume.real (S ∩ timeTubeSet (preState ε (τ w)) u a) ≤ R w * a * μ^(11/50:ℝ) := by
  have he := h.positive
  have hμ : 0 < μ := lt_of_lt_of_le (by positivity) hεμ
  rcases le_or_gt ε (μ^(39/50:ℝ)) with h1 | h1
  · obtain ⟨R, a1, a2, a3, a4⟩ := second_envelope h h1 hεμ hμ1 hS
    exact ⟨R, a1, a2, fun k => ⟨(a3 k).1, (a3 k).2.trans (le_max_right _ _)⟩, a4⟩
  refine ⟨fun _ => 1, measurable_const, fun _ => le_rfl, fun k => ⟨by simp, ?_⟩, ae_of_all _ ?_⟩
  · simp [secondMoment]
  intro w u _ a ha
  have h2 : volume.real (S ∩ timeTubeSet (preState ε (τ w)) u a) ≤ μ :=
    (measureReal_mono (inter_subset_inter_right _ (inter_subset_left.trans Ioc_subset_Icc_self))
      ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne).trans hS
  have h3 : μ = μ^(39/50:ℝ)*μ^(11/50:ℝ) := by rw [← rpow_add hμ]; norm_num
  rw [one_mul]
  refine h2.trans (h3.le.trans ?_)
  exact mul_le_mul_of_nonneg_right (h1.le.trans ha.1) (by positivity)

end OracleCount.Tolerance
