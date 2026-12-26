module
public import Penalised.Value
import Penalised.Coercive
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! The minimum uses only the path on the fitted window. Independence of the
restrictions therefore suffices, even if the full paths overlap. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem Tiles.cost_eqOn {a b : ℝ} {l : List Bin} {P Q : Path}
    (h : Tiles a b l) (he : EqOn P Q (Icc a b)) (θ p q : ℝ) :
    total (cost P θ p q) l = total (cost Q θ p q) l := by
  induction h with
  | nil => rfl
  | @cons a c b l hac hcb ih =>
    have ha : a ≤ c := by linarith
    have hb := hcb.ordered
    have hi : (∫ t in a..c, P t) = ∫ t in a..c, Q t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ha]
      exact he.mono (Icc_subset_Icc_right hb)
    have ht := ih (he.mono (Icc_subset_Icc_left ha))
    simp only [total,List.map_cons,List.sum_cons] at ht ⊢
    rw [ht]
    simp only [cost,cross,noise,he (left_mem_Icc.mpr (ha.trans hb)),he (show c ∈ Icc a b from ⟨ha,hb⟩),hi]

theorem value_eqOn {J : ℕ} {P Q : Path} (he : EqOn P Q (Icc (0:ℝ) J)) (θ p q : ℝ) :
    value θ p q J P = value θ p q J Q := by
  obtain ⟨l,hl,el⟩ := attained θ p q J P
  obtain ⟨k,hk,ek⟩ := attained θ p q J Q
  exact le_antisymm ((value_le _ _ _ P hk).trans_eq ((hk.cost_eqOn he θ p q).trans ek.symm))
    ((value_le _ _ _ Q hl).trans_eq ((hl.cost_eqOn he.symm θ p q).trans el.symm))

private theorem value_window {Ω : Type} {J : ℕ} (P : Ω → Path) (θ p q : ℝ) :
    Measurable[MeasurableSpace.comap (fun ω (t : Icc (0:ℝ) J) => P ω t.val) inferInstance]
      (fun ω => value θ p q J (P ω)) := by
  let R := fun ω (t : Icc (0:ℝ) J) => P ω t.val
  let m := MeasurableSpace.comap R inferInstance
  have hm : Measurable[m] R := measurable_iff_comap_le.mpr le_rfl
  let c := fun t : ℝ => max 0 (min t (J:ℝ))
  have hc (t : ℝ) : c t ∈ Icc (0:ℝ) J :=
    ⟨le_max_left _ _,max_le (by positivity) (min_le_right _ _)⟩
  let Q : Ω → Path := fun ω => ⟨fun t => P ω (c t), by unfold c; fun_prop⟩
  have hQ : Measurable[m] Q := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply (⟨c t,hc t⟩ : Icc (0:ℝ) J)).comp hm
  have he : (fun ω => value θ p q J (P ω)) = value θ p q J ∘ Q := by
    funext ω
    apply value_eqOn
    intro t ht
    simp [Q,c,min_eq_left ht.2,max_eq_right ht.1]
  rw [he]
  exact (value_measurable θ p q J).comp hQ

theorem value_independent {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k J : ℕ} {P : Fin k → Ω → Path}
    (hi : iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ) (θ : Fin k → ℝ) (p q : ℝ) :
    iIndepFun (fun i ω => value (θ i) p q J (P i ω)) μ := by
  refine (iIndepFun_iff _ _ _).mpr ?_
  intro s A hA
  apply (iIndepFun_iff _ _ _).mp hi s
  intro i hi'
  exact (measurable_iff_comap_le.mp (value_window (J := J) (P i) (θ i) p q)) _ (hA i hi')

end OracleCount.Penalised.Local
