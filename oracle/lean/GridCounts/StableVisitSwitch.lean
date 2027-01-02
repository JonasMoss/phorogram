module
public import GridCounts.StableVisitMandatory
public import GridCounts.StableTurnTransfer
import Mathlib.Tactic

/-! # A measurable cover of disputed signed turns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Test avoidance before a change and after finitely many translations.
The price term on each fixed route cancels in its cost drop.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc ofPred_and ofPred_forall)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r z v γ c : ℝ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {j m : ℕ}
    {a d R σ s : ℝ} {n i : ℕ}

/-- A site can be avoided until any one of the specified vertical
shifts is applied. Only the avoiding family occurs in this test. -/
def visitSwitch (S : Set ℝ) (l r z v γ d : ℝ) (n : ℕ) (W : ℝ → ℝ) : Prop :=
  z ∈ S ∩ Set.Ioo l r ∧ visitAvoid S l r z v γ W ∧
    ∀ b : ℕ, 0 < b → b ≤ n →
      ¬ visitAvoid S l r z v γ (fun t => W t + if t=z then b*d else 0)

theorem visitSwitch.congr (hs : (S ∩ Icc l r).Finite)
    (he : ∀ a ∈ S ∩ Icc l r, V a = W a + c) :
    visitSwitch S l r z v γ d n W ↔ visitSwitch S l r z v γ d n V := by
  unfold visitSwitch
  rw [visitAvoid.congr hs he]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun b =>
    forall_congr' fun _ => forall_congr' fun _ => not_congr (visitAvoid.congr (c:=c) hs ?_)
  intro t ht
  rw [he t ht,add_right_comm]

theorem measurableSet_visitSwitch {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ → ℝ}
    (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => Y ω a)) (z v γ d : ℝ) (n : ℕ) :
    MeasurableSet {ω | visitSwitch S l r z v γ d n (Y ω)} := by
  unfold visitSwitch
  rw [ofPred_and,ofPred_and]
  refine (MeasurableSet.const _).inter ((measurableSet_visitAvoid hs hw z v γ).inter ?_)
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact (measurableSet_visitAvoid (Y:=fun ω t => Y ω t + if t=z then b*d else 0) hs
    (fun a ha => (hw a ha).add_const _) z v γ).compl

theorem Route.visit_switch (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hi : i+2 ≤ j) (hp : x (i+1) = z) (hw : z-x i ≤ s)
    (hσ : |σ| = 1) (hR : 0 < R) (hsz : 0 < s) (hn : 0 < n)
    (hcost : 2*γ*s < R/n*R)
    (he : R ≤ σ*(W z - splitChord W z (x i) (x (i+2))))
    (hc : ∀ ⦃y m⦄, Route S l r y m →
      pathCost (fee W id v) x 0 j ≤ pathCost (fee W id v) y 0 m + γ)
    (ha : visitAvoid S l r z v γ W) :
    visitSwitch S l r z v γ (-(σ*(R/n))) n W := by
  refine ⟨hx.interior (d:=max s (x (i+2)-z))
    ⟨i,hi,hp,hw.trans (le_max_left ..),le_max_right ..⟩,ha,?_⟩
  intro b hb hbn h
  have hl : R/n ≤ (b:ℝ)*(R/n) :=
    le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hb)
  have hr : (b:ℝ)*(R/n) ≤ R := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbn) (by positivity : 0 ≤ R/n)).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)
  let V := fun t => W t + if t=z then (b:ℝ)*(-(σ*(R/n))) else 0
  have hV (t) (_ : t ∈ S ∩ Icc l r) :
      V t = W t + if t=z then -(σ*((b:ℝ)*(R/n))) else 0 := by
    unfold V
    rw [show -(σ*((b:ℝ)*(R/n))) = b*(-(σ*(R/n))) by ring]
  have hd := hx.turn_cost_drop hi hp hw hσ (by positivity) hr hV he
  have hdrop := ((lt_div_iff₀ hsz).mpr
    (hcost.trans_le (mul_le_mul_of_nonneg_right hl hR.le))).trans_le hd
  obtain ⟨y,m,hy,hno,hy'⟩ := (visitAvoid.iff_costs hs).mp h
  have hy' : pathCost (fee V id v) y 0 m ≤ pathCost (fee V id v) x 0 j + γ := hy' hx
  have hx' := hc hy
  rw [fee_path_price W id v x,fee_path_price W id v y] at hx'
  rw [fee_path_price V id v x,fee_path_price V id v y,
    hy.turn_cost_same 0 m le_rfl (fun k _ hk h => hno ⟨k,hk,h⟩) hV] at hy'
  linarith only [hy',hx',hdrop]

end OracleCount.GridCone
