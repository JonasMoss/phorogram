module
public import Penalised.FastSlopeSumOffer
public import Penalised.FastPressureSelection
import Mathlib.Tactic

/-! Observable local optimisers with arbitrary short surcharge, in the original
criterion units. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumSelector
open MeasureTheory Filter Set ShapeReplace SlopeSumBounds SlopeSumFit SlopeSumMarked
  SlopeSumTrial SlopeSumOffer OuterCode
open scoped Classical

variable {n k : ℕ} {μ : Measure (Fin n → ℝ)} {f : ℝ → ℝ}
  {w α γ h L K p v q x δ : ℝ} {fit : (Fin n → ℝ) → Bins}

/-- Keep the measurable code to evaluate statistics directly on a patch.
In particular this does not require the tile to cover the entire unit interval. -/
structure Pick (μ : Measure (Fin n → ℝ)) (f : ℝ → ℝ) (α γ w h L K p v q x δ : ℝ)
    (fit : (Fin n → ℝ) → Bins) : Prop where
  coded : ∃ c : (Fin n → ℝ) → Code, Measurable c ∧ fit = fun Y => decode (c Y)
  near : ∀ᵐ Y ∂μ, Trial w x (x+tileWidth h L) δ
    (marked α p Y (reward γ f h L K v q Y)) (fit Y)

theorem Pick.obs (r : Pick μ f α γ w h L K p v q x δ fit) : EventMeas.Observable fit μ := by
  obtain ⟨c,hc,rfl⟩ := r.coded
  exact EventMeas.of_code hc.aemeasurable EventuallyEq.rfl

theorem Pick.statistic (r : Pick μ f α γ w h L K p v q x δ fit)
    {F : (Fin n → ℝ) → Bins → ℝ}
    (hm : Measurable fun t : (Fin n → ℝ) × Code => F t.1 (decode t.2)) :
    Measurable fun Y => F Y (fit Y) := by
  obtain ⟨c,hc,rfl⟩ := r.coded
  exact hm.comp (measurable_id.prodMk hc)

theorem selector [SFinite μ] (J : Site n k f α γ w h L p v x) (hk : 0 ≤ K)
    (q : ℝ) (hd : 0 < δ) : ∃ fit, Pick μ f α γ w h L K p v q x δ fit := by
  have hh := J.safe.small.1
  have hl : 0 < L := by linarith [J.safe.level]
  have ht : 0 < tileWidth h L := by unfold tileWidth; positivity
  have hm := SlopeSumOffer.meas (ν := μ) J hk q
  let t := hm.mk _
  let S := {r : (Fin n → ℝ) × Code |
    Feasible w x (x+tileWidth h L) (decode r.2) ∧
      t r.1 ≤ offer f α γ h L K p v q r.1 (decode r.2) + h*δ}
  have hs : MeasurableSet S :=
    (measurable_snd (SlopeSumFree.feasible_meas ht w x)).inter
      (measurableSet_le (hm.measurable_mk.comp measurable_fst)
        ((SlopeSumOffer.code J.safe.cont J.safe.loss n α h L K p v q).add_const _))
  have he : ∀ᵐ Y ∂μ, ∃ c, (Y,c) ∈ S := by
    filter_upwards [hm.ae_eq_mk] with Y hy
    obtain ⟨D,hD,hv⟩ := SlopeSumOffer.approx J hk q Y (mul_pos hh hd)
    refine ⟨encode D,?_⟩
    change Feasible _ _ _ (decode (encode D)) ∧
      t Y ≤ offer f α γ h L K p v q Y (decode (encode D)) + h*δ
    rw [decode_encode]
    exact ⟨hD,hy.symm.trans_le hv⟩
  obtain ⟨c,hc,hc'⟩ := PressureSelection.select hs he
  refine ⟨fun Y => decode (c Y),⟨c,hc,rfl⟩,?_⟩
  filter_upwards [hc',hm.ae_eq_mk] with Y hy ht'
  refine ⟨hy.1,fun D hD => ?_⟩
  apply le_of_mul_le_mul_left _ hh
  rw [mul_add]
  exact (SlopeSumOffer.above J hk q Y hD).trans (ht'.trans_le hy.2)

end OracleCount.Penalised.Extreme.Fast.SlopeSumSelector
