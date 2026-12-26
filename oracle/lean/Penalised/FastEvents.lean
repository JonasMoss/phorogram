module
public import Penalised.FastTransfer
import Mathlib.Tactic

/-! Simultaneous probability events for arbitrary bounded price ratios. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

variable {f g : ℝ → ℝ} {α γ M : ℝ} {w p : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

def PriceRows (f : ℝ → ℝ) (α : ℝ) (w p : ℕ → ℝ) (E : Fit) :=
  ∀ᶠ n in atTop, ∀ᵐ X ∂iidLaw (densLaw f) n,
    NearMax (w n) 1 (criterion α (p n*Fast.gap w n) X) (E n X)

theorem Model.events (h : Model f g α M) (hw : Dense w) {R : ℝ} (hr : 0 ≤ R) :
    letI := h.dens.prob
    ∃ S T : ℝ, 0 ≤ S ∧ 0 ≤ T ∧
      (∀ᶠ z in probFilter μ, Expansion f z.2 α (w z.1) (δ z.1) (Λ z.1) R
        (S*Bias.draftRate w z.1)) ∧
      (∀ᶠ z in probFilter μ, Controls (densLaw f) z.2 (w z.1) (Λ z.1) (δ z.1)
        h.V h.J (T*rate w z.1)) := by
  have := h.dens.prob
  obtain ⟨K,H,Z,geom⟩ := h.geometry
  obtain ⟨S,B,G,hS,_,_,hsc⟩ := hw.score_expansion h.dens h.means h.a_pos h.A_pos
    h.power geom h.v_pos h.V_nn h.weights h.J_nn h.lip hr
  obtain ⟨T,F,hT,_,hco⟩ := hw.uniform_rate h.a_pos h.A_pos h.dens h.means h.V_nn h.J_nn
  refine ⟨S,T,hS,hT.le,?_,?_⟩
  · have h1 := (tendsto_const_nhds (x := B)).div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h2 := (tendsto_const_nhds (x := G)).div_atTop hw.gap_top
    exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hsc
      (by simpa only [zero_add,Function.comp_apply] using h1.add h2)
  exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hco
    (tendsto_const_nhds.div_atTop hw.gap_top)

end OracleCount.Penalised.Extreme.Fast
