module
public import GridCounts.ConeSampleNatural
import Mathlib.Tactic

/-! # The natural size of a fixed margin

For oracle/notes/ratio-one-general.md, §§2–3, Corollary 3.
For any fixed positive margin ζ the natural length ζ T eventually
exceeds any fixed cutoff, including the flat length for fixed δ.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Asymptotics

theorem SampleRegime.time_top {T G : ℕ → ℝ} (h : SampleRegime T G) :
    Tendsto T atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [h.root,h.cube,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (b^3)] with n ht hn hb
  exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) ht.le (le_trans hb hn.ge)

theorem SampleRegime.margin {T G : ℕ → ℝ} (h : SampleRegime T G)
    {ζ : ℝ} (hz : 0 < ζ) (b : ℝ) : ∀ᶠ n in atTop, b ≤ ζ*T n :=
  (h.time_top.eventually_ge_atTop (b/ζ)).mono fun _ hn => (div_le_iff₀' hz).mp hn

end OracleCount.GridCone
