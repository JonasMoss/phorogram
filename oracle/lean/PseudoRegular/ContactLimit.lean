module

public import PseudoRegular.ContactTransfer
import Mathlib.Tactic

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

/-- The original transfer statement follows from the two normalized limits
with the same constant witness at every relative price. -/
theorem contactTransfer_of_limit {F G : ℝ → ℝ} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hf : Tendsto (priceGap F) (𝓝[>] 0) (𝓝 (a*c)))
    (hg : Tendsto (priceGap G) (𝓝[>] 0) (𝓝 (b*c))) :
    ContactTransfer F G a b := by
  intro α hα _ ε hε
  have ht : Tendsto (fun s : ℝ => α*s) (𝓝[>] 0) (𝓝[>] 0) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.const_mul α, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hα hs
  have hu := hg.comp ht
  have h1 := hf.eventually (Ioo_mem_nhds (mul_pos ha hc) (lt_add_of_pos_right _ hε))
  have h2 := hu.eventually (Ioi_mem_nhds (mul_pos hb hc))
  have h3 := (hu.add_const ε).eventually_const_lt (lt_add_of_pos_right _ hε)
  filter_upwards [h1,h2,h3] with s hs hs' hs''
  refine ⟨c,hs.2.le.trans (add_le_add_left ?_ ε),hs''.le⟩
  exact le_add_of_nonneg_left (mul_nonneg (by positivity)
    (le_of_lt (show 0 < priceGap G (α*s) from hs')))

end OracleCount.PseudoRegular
