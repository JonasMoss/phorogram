module

public import HaarRisk.MeanBound
public import HaarRisk.BlockOracle
import Mathlib.Tactic

/-! A uniform bound proportional to block width for boundary blocks, where
a single constant-coefficient local model may not apply. -/

open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {T U V : Tree} {D : ℝ → ℝ → Finset ℝ} {η m l r K : ℝ}

theorem Prunes.trans (hp : Prunes T U) (hq : Prunes U V) : Prunes T V := by
  induction hp generalizing V with
  | stop => exact .stop _
  | keep t _ _ ih jh =>
    cases hq with
    | keep _ hL hR => exact .keep t (ih hL) (jh hR)

/-- Forcing more initial splits can only increase the sum of local optima. -/
theorem blockValue_mono (f B : ℝ → ℝ) (m : ℝ) (hp : Prunes T U)
    (hv : U.Valid η l r) (ha : U.Allowed D l r) :
    T.fold (fun _ _ _ => 0) (blockValue D f B m) l r ≤
      U.fold (fun _ _ _ => 0) (blockValue D f B m) l r := by
  induction hp generalizing l r with
  | stop => exact blockValue_graft f B m hv ha
  | keep t _ _ ih jh =>
    rw [Tree.Valid] at hv
    rw [Tree.Allowed] at ha
    rw [Tree.fold,Tree.fold,zero_add,zero_add]
    exact add_le_add (ih hv.2.2.2.2.1 ha.2.1) (jh hv.2.2.2.2.2 ha.2.2)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g A : ℝ → ℝ} {X : ℝ → Ω → ℝ}

/-- Refine to first crossing of 1/m and charge local signal and clock
energies. The clock bound is needed only on the whole block. -/
theorem boundary_cost (hf : SobolevSignal f g) (hx : GaussianClock μ X A)
    (hη : 0 < η) (hm : 0 < m)
    (hs : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ t ∈ D x y,
      x < t ∧ t < y ∧ η*(y-x) ≤ t-x ∧ η*(y-x) ≤ y-t)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hw : η/m ≤ r-l)
    (hg : (∫ x in l..r, g x ^ 2) ≤ K*(r-l)) (ha : A r-A l ≤ K*(r-l)/m) :
    (∫ ω, blockValue D f (fun t => X t ω) m l r ∂μ) ≤ (K + K/η)*(r-l) := by
  have := hx.gaussian.isProbabilityMeasure
  have hv : Tree.leaf.Valid η l r := hlr
  have hw' : ∀ e ∈ Tree.leaf.bins l r, η*(1/m) ≤ e.2-e.1 := by
    simpa [Tree.bins,div_eq_mul_inv] using hw
  obtain ⟨T,_,ht,hd,hb,_⟩ := refine_band hη (by positivity : 0 < 1/m) le_rfl hs
    hl hr hv (by trivial) hw'
  obtain ⟨hi,he⟩ := fixed_mean (m := m) hf hx ht (by positivity) hb
  refine (integral_mono (blockValue_integrable D f m hlr hx)
    hi (fun ω => blockValue_le f (fun x => X x ω) m ht hd)).trans (he.trans ?_)
  rw [add_mul]
  apply add_le_add
  · unfold treeEnergy
    rwa [← mul_pow,mul_one_div_cancel hm.ne',one_pow,one_mul]
  · exact (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ η*(1/m))).trans_eq
      (by field_simp)

end OracleCount.HaarRisk
