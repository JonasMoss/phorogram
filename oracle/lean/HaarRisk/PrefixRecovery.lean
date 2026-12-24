module
public import HaarRisk.LayoutLower
public import HaarRisk.PrefixMenu
public import HaarRisk.Localization
import Mathlib.Tactic

/-! Recover a prescribed prefix by optimizing over a smaller menu whose
sufficiently fine trees must extend the prefix. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {D E : ℝ → ℝ → Finset ℝ} {T : Tree}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : ℝ → ℝ} {X : ℝ → ℝ → Ω → ℝ} {A : ℝ → ℝ → ℝ} {η γ ε : ℝ}

theorem prefix_recovery (hf : SobolevSignal f g)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m))
    (ha : Tendsto (fun m => A m 1-A m 0) atTop (𝓝 0)) (hη : 0 < η)
    (hb : ∀ d b, 0 < d → η*d ≤ 1 → d ≤ b → BandData E η d b)
    (hsub : ∀ l r, E l r ⊆ D l r) (hg : 0 < γ)
    (hp : ∀ U : Tree, U.Valid 0 0 1 → U.Allowed E 0 1 →
      (∀ e ∈ U.bins 0 1, e.2-e.1 ≤ γ) → Prunes T U)
    (hv : T.Valid 0 0 1) (he : 0 < ε) :
    ∀ᶠ m in atTop, (∫ ω, layout D f X T m ω ∂μ) ≤ meanValue μ E f (X m) m + ε := by
  have ht : Tendsto (fun m : ℝ => 1/m^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have ht' : Tendsto (fun m : ℝ => treeEnergy g m (1/m^2) 0 1) atTop (𝓝 0) := by
    have h' := ht.mul_const (slopeEnergy g)
    rw [zero_mul] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with m hm
    unfold treeEnergy slopeEnergy
    field_simp
  have hn := ht'.add (ha.const_mul (96/(η*γ)))
  rw [mul_zero,add_zero] at hn
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (ge_mem_nhds hg),
    ht.eventually (ge_mem_nhds (by positivity : 0 < 1/η)),hn.eventually (ge_mem_nhds he)]
    with m hm hd hs hsmall
  have hm' := zero_lt_one.trans_le hm
  have hband := hb _ γ (by positivity : 0 < 1/m^2)
    (by rw [mul_comm]; exact (le_div_iff₀ hη).mp hs) hd
  obtain ⟨Z,iz,_,ez,hz⟩ := band_recovery hband hf m (hx m hm).control
  let U := fun ω => oracleValue E f (fun t => X m t ω) m
  have iu : Integrable U μ := oracle_integrable E f m (hx m hm).measurable
    ((hx m hm).integrable_sq 0 1)
  have bound (ω : Ω) :
      layout D f X T m ω ≤ U ω + (treeEnergy g m (1/m^2) 0 1 + Z ω) := by
    obtain ⟨V,ht,hw,hc⟩ := hz ω
    have hpr := hp V ht.1.zero_balance ht.2.1 hw
    rw [layout_eq_fold D f X hv]
    exact (blockValue_prunes f (fun x => X m x ω) m hpr ht.1
      (ht.2.1.mono hsub)).trans hc
  have ic : Integrable (fun _ : Ω => treeEnergy g m (1/m^2) 0 1) μ := integrable_const _
  have hi := integral_mono (layout_int (hx m hm) hv) (iu.add (ic.add iz)) bound
  rw [integral_add' iu (ic.add iz),integral_add' ic iz,
    integral_const,probReal_univ,one_smul] at hi
  exact hi.trans (add_le_add le_rfl ((add_le_add le_rfl ez).trans hsmall))

end OracleCount.HaarRisk
