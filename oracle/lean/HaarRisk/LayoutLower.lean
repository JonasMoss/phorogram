module
public import HaarRisk.LayoutError
import Mathlib.Tactic

/-! For fixed coarse width there are finitely many possible frontiers.
Summing their errors controls the one selected by the full oracle. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ℝ → ℝ → Finset ℝ} {f g : ℝ → ℝ} {X : ℝ → ℝ → Ω → ℝ}
    {A R : ℝ → ℝ → ℝ} {B : Finset ℝ} {η γ K : ℝ}

theorem frontier_error (h : BlockLimit μ D f X R B K)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m))
    (hη : 0 < η) (hg : 0 < γ) :
    ∃ E : ℝ → Ω → ℝ, (∀ m, 1 ≤ m → Integrable (E m) μ) ∧
      Tendsto (fun m => ∫ ω, E m ω ∂μ) atTop (𝓝 0) ∧
      ∀ m, 1 ≤ m → ∀ ω, ∀ T ∈ floorTrees D η (η*γ) 0 1,
        (∀ e ∈ T.bins 0 1, e.2-e.1 ≤ γ) →
        R m 1-R m 0 ≤ layout D f X T m ω + E m ω + K*(B.card*γ) := by
  classical
  have fin := floorTrees_finite D η (mul_pos hη hg) 0 1
  let P := fin.toFinset
  have hv (T) (ht : T ∈ P) := (fin.mem_toFinset.mp ht).1
  let E := fun m ω => ∑ T ∈ P, goodError D f X R B T m ω
  have hi (m) (hm : 1 ≤ m) (T) (ht : T ∈ P) :
      Integrable (goodError D f X R B T m) μ := goodError_int hx (hv T ht) hm
  refine ⟨E,fun m hm => integrable_finsetSum P (hi m hm),?_,?_⟩
  · have ht := tendsto_finsetSum P (fun T hT =>
      goodError_tendsto h hx (hv T hT) (fin.mem_toFinset.mp hT).2.1)
    simp only [Finset.sum_const_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm
    exact (integral_finsetSum P (hi m hm)).symm
  intro m hm ω T ht hw
  refine (layout_lower h ht.1 ht.2.1 hg.le hw hm ω).trans
    (add_le_add (add_le_add le_rfl ?_) le_rfl)
  exact Finset.single_le_sum (f := fun U => goodError D f X R B U m ω)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (fin.mem_toFinset.mpr ht)

theorem adaptive_lower (h : BlockLimit μ D f X R B K)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m))
    (hf : SobolevSignal f g)
    (hb : ∀ d b, 0 < d → η*d ≤ 1 → d ≤ b → BandData D η d b)
    (hη : 0 < η) (ha : Tendsto (fun m => A m 1-A m 0) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, R m 1-R m 0 ≤ meanValue μ D f (X m) m + ε := by
  obtain ⟨γ,hg,hg1,hg2⟩ : ∃ γ : ℝ, 0 < γ ∧ η*γ ≤ 1 ∧ K*(B.card*γ) < ε/2 := by
    have hk := h.pos
    let γ := min (1/η) (ε/4/(K*B.card+1))
    have hg : 0 < γ := by unfold γ; positivity
    refine ⟨γ,hg,?_,?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ hη).mp (min_le_left _ _)
    · have hh := (le_div_iff₀ (by positivity : 0 < K*B.card+1)).mp
        (show γ ≤ ε/4/(K*B.card+1) from min_le_right _ _)
      linarith only [hh,hg,hε]
  obtain ⟨E,hi,he,hlo⟩ := frontier_error h hx hη hg
  have ht : Tendsto (fun m : ℝ => 1/m^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have ht' : Tendsto (fun m : ℝ => treeEnergy g m (1/m^2) 0 1) atTop (𝓝 0) := by
    have h' := ht.mul_const (slopeEnergy g)
    rw [zero_mul] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with m hm
    unfold treeEnergy slopeEnergy
    field_simp
  have hn := ((ht'.add (ha.const_mul (96/(η*γ)))).add he)
  simp only [mul_zero,add_zero] at hn
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (ge_mem_nhds hg),
    hn.eventually (ge_mem_nhds (half_pos hε))] with m hm hd hsmall
  have hm' := zero_lt_one.trans_le hm
  have hband := hb _ γ (by positivity : 0 < 1/m^2)
    ((mul_le_mul_of_nonneg_left hd hη.le).trans hg1) hd
  obtain ⟨Z,iz,_,ez,hz⟩ := band_recovery hband hf m (hx m hm).control
  let U := fun ω => oracleValue D f (fun t => X m t ω) m
  have iu : Integrable U μ := oracle_integrable D f m (hx m hm).measurable
    ((hx m hm).integrable_sq 0 1)
  have bound (ω : Ω) :
      R m 1-R m 0-K*(B.card*γ)-treeEnergy g m (1/m^2) 0 1 ≤ U ω + Z ω + E m ω := by
    obtain ⟨T,ht,hw,hc⟩ := hz ω
    obtain ⟨V,hp,hv⟩ := truncate_frontier hη (by simpa using hg1 : η*γ ≤ 1-0) ht.1 hw
    have hv' := hp.dict_valid ht.1
    have hl := hlo m hm ω V ⟨hv',hp.allowed ht.2.1,fun e he => (hv e he).1⟩
      (fun e he => (hv e he).2)
    have hvle : layout D f X V m ω ≤ objective f (fun x => X m x ω) m T := by
      have h' := blockValue_prunes f (fun x => X m x ω) m hp ht.1 ht.2.1
      rw [hv'.fold_bins] at h'
      exact h'
    unfold U
    linarith only [hl,hvle,hc]
  have iuz : Integrable (fun ω => U ω + Z ω) μ := iu.add iz
  have hind := integral_mono (integrable_const _) (iuz.add (hi m hm)) bound
  rw [integral_const,probReal_univ,one_smul,integral_add' iuz (hi m hm),integral_add iu iz] at hind
  change R m 1 - R m 0 ≤ (∫ ω, U ω ∂μ) + ε
  linarith only [hind,hsmall,hg2,ez]

end OracleCount.HaarRisk
