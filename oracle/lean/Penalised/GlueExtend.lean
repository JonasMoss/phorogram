module
public import Penalised.ErrorGrid
import Mathlib.Tactic

/-! Enlarge an interior positive patch with arbitrarily small extra limiting loss. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem patch_extend {f : ℝ → ℝ} {a b c p ε : ℝ} (hf : H1Density f) (ha : 0 < a)
    (hab : a ≤ b) (hb : b < 1) (hpos : ∀ y ∈ Icc a b, 0 < f y)
    (_hc : 0<c) (hp : 0≤p) (he : 0<ε) :
    ∃ z, b<z ∧ z<1 ∧ (∀ y ∈ Icc a z, 0<f y) ∧
      patchLoss f a z c p/c ≤ patchLoss f a b c p/c + ε := by
  have hf' : ContinuousOn f (Icc (0:ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one] using hf.ac.continuousOn
  have hb' : ContinuousAt f b :=
    hf'.continuousAt (Icc_mem_nhds (ha.trans_le hab) hb)
  have hL : ContinuousOn (fun z => patchLoss f a z c p) (Icc a 1) :=
    intervalIntegral.continuousOn_primitive ((profileLoss_int hf c hp).mono_set
      (fun _ hx => ⟨ha.trans_le hx.1,hx.2⟩))
  have ht : Tendsto (fun z => patchLoss f a z c p / c) (𝓝[>] b)
      (𝓝 (patchLoss f a b c p / c)) := by
    apply Tendsto.div_const
    refine (hL b ⟨hab,hb.le⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds ?_)
    exact le_principal_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hb)
      (fun _ hx => ⟨hab.trans hx.1.le,hx.2⟩))
  have hg : ∀ᶠ z in 𝓝[>] b, 0 < f z ∧ z < 1 ∧
      patchLoss f a z c p / c < patchLoss f a b c p / c + ε := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hb'.tendsto.eventually_const_lt
      (hpos b ⟨hab,le_rfl⟩)), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb),
      ht.eventually_lt_const (lt_add_of_pos_right _ he)] with z h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  obtain ⟨z,hz,hzu⟩ := exists_between hu
  have h := hu' ⟨hz,hzu⟩
  refine ⟨z,hz,h.2.1,?_,h.2.2.le⟩
  intro y hy
  rcases le_or_gt y b with hle|hgt
  · exact hpos y ⟨hy.1,hle⟩
  · exact (hu' ⟨hgt,hy.2.trans_lt hzu⟩).1

end OracleCount.Penalised.Local
