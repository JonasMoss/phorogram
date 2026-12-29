module
public import GridCounts.ConeWeak
public import GridCounts.ConeMesh
import Mathlib.Tactic

/-! # A positive coarse probability from weak path convergence

For oracle/notes/ratio-one-general.md, §3, Lemma 1, step 1. Only the law
of a continuous interpolation is needed. Its values off the tested sites
play no role in the trial. The uniform probability comes before the
choice of the window, the meshes and the omitted physical radius.
-/

open Set Filter MeasureTheory ProbabilityTheory Real OracleCount.PseudoRegular
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- The unscaled increment path of duration D parametrized on [0,1]. -/
def windowProb (h : IsBrownianReal W P) (D : ℝ) : ProbabilityMeasure Path :=
  ⟨P.map (windowMk h 0 D), by
    have := (h.hasLaw_eval 0).isProbabilityMeasure
    constructor
    rw [Measure.map_apply (windowMk_meas _ _ _) MeasurableSet.univ, preimage_univ,measure_univ]⟩

private theorem block_close {f g : Path} {ε : ℝ} (hd : dist f g < ε/2)
    (A B z : ℝ) : |blockPath A B f z - blockPath A B g z| ≤ ε := by
  have he (x) : |f x-g x| ≤ ε/2 := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist x).trans hd.le
  unfold blockPath
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith [he (clamped ((z-A)/(B-A))),he (clamped ((-A)/(B-A)))])

theorem weak_coarse_probability (h : IsBrownianReal W P) :
    ∃ p : ℝ, 0 < p ∧ ∀ {A B : ℝ}, A < -256 → 257 < B →
      ∀ {ν : ℕ → ProbabilityMeasure Path} {S : ℕ → Set ℝ} {g : ℕ → ℕ → ℝ}
        {N : ℕ → ℕ} {u : ℕ → ℝ},
      Tendsto ν atTop (𝓝 (windowProb h (B-A))) →
      (∀ᶠ n in atTop, SpikeGrid (S n) (g n) (N n) (u n)) →
      Tendsto u atTop (𝓝 0) →
      ∀ κ : ℝ, 0 < κ → κ ≤ 1/10^13 → ∀ᶠ n in atTop,
        0 < ⌊κ/u n⌋₊ ∧ 128*⌊κ/u n⌋₊ ≤ N n ∧
        (ν n : Measure Path).real
          {f | ¬ coarseTrial (S n) (Icc A B) (g n) (N n) ⌊κ/u n⌋₊ (blockPath A B f)} ≤
          1-p := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨p,hp,hstrict⟩ := strictTube_positive h
  refine ⟨p,hp,?_⟩
  intro A B hA hB ν S g N u hν hg hu κ hk hk'
  have hU : Icc (-256 : ℝ) 257 ⊆ Icc A B := Icc_subset_Icc hA.le hB.le
  have hmesh := hu.eventually (gt_mem_nhds hk)
  let good := fun n => {f : Path | coarseTrial (S n) (Icc A B) (g n) (N n)
    ⌊κ/u n⌋₊ (blockPath A B f)}
  let G := ⋃ n : ℕ, interior (⋂ m ≥ n, good m)
  suffices mass : p < (windowProb h (B-A) : Measure Path).real G by
    filter_upwards [hg,hmesh,weak_moving_success hp hν (S := good) mass] with n d hf he
    exact ⟨(d.radius hf.le hk').1,(d.radius hf.le hk').2,he⟩
  obtain ⟨E,_,he,hw⟩ := hstrict A B hA hB
  have hop : IsOpen G := isOpen_iUnion fun _ => isOpen_interior
  change p < (P.map (windowMk h 0 (B-A)) G).toReal
  rw [Measure.map_apply (windowMk_meas _ _ _) hop.measurableSet]
  refine he.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  have heq := blockPath_ae h (b := -A) (by linarith : A < 0) (by linarith : 0 < B)
  rw [neg_add_cancel] at heq
  filter_upwards [heq] with ω heq hω
  obtain ⟨hc,t,ht⟩ := hw ω hω
  let ε := min (1/10^20) κ
  have hε : 0 < ε := lt_min (by norm_num) hk
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := t)) ε hε
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hg.and (hmesh.and (hu.eventually (gt_mem_nhds hδ))))
  refine mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
  refine mem_of_superset (Metric.ball_mem_nhds _ (half_pos hε)) ?_
  intro f hf
  refine mem_iInter₂.mpr fun m hm => ?_
  obtain ⟨d,huκ,huδ⟩ := hn m hm
  have huf : u m ≤ 1/10^12 := by linarith
  refine ht.sample (η := ε) (Y := blockPath A B f) (d.trial huf hU κ) (min_le_left _ _) ?_ ?_ ?_
  · unfold ε
    linarith only [min_le_right (1/10^20) κ,hk]
  · intro z hz
    have he := heq hz.2
    dsimp only at he
    rw [show -A+z = z-A by ring] at he
    exact (show |blockPath A B f z - relativePath W A ω z| ≤ ε by
      unfold relativePath
      rw [← he]
      exact block_close hf _ _ _)
  · obtain ⟨j,hj,hjt⟩ := d.near huf _ ht.centre
    rw [← Real.dist_eq] at hjt
    have hnear := hd (hjt.trans_lt huδ)
    rw [Real.dist_eq] at hnear
    exact ⟨j,hj,by linarith [(abs_lt.mp hnear).2]⟩

end OracleCount.GridCone
