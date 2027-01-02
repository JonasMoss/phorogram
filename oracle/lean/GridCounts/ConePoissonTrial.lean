module
public import GridCounts.ConeSampleLimit
public import GridCounts.ConeTrialMeas
import Mathlib.Tactic

/-! # Coarse trials for Poisson samples

For oracle/notes/ratio-one-general.md, §3, Lemma 1, step 1. The coarse
test sees only grid sites inside the fixed window. The same probability
works for all fixed windows, before the omitted radius is chosen.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)
open OracleCount.PseudoRegular

theorem SpikeGrid.site_mem {S U : Set ℝ} {u : ℝ} {g : ℕ → ℝ} {L : ℕ}
    (hg : SpikeGrid S g L u) (hU : Icc (-256) 257 ⊆ U) (k : ℕ) (hk : k ≤ L) :
    g k ∈ S ∩ U := by
  refine ⟨hg.mem k hk,hU ?_⟩
  have hw := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hk) hg.mesh.le
  have h0 := hg.left.1
  have h1 := hg.right.2
  rw [hg.regular L le_rfl] at h1
  rw [hg.regular k hk]
  exact ⟨by linarith [mul_nonneg hg.mesh.le (Nat.cast_nonneg (α := ℝ) k)],by linarith⟩

/-- The path Y may also record counts outside the window, with no
assumptions on how those are coupled to the local observations. -/
theorem poisson_coarse_probability :
    ∃ p : ℝ, 0 < p ∧ ∀ {A B : ℝ}, A < -256 → 257 < B →
      ∀ {P : Measure ℝ} [IsProbabilityMeasure P] [NullSingletonClass P]
        {N : ℕ → ℕ} {x : ℕ → unitInterval → ℝ} {c : ℕ → ℝ}
        {Y : ℕ → Batch → ℝ → ℝ} {S : ℕ → Set ℝ} {g : ℕ → ℕ → ℝ}
        {L : ℕ → ℕ} {u : ℕ → ℝ},
      WindowClock P N x c (B-A) →
      (∀ n, (S n).Finite) →
      (∀ᶠ n in atTop, ∀ b z, z ∈ S n ∩ Icc A B → Y n b z =
        windowCounts P N x c n b (clamped ((z-A)/(B-A))) -
        windowCounts P N x c n b (clamped ((-A)/(B-A)))) →
      (∀ᶠ n in atTop, SpikeGrid (S n) (g n) (L n) (u n)) →
      Tendsto u atTop (𝓝 0) →
      ∀ κ : ℝ, 0 < κ → κ ≤ 1/10^13 → ∀ᶠ n in atTop,
        0 < ⌊κ/u n⌋₊ ∧ 128*⌊κ/u n⌋₊ ≤ L n ∧
        (poissonSample P (N n)).real
          {b | ¬ coarseTrial (S n) (Icc A B) (g n) (L n) ⌊κ/u n⌋₊ (Y n b)} ≤ 1-p := by
  obtain ⟨p,hp,hprob⟩ := weak_coarse_probability isBrownianReal_gluedWienerProcess
  refine ⟨p,hp,?_⟩
  intro A B ha hb P _ _ N x c Y S g L u hc hs hy hg hu κ hk hk'
  let t := fun z : ℝ => clamped ((z-A)/(B-A))
  let t₀ := clamped ((-A)/(B-A))
  let K := fun n => insert t₀ (t '' S n)
  have hK : ∀ n, (K n).Finite := fun n => ((hs n).image t).insert _
  obtain ⟨X,hx,he,hl⟩ := hc.poisson_limit isBrownianReal_gluedWienerProcess hK
  filter_upwards [hprob ha hb hl hg hu κ hk hk',hy,hg] with n hn hn' hd
  refine ⟨hn.1,hn.2.1,le_trans ?_ hn.2.2⟩
  have hm : MeasurableSet
      {f : Path | coarseTrial (S n) (Icc A B) (g n) (L n) ⌊κ/u n⌋₊ (blockPath A B f)} :=
    coarseTrial_meas (hs n).countable fun _ =>
      (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  erw [measureReal_def,measureReal_def,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (hx n) hm.compl]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro b hbad hgood
  apply hbad
  change coarseTrial _ _ _ _ _ (blockPath A B (X n b)) at hgood
  have hU : Icc (-256:ℝ) 257 ⊆ Icc A B := Icc_subset_Icc ha.le hb.le
  apply coarseTrial.congr hgood hU (hd.site_mem hU)
  intro z hz
  rw [hn' b z hz,blockPath]
  change X n b (t z) - X n b t₀ = _
  rw [he n b (show t z ∈ K n from
    mem_insert_of_mem _ (mem_image_of_mem _ hz.1)),he n b (show t₀ ∈ K n from mem_insert _ _)]

end OracleCount.GridCone
