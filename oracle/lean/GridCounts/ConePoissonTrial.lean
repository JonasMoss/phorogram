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

/-- Sites outside the window may be retained in S for the later guard test. -/
theorem coarseTrial.congr {S : Set ℝ} {A B u : ℝ} {g : ℕ → ℝ} {L M : ℕ}
    {Y Z : ℝ → ℝ} (hc : coarseTrial S (Icc A B) g L M Y)
    (ha : A ≤ -256) (hb : 257 ≤ B) (hg : SpikeGrid S g L u)
    (he : EqOn Y Z (S ∩ Icc A B)) : coarseTrial S (Icc A B) g L M Z := by
  obtain ⟨guard,i,hl,hr,shape,hmin,hfar⟩ := hc
  have sites (k) (hk : k ≤ L) : Y (g k) = Z (g k) := by
    apply he
    have hw := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hk) hg.mesh.le
    have h0 := hg.left.1
    have h1 := hg.right.2
    rw [hg.regular L le_rfl] at h1
    refine ⟨hg.mem k hk,?_⟩
    rw [hg.regular k hk]
    exact ⟨by linarith [mul_nonneg hg.mesh.le (Nat.cast_nonneg (α := ℝ) k)],by linarith⟩
  have hi := sites i (by omega)
  refine ⟨?_,i,hl,hr,⟨shape.site,shape.centre,hi ▸ shape.low,hi ▸ shape.high,?_,?_,?_⟩,?_,?_⟩
  · intro r hr hmid z hz hz'
    have hmem : r ∈ Icc A B := by
      rcases hmid with h|h <;> constructor <;> linarith [abs_le.mp h]
    rw [← he ⟨hz,hz'⟩,← he ⟨hr,hmem⟩]
    exact guard r hr hmid z hz hz'
  · intro z hz h
    have hmem : z ∈ Icc A B := by
      rcases h with h|h <;> constructor <;> linarith [h.1,h.2]
    rw [← he ⟨hz,hmem⟩]
    exact shape.buffer z hz h
  · intro z hz h
    rw [← he ⟨hz,Icc_subset_Icc ha hb h⟩]
    exact shape.floor z hz h
  · intro z hz h₁ h₂
    rw [← he ⟨hz,by constructor <;> linarith⟩]
    exact shape.wall z hz h₁ h₂
  · intro k hk
    rw [← hi,← sites k hk]
    exact hmin k hk
  · intro j hj hd
    rw [← hi,← sites j hj]
    exact hfar j hj hd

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
  apply coarseTrial.congr hgood ha.le hb.le hd
  intro z hz
  rw [hn' b z hz,blockPath]
  change X n b (t z) - X n b t₀ = _
  rw [he n b (show t z ∈ K n from
    mem_insert_of_mem _ (mem_image_of_mem _ hz.1)),he n b (show t₀ ∈ K n from mem_insert _ _)]

end OracleCount.GridCone
