module
public import GridCounts.ConeModulus
public import GridCounts.ConeSampled
import Mathlib.Tactic

/-! # Uniform success for a sampled Brownian trial

In oracle/notes/ratio-one-general.md, §3, Lemma 1. The omitted radius is
chosen after the core probability. Uniform continuity is used on the core
only, so neither the probability nor the mesh threshold depends on how
far the guard windows extend.
-/

open Set Filter MeasureTheory ProbabilityTheory Real OracleCount.PseudoRegular
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private theorem radius_choice {p D : ℝ} (hp : 0 < p) (hD : 0 < D) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/10^13 ∧ D * √κ ≤ p := by
  let κ := min (1/10^13) ((p/D)^2)
  refine ⟨κ,lt_min (by norm_num) (by positivity),min_le_left _ _,?_⟩
  have hs := sqrt_le_sqrt (show κ ≤ (p/D)^2 from min_le_right _ _)
  rw [sqrt_sq (by positivity)] at hs
  rw [mul_comm]
  exact (le_div_iff₀ hD).mp hs

/-- The constants are uniform in the grid offset and the two guard lengths.
They bound the probability of failure before any target is selected. -/
theorem brownian_trial (h : IsBrownianReal W P) :
    ∃ p u₀ κ : ℝ, 0 < p ∧ 0 < u₀ ∧ 0 < κ ∧
      ∀ {A B u : ℝ} {S : Set ℝ} {g : ℕ → ℝ} {N : ℕ},
      A < -256 → 257 < B → u ≤ u₀ → SpikeGrid S g N u →
      P.real ({ω | ¬ coarseTrial S (Icc A B) g N ⌊κ/u⌋₊ (relativePath W A ω)} ∪
        badTip (trialWalk W A g u) N ⌊κ/u⌋₊ (300001*u/√u)) ≤ 1-p := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let p := P.real (windowMk h 0 513 ⁻¹' centerTube)
  have hp : 0 < p := ENNReal.toReal_pos (centerTube_positive h).ne' (measure_ne_top _ _)
  let D : ℝ := 800*(96*(2:ℝ)^2)^5 * 300001
  obtain ⟨κ,hk,hk',herr⟩ := radius_choice (show 0 < p/16 by positivity)
    (show 0 < D by unfold D; positivity)
  let e := min (1/10^20) κ
  obtain ⟨δ,hδ,hm⟩ := coreGood_mass h (show 0 < e from lt_min (by norm_num) hk)
  refine ⟨p/16,min κ δ,κ,by positivity,lt_min hk hδ,hk,?_⟩
  intro A B u S g N hA hB hu d
  obtain ⟨F,hf,hprob,hgood⟩ := guarded_core h hA hB (coreGood_meas δ e) (fun _ hx => hx.1)
  have hmass : p/8 ≤ P.real F := by
    change p/2 ≤ _ at hm
    linarith only [hm,hprob]
  have hu' := hu.trans (min_le_left _ _)
  have hu'' : u ≤ 1/10^12 := by linarith
  have hcore : Icc (-256) 257 ⊆ Icc A B := Icc_subset_Icc hA.le hB.le
  have he : 6*e ≤ 300001*κ := by unfold e; linarith only [min_le_right (1/10^20) κ,hk]
  have hd := d.trial hu'' hcore κ
  have hf' : P.real {ω | ¬ coarseTrial S (Icc A B) g N ⌊κ/u⌋₊ (relativePath W A ω)}
      ≤ P.real Fᶜ := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hgood, coreGood_ae h A δ e] with ω hw ho
    intro hbad hF
    obtain ⟨hω,_,t,ht⟩ := hw hF
    apply hbad
    refine ht.sample hd (min_le_left _ _) he ?_ ?_
    · intro z _
      simp only [sub_self,abs_zero]
      exact le_min (by norm_num) hk.le
    · obtain ⟨j,hj,hjt⟩ := d.near hu'' t ht.centre
      have hj' : g j ∈ Icc (-256) 257 := by
        constructor <;> linarith [abs_le.mp (hd.central j hj).2]
      have ht' : t ∈ Icc (-256) 257 := by
        constructor <;> linarith [abs_le.mp ht.centre]
      have hb := ho hω _ hj' _ ht' (hjt.trans (hu.trans (min_le_right _ _)))
      exact ⟨j,hj,sub_le_iff_le_add'.mp (abs_le.mp hb).2⟩
  rw [measureReal_compl hf,probReal_univ] at hf'
  obtain ⟨hm',hn⟩ := d.radius hu' hk'
  have hmκ : u * (⌊κ/u⌋₊:ℝ) ≤ κ := by
    rw [mul_comm]
    exact (le_div_iff₀ d.mesh).mp (Nat.floor_le (div_nonneg hk.le d.mesh.le))
  have near := (sampled_bad h (show A ≤ g 0 by linarith [d.left.1]) d hm' hn hmκ).trans herr
  exact (measureReal_union_le _ _).trans (by linarith only [hf',hmass,near])

end OracleCount.GridCone
