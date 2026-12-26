module

public import KernelSlope.Condition
public import GridPilot.Main

/-! # The kernel pilot finds the cuts of the oracle

Theorem 1 and Corollary 3 of notes/grid-pilots.md together. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot GridPilot SharpRisk
variable {f : ℝ → ℝ} {b₁ b₂ : ℕ → ℝ} {G : ℕ → ℕ} {l : ℝ}

/-- The kernel pilot has a consistent slope, with a bandwidth chosen from the sample in any way, if it
stays in the range [b₁,b₂] with probability tending to one. -/
theorem kernel_slopeConsistent (h : H1Density f) (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n)
    (hb0 : Tendsto b₂ atTop (𝓝 0)) (hnb : Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop)
    {bh : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hbh : ∀ n X, 0 < bh n X)
    (hr : Tendsto (fun n => sampleLaw f n {X | bh n X ∉ Icc (b₁ n) (b₂ n)}) atTop (𝓝 0)) :
    SlopeConsistent f fun n X => kernelPilot (bh n X) X :=
  ⟨fun n X => (kernelPilot_contDiff (hbh n X) X).continuous.continuousOn,
    fun _ hη => kernel_variation_data h hb hb' hb0 hnb hbh hr hη⟩

/-- **On a critical grid the kernel pilot has the cuts and the count of the oracle**, for all
bandwidths of the range and all best fits at once, with probability tending to one. -/
theorem kernel_cuts (h : H1Density f) (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n)
    (hb0 : Tendsto b₂ atTop (𝓝 0)) (hnb : Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop)
    (hl : 0 < l) (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => sampleLaw f n {X | ∃ b ∈ Icc (b₁ n) (b₂ n), ∃ B C,
      GridFit (kernelPilot b X) X (G n) B ∧ GridFit f X (G n) C ∧
      ¬ ((cutDiff (G n) B C : ℝ) ≤ ε * occupied X C ∧
        |(occupied X B : ℝ) - occupied X C| ≤ ε * occupied X C)}) atTop (𝓝 0) := by
  classical
  -- the worst bandwidth is a function of the sample
  let bad (n : ℕ) (X : Fin n → ℝ) (b : ℝ) : Prop :=
    b ∈ Icc (b₁ n) (b₂ n) ∧ Off f (kernelPilot b X) X (G n) ε
  let bh (n : ℕ) (X : Fin n → ℝ) : ℝ := if hX : ∃ b, bad n X b then hX.choose else b₁ n
  have h1 (n X) : bh n X ∈ Icc (b₁ n) (b₂ n) := by
    simp only [bh]; split_ifs with hX
    · exact hX.choose_spec.1
    · exact ⟨le_rfl, hb' n⟩
  have hp := kernel_slopeConsistent h hb hb' hb0 hnb (bh := bh)
    (fun n X => (hb n).trans_le (h1 n X).1) (by simp [h1])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (pilot_critical h hp hz hne hl hG hε) (fun _ => zero_le) fun n => measure_mono ?_
  rintro X ⟨b, hb, hX⟩
  have hX' : ∃ b, bad n X b := ⟨b, hb, hX⟩
  have h2 := hX'.choose_spec.2
  have h3 : bh n X = hX'.choose := dite_eq_left hX'
  change Off f (kernelPilot (bh n X) X) X (G n) ε
  rwa [h3]

end OracleCount.KernelSlope
