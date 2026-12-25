module

public import PilotLower.Main
public import PilotCv.Slope

/-! # The kernel pilot with a cross-validated bandwidth on finer grids

The bandwidth `bh n X` is a minimizer of the least-squares criterion, chosen by any rule for ties. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PilotLower
open GeneralPilot GridGeneral KernelSlope PilotCv
variable {f : ℝ → ℝ} {bh : ∀ n : ℕ, (Fin n → ℝ) → ℝ}

/-- **The order of the number of bins, with a cross-validated bandwidth.** -/
theorem cv_order (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (E : ℝ) (hbh : ∀ n X, PilotCv.CvMin X (bh n X)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (GeneralPilot.sampleLaw f n).real
        {X | ¬ (c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) ≤ gridMinOf (kernelPilot (bh n X) X) G X ∧
          gridMaxOf (kernelPilot (bh n X) X) G X ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)))} ≤ δ := by
  obtain ⟨dn, hd⟩ := depth_seq
  obtain ⟨r, ν, hS⟩ := cv_condS (J := fun n => 2^dn n) h one_pos
    (hd.mono fun n hn => by rw [one_mul]; push_cast; exact hn.1) hbh
  exact condS_order h h0 hne E hd hS hδ

/-- **The cross-validated pilot against the oracle**: the counts are within a constant factor of each
other, up to probability δ. -/
theorem cv_both (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (E : ℝ) (hbh : ∀ n X, PilotCv.CvMin X (bh n X)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (GeneralPilot.sampleLaw f n).real
        {X | ¬ (gridMaxOf f G X ≤ C*gridMinOf (kernelPilot (bh n X) X) G X ∧
          gridMaxOf (kernelPilot (bh n X) X) G X ≤ C*gridMinOf f G X)} ≤ δ := by
  obtain ⟨dn, hd⟩ := depth_seq
  obtain ⟨r, ν, hS⟩ := cv_condS (J := fun n => 2^dn n) h one_pos
    (hd.mono fun n hn => by rw [one_mul]; push_cast; exact hn.1) hbh
  exact condS_vs_oracle h h0 hne E hd hS hδ

end OracleCount.PilotLower
