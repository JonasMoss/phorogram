module
public import GridCounts.ConeDensityLimit
public import GridCounts.ConePoissonTrial
import Mathlib.Tactic

/-! # A positive coarse probability for centered histogram counts

For oracle/notes/ratio-one-general.md, §3, Lemma 1, step 1. Rescale
the physical window [a,a+w] to [A,B]. Subtracting the count at the
spatial origin eliminates all observations to the left of the window.
The path remains defined beyond both ends for the outer guard estimates.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.PseudoRegular

theorem centeredCount_sub {P : Measure ℝ} [IsProbabilityMeasure P]
    {l a x : ℝ} (hla : l ≤ a) (hax : a ≤ x) (N : ℕ) (c : ℝ) (b : Batch) :
    centeredCount P N c l x b - centeredCount P N c l a b =
      centeredCount P N c a x b := by
  let g := fun i : ℕ => if i = 0 then l else if i = 1 then a else x
  have hg : Monotone g := by
    intro i j hij
    unfold g
    split_ifs <;> first | exact le_rfl | exact hla | exact hax | exact hla.trans hax | omega
  exact empirical_diff (P := P) (n := N) (c := c) hg (show 1 ≤ 2 by decide) b

def affineSite (A B a w z : ℝ) := a + w * ((z-A)/(B-A))

def relativeCounts (P : Measure ℝ) (N : ℕ) (c : ℝ) (x : ℝ → ℝ) (b : Batch) (z : ℝ) :=
  centeredCount P N c 0 (x z) b - centeredCount P N c 0 (x 0) b

theorem relativeCounts_window {P : Measure ℝ} [IsProbabilityMeasure P]
    {A B : ℝ} (ha : A < 0) (hb : 0 < B) {N : ℕ → ℕ} {a w c : ℕ → ℝ}
    {n : ℕ} (ha' : 0 ≤ a n) (hw : 0 ≤ w n) (b : Batch) {z : ℝ} (hz : z ∈ Icc A B) :
    relativeCounts P (N n) (c n) (affineSite A B (a n) (w n)) b z =
      windowCounts P N (windowSite a w) c n b (clamped ((z-A)/(B-A))) -
      windowCounts P N (windowSite a w) c n b (clamped ((-A)/(B-A))) := by
  have hd := sub_pos.mpr (ha.trans hb)
  have he (y : ℝ) (hy : y ∈ Icc A B) :
      windowCounts P N (windowSite a w) c n b (clamped ((y-A)/(B-A))) =
        centeredCount P (N n) (c n) 0 (affineSite A B (a n) (w n) y) b -
        centeredCount P (N n) (c n) 0 (a n) b := by
    have ht : (y-A)/(B-A) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hy.1) hd.le,(div_le_one hd).mpr (sub_le_sub_right hy.2 A)⟩
    rw [affineSite,centeredCount_sub ha' (le_add_of_nonneg_right (mul_nonneg hw ht.1)) _ _ b]
    simp [windowCounts,windowSite,clamped,projIcc_of_mem _ ht]
  have he0 := he 0 ⟨ha.le,hb.le⟩
  rw [zero_sub] at he0
  rw [he z hz,he0,sub_sub_sub_cancel_right]
  rfl

/-- The lower bound is independent of the fixed window, the density,
the moving centers, the grid and the final choice of omitted radius.
The threshold index may depend on all these choices. -/
theorem density_coarse_probability :
    ∃ p : ℝ, 0 < p ∧ ∀ {A B : ℝ}, A < -256 → 257 < B →
      ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {m : ℝ}
        {N : ℕ → ℕ} {a w r : ℕ → ℝ} {S : ℕ → Set ℝ} {g : ℕ → ℕ → ℝ}
        {L : ℕ → ℕ} {u : ℕ → ℝ},
      ContinuousOn f (Icc 0 1) → 0 < m → (∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) →
      ShrinkingWindow N a w r → (∀ n, (S n).Finite) →
      (∀ᶠ n in atTop, SpikeGrid (S n) (g n) (L n) (u n)) →
      Tendsto u atTop (𝓝 0) →
      ∀ κ : ℝ, 0 < κ → κ ≤ 1/10^13 → ∀ᶠ n in atTop,
        0 < ⌊κ/u n⌋₊ ∧ 128*⌊κ/u n⌋₊ ≤ L n ∧
        (poissonSample (densLaw f) (N n)).real
          {b | ¬ coarseTrial (S n) (Icc A B) (g n) (L n) ⌊κ/u n⌋₊
            (relativeCounts (densLaw f) (N n) (countScale f (B-A) N w r n)
              (affineSite A B (a n) (w n)) b)} ≤ 1-p := by
  obtain ⟨p,hp,hprob⟩ := poisson_coarse_probability
  refine ⟨p,hp,?_⟩
  intro A B ha hb f _ m N a w r S g L u hf hm hl hw hs hg hu
  have := densLaw_atomless f
  refine hprob ha hb (hw.clock hf hm hl (by linarith)) hs ?_ hg hu
  filter_upwards [hw.inside] with n hn b z hz
  exact relativeCounts_window (by linarith) (by linarith) hn.1 hn.2.1.le b hz.2

end OracleCount.GridCone
