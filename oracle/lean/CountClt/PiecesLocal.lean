module

public import CountClt.PiecesCutter
public import CountClt.SideCuts
import CountClt.RunProb
import Mathlib.Tactic

/-! # Rows of blocks in a part of the interval

`exists_local_cuts`: let every bin that meets U have a steep part of a fixed fraction of its length.
A row of k blocks inside of U has no cut with probability at most C exp(-c√k). The constants serve
all densities with the same bounds and all sets U. This is used near a critical point, where the
problem in other units gives a sequence of densities. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open AlmostSure GeneralPilot

/-- **A row inside of U has a cut**, up to a probability of C exp(-c√k). -/
theorem exists_local_cuts {lo hi S κ Λ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hκ : 0 < κ)
    (hΛ : 1 ≤ Λ) : ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (f : ℝ → ℝ) (U : Set ℝ), Bounds f lo hi S → Continuous f → H1Density f →
        KinkedAt f κ Λ U → [IsProbabilityMeasure (densLaw f)] →
      ∀ (k : ℕ) (y : ℕ → ℝ), (∀ j < k, IsBlock n b (y j) (y (j+1))) →
        (∀ j < k, Icc (y j) (y (j+1)) ⊆ U) →
        (poissonSample (densLaw f) n).real {w | ∀ j < k, ∀ κ, ¬ CutIn f n (y j) (y (j+1)) κ w} ≤
          C * Real.exp (-(c*√k)) := by
  classical
  obtain ⟨B, hB, hrun⟩ := run_prob_two_unif hhi.le 0
  obtain ⟨b, p, G, τ, hb, hp, hK⟩ := exists_local_cutter (S := S) hlo hhi hκ hΛ hB
  obtain ⟨C, c, hC, hc, hr⟩ := hrun b p hb hp 0 le_rfl
  refine ⟨b, C, c, hb, hC, hc, ?_⟩
  filter_upwards [hK, eventually_gt_atTop 0] with n hK hn f U hbd hf hd hU _ k y hy hyU
  have hK := hK f U hbd hf hd hU
  let A (_ : ℕ) (c d : ℝ) : Set Batch := if Icc c d ⊆ U then G f U n c d else univ
  have eA {c d : ℝ} (h : Icc c d ⊆ U) : A n c d = G f U n c d := ite_eq_left h
  have hev : ∀ c d, IsBlock n b c d → MeasurableSet[countField (Ico c d)] (A n c d) := by
    intro c d hbl
    by_cases h : Icc c d ⊆ U
    · rw [eA h]; exact hK.event c d hbl h
    · have : A n c d = univ := ite_eq_right h
      rw [this]; exact MeasurableSet.univ
  have hid : HasCounts (poissonSample (densLaw f) n) id (densLaw f) n :=
    ⟨fun E hE => countField_le _ _ hE, fun E _ => rfl⟩
  have h2f : densLaw f ≤ 2 • densLaw f := by rw [two_smul]; exact Measure.le_add_right le_rfl
  refine le_trans (measureReal_mono ?_) (hr n hn f hd hbd.high A hev k y hy (densLaw f) h2f
    (fun x _ => by simp) (fun j hj => by
      rw [eA (hyU j hj)]; exact hK.likely _ _ (hy j hj) (hyU j hj)) (densLaw f) h2f
    (fun x _ => by simp) (poissonSample (densLaw f) n) id id hid hid fun _ _ _ _ => rfl)
  intro w hw j hj h
  have h1 : w ∈ G f U n (y j) (y (j+1)) := eA (hyU j hj) ▸ h.1
  exact hw j hj _ ⟨hK.cut _ _ (hy j hj) (hyU j hj) w h1 h.2.1,
    hK.middle _ _ (hy j hj) (hyU j hj) w h1⟩

end OracleCount.CLT
