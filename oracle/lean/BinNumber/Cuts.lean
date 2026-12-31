import FrequencyRule.Score
import GeneralPilot.Rule

/-! # Histograms with cuts that depend on the sample

A histogram with k bins is given by its k + 1 cuts, 0 and 1 included. The loss is measurable when
the cuts are measurable functions of the sample. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.BinNumber
open GeneralPilot FrequencyRule

variable {n k : ℕ} {w : ℝ}

/-- The k bins between the cuts c 0, …, c k. -/
def cutBins (c : Fin (k+1) → ℝ) : Bins :=
  Finset.univ.image fun j : Fin k => (c j.castSucc, c j.succ)

/-- The cuts of a partition of [0,1]: they increase strictly from 0 to 1. -/
structure Cuts (c : Fin (k+1) → ℝ) : Prop where
  first : c 0 = 0
  last : c (Fin.last k) = 1
  mono : StrictMono c

/-- The cuts of a partition of [0,1] into bins of width at least w. -/
structure WideCuts (w : ℝ) (c : Fin (k+1) → ℝ) : Prop where
  first : c 0 = 0
  last : c (Fin.last k) = 1
  wide : ∀ j : Fin k, w ≤ c j.succ - c j.castSucc

theorem WideCuts.cuts {c : Fin (k+1) → ℝ} (h : WideCuts w c) (hw : 0 < w) : Cuts c :=
  ⟨h.first, h.last, Fin.strictMono_iff_lt_succ.mpr fun j => by linarith [h.wide j]⟩

variable {c : Fin (k+1) → ℝ}

theorem Cuts.mem (h : Cuts c) (j : Fin (k+1)) : c j ∈ Icc (0:ℝ) 1 :=
  ⟨h.first ▸ h.mono.monotone (Fin.zero_le j), h.last ▸ h.mono.monotone (Fin.le_last j)⟩

theorem Cuts.lt (h : Cuts c) (j : Fin k) : c j.castSucc < c j.succ := h.mono Fin.castSucc_lt_succ

theorem Cuts.injective (h : Cuts c) :
    Function.Injective fun j : Fin k => (c j.castSucc, c j.succ) := fun _ _ e =>
  Fin.castSucc_injective k (h.mono.injective (Prod.mk.inj e).1)

theorem Cuts.free (h : Cuts c) : FreePartition (cutBins c) := by
  refine ⟨?_, fun _ _ => ⟨trivial, trivial⟩, ?_, fun t ht => ?_⟩
  · simp only [cutBins, Finset.forall_mem_image]
    exact fun j _ => ⟨(h.mem _).1, h.lt j, (h.mem _).2⟩
  · simp only [cutBins, Finset.forall_mem_image]
    intro i _ j _
    rcases lt_trichotomy i j with e | rfl | e
    · exact .inr (.inl (h.mono.monotone (Fin.succ_le_castSucc_iff.mpr e)))
    · exact .inl rfl
    · exact .inr (.inr (h.mono.monotone (Fin.succ_le_castSucc_iff.mpr e)))
  · have key : ∀ j : Fin (k+1), c j ≤ t ∨ ∃ i : Fin k, c i.castSucc ≤ t ∧ t < c i.succ := by
      intro j
      induction j using Fin.induction with
      | zero => exact .inl (h.first ▸ ht.1)
      | succ i ih =>
        rcases ih with ih | ih
        · rcases le_or_gt (c i.succ) t with h1 | h1
          · exact .inl h1
          · exact .inr ⟨i, ih, h1⟩
        · exact .inr ih
    rcases key (Fin.last k) with h1 | ⟨i, h1, h2⟩
    · rw [h.last] at h1; exact (h1.not_gt ht.2).elim
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), h1, h2⟩

theorem Cuts.sum (h : Cuts c) (φ : ℝ × ℝ → ℝ) :
    ∑ e ∈ cutBins c, φ e = ∑ j : Fin k, φ (c j.castSucc, c j.succ) :=
  Finset.sum_image fun _ _ _ _ e => h.injective e

theorem mass_meas {l r : (Fin n → ℝ) → ℝ} (hl : Measurable l) (hr : Measurable r) :
    Measurable fun X : Fin n → ℝ => sampleMass X (l X) (r X) := by
  unfold sampleMass
  refine (Finset.measurable_sum _ fun i _ => ?_).div_const _
  exact Measurable.ite ((measurableSet_le hl (measurable_pi_apply i)).inter
    (measurableSet_lt (measurable_pi_apply i) hr)) measurable_const measurable_const

/-- The loss for a pilot computed from the sample is measurable when the cuts are. -/
theorem loss_meas {g : (Fin n → ℝ) → ℝ → ℝ} (hg : Measurable (Function.uncurry g))
    {c : (Fin n → ℝ) → Fin (k+1) → ℝ} (hc : Measurable c) (h : ∀ X, Cuts (c X)) :
    Measurable fun X => histLoss (g X) X (cutBins (c X)) := by
  have hj (j) : Measurable fun X => c X j := (measurable_pi_apply j).comp hc
  have h1 : Measurable (Function.uncurry fun X x => (histogram X (cutBins (c X)) x - g X x) ^ 2) := by
    refine Measurable.pow_const (Measurable.sub ?_ hg) 2
    have e : (Function.uncurry fun X x => histogram X (cutBins (c X)) x) =
        fun p : (Fin n → ℝ) × ℝ => ∑ j : Fin k, (Ico (c p.1 j.castSucc) (c p.1 j.succ)).indicator
          (fun _ => sampleHeight p.1 (c p.1 j.castSucc) (c p.1 j.succ)) p.2 := by
      funext p
      exact (h p.1).sum fun e => (Ico e.1 e.2).indicator (fun _ => sampleHeight p.1 e.1 e.2) p.2
    change Measurable (Function.uncurry fun X x => histogram X (cutBins (c X)) x)
    rw [e]
    refine Finset.measurable_sum _ fun j _ => ?_
    simp only [indicator_apply]
    refine Measurable.ite ((measurableSet_le ((hj _).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((hj _).comp measurable_fst))) ?_ measurable_const
    exact ((mass_meas (hj _) (hj _)).div ((hj _).sub (hj _))).comp measurable_fst
  have h2 : (fun X => histLoss (g X) X (cutBins (c X))) =
      fun X => ∫ x, (histogram X (cutBins (c X)) x - g X x) ^ 2 ∂unitVol :=
    funext fun X => sqDist_eq (histogram X (cutBins (c X))) (g X)
  rw [h2]
  exact h1.stronglyMeasurable.integral_prod_right.measurable

theorem loss_meas_fixed {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {c : (Fin n → ℝ) → Fin (k+1) → ℝ} (hc : Measurable c) (h : ∀ X, Cuts (c X)) :
    Measurable fun X => histLoss f X (cutBins (c X)) := by
  have hc' : Continuous (ext f) := hf.comp_continuous (by fun_prop) clip_mem
  simp_rw [← histLoss_ext f]
  exact loss_meas (g := fun _ => ext f) (hc'.measurable.comp measurable_snd) hc h

/-- The training score of a histogram depends on the masses and widths of its bins only. -/
theorem score_eq (h : Cuts c) (X : Fin n → ℝ) :
    score X (cutBins c) =
      -∑ j : Fin k, sampleMass X (c j.castSucc) (c j.succ) ^ 2 / (c j.succ - c j.castSucc) := by
  rw [score, histogram_mean h.free, histogram_sq h.free,
    h.sum fun e => sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1)]
  ring

end OracleCount.BinNumber
