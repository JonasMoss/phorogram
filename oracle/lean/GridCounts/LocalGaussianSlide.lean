module
public import GridCounts.LocalGaussianSlideSegment
public import GridCounts.LocalGaussianCurve
public import GridCounts.LocalShiftGaussian
import Mathlib.Tactic

/-! # Gaussian slope scores admit small translations in both coordinates

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Away from the
two windows, each cutoff isolates an increasing segment of one
score. The selected mass is proportional to the bandwidth, and
the allowed shift is independent of it.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem gaussian_score_slides {m : ℝ} (hm : 0 < m) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
      {A : Set ℝ} {b x y : ℝ} {χ ψ : ℝ → ℝ}, ContinuousOn f (Icc 0 1) →
      (∀ t ∈ Icc (0:ℝ) 1, m ≤ f t) → MeasurableSet A → (densLaw f).real A < 1 → 0 < b →
      Icc (x+b/4) (x+b/2) ⊆ Icc (0:ℝ) 1 ∩ Aᶜ →
      Icc (y+b/4) (y+b/2) ⊆ Icc (0:ℝ) 1 ∩ Aᶜ →
      (∀ t ∈ Icc (x+b/4) (x+b/2), χ t = 1 ∧ ψ t = 0) →
      (∀ t ∈ Icc (y+b/4) (y+b/2), ψ t = 1 ∧ χ t = 0) →
      ScoreSlides (outsideLaw (densLaw f) A)
        (fun t => (localGaussianScore χ b x t, localGaussianScore ψ b y t)) (c*b) d := by
  obtain ⟨p,q,hpq,hcurve⟩ := gaussian_curve_segment
  let d := (q-p)/3
  have hd : 0 < d := div_pos (sub_pos.mpr hpq) (by norm_num)
  refine ⟨m*d,d,mul_pos hm hd,hd,?_⟩
  intro f _ A b x y χ ψ hf hmin ha hp hb hsx hsy hx hy a ha'
  constructor
  · obtain ⟨hl,hr,hc,hder⟩ := hcurve hb x
    refine has_slide_segment hf hm hmin ha hp hb (by linarith) hsx hc hder hd ?_
      (fun s => (s,0)) ?_ ?_ ha'
    · rw [hl,hr]
      unfold d
      linarith
    · intro t ht
      simp [localGaussianScore_eq,gaussianCurve,(hx t ht).1,(hx t ht).2]
    · intros
      simp [Prod.mk_add_mk]
  · obtain ⟨hl,hr,hc,hder⟩ := hcurve hb y
    refine has_slide_segment hf hm hmin ha hp hb (by linarith) hsy hc hder hd ?_
      (fun s => (0,s)) ?_ ?_ ha'
    · rw [hl,hr]
      unfold d
      linarith
    · intro t ht
      simp [localGaussianScore_eq,gaussianCurve,(hy t ht).1,(hy t ht).2]
    · intros
      simp [Prod.mk_add_mk]

end OracleCount.GridCone
