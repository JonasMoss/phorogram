module
public import GridCounts.ConeDistantGuard
import Mathlib.Tactic

/-! # Guard parameters for the sampled density

For oracle/notes/ratio-one-general.md, §3, Lemma 1, rate. The upper
density bound controls all intervals between grid sites in the support,
including those extending beyond the central comparison window.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f : ℝ → ℝ} {m M A B a w r : ℝ} {S : Set ℝ} {N : ℕ}

theorem densLaw_upper (hf : ContinuousOn f (Icc 0 1))
    (hl : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hu : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    {l b : ℝ} (h0 : 0 ≤ l) (hb : l ≤ b) (h1 : b ≤ 1) :
    (densLaw f).real (Ioc l b) ≤ (b-l)*M := by
  have hs : Icc l b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc h0 h1
  rw [densLaw_interval hf hl h0 hb h1]
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using
    intervalIntegral.integral_mono_on (μ := volume) hb
      ((hf.mono hs).intervalIntegrable_of_Icc hb) (intervalIntegrable_const (c := M))
      (fun x hx => hu x (hs hx))

theorem affineSite_mono (hd : A < B) (hw : 0 < w) (a : ℝ) : Monotone (affineSite A B a w) := by
  intro x y h
  have := sub_pos.mpr hd
  unfold affineSite
  gcongr

theorem density_guard_parameters (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hu : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hd : A < B) (hw : 0 < w) (hr : r ∈ Icc (0:ℝ) 1)
    (hmany : (B-A)/m ≤ (N:ℝ)*w)
    (hs : ∀ z ∈ S, affineSite A B a w z ∈ Icc 0 1) :
    let c := √((B-A)/((N:ℝ)*w*f r))
    c ≤ 1 ∧ GuardVariance (densLaw f) N c (M/m) S (affineSite A B a w) := by
  have hD := sub_pos.mpr hd
  have hfr := hm.trans_le (hl r hr)
  have hM := hfr.trans_le (hu r hr)
  have hp := (div_pos hD hm).trans_le hmany
  have hn := pos_of_mul_pos_left hp hw.le
  have hd' := mul_pos hp hfr
  dsimp only
  constructor
  · apply Real.sqrt_le_one.mpr
    exact (div_le_one hd').mpr (((div_le_iff₀ hm).mp hmany).trans
      (mul_le_mul_of_nonneg_left (hl r hr) hp.le))
  intro x hx y hy hxy
  have ho := affineSite_mono hd hw a hxy
  have hmass := densLaw_upper hf (fun x hx => hm.le.trans (hl x hx)) hu
    (hs x hx).1 ho (hs y hy).2
  rw [Real.sq_sqrt (div_nonneg hD.le hd'.le)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hn.le)
    (div_nonneg hD.le hd'.le)).trans ?_
  calc
    _ = (M / f r)*(y-x) := by unfold affineSite; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hM.le hm (hl r hr))
      (sub_nonneg.mpr hxy)

theorem density_guard_failure [IsProbabilityMeasure (densLaw f)]
    (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hu : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hd : A < B) (hw : 0 < w) (hr : r ∈ Icc (0:ℝ) 1)
    (hmany : (B-A)/m ≤ (N:ℝ)*w)
    (hs : ∀ z ∈ S, affineSite A B a w z ∈ Icc 0 1)
    (hfin : S.Finite) (hanchors : GuardSites S) {R : ℝ} {U : Set ℝ}
    (hR : 0 ≤ R) (hU : Icc (-256-R) (257+R) ⊆ U) :
    (poissonSample (densLaw f) N).real (distantFailure S U
      (relativeCounts (densLaw f) N (√((B-A)/((N:ℝ)*w*f r))) (affineSite A B a w))) ≤
      4*exp (-(m/(2*M))*(31+R/2)) := by
  have hle := (hl r hr).trans (hu r hr)
  have hM := hm.trans_le hle
  obtain ⟨hj,hv⟩ := density_guard_parameters hf hm hl hu hd hw hr hmany hs
  refine poisson_guard_failure hfin hanchors hR hU (affineSite_mono hd hw a)
    (fun z hz => (hs z hz).1) hv (by positivity) ?_ ?_
  · exact le_of_eq (by field_simp)
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (by positivity) hj).trans
      ((div_le_one (by positivity)).mpr (by linarith))

end OracleCount.GridCone
