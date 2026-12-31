module
public import GridCounts.StableRampLoss
public import GridCounts.StableRampLaw
import Mathlib.Tactic

/-! # Mean second difference on the Gaussian lattice

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Compare a bounded change of minimum cost with the same observable after the reverse tilt. The endpoint terms leave a nonpositive correction to the loss.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {u a b h : ℝ} {k : ℕ}

theorem rampLoss_mean (hu : 0 < u) (hk : 0 < k)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ u*k) (hh : 0 ≤ h) :
    let f := fun p => rampLoss (latticeSites 0 u) (u*k) a b h (linePath p)
    Integrable f lineLaw ∧ (∫ p, f p ∂lineLaw) ≤
      4*(2*(u*k)+h)*h^2*√(b-a)*(b-a) := by
  intro f
  let S := latticeSites 0 u
  let r := u*k
  let F := rampValue S r a b h
  let M := 2*|h| * ((b-a)*r) + h^2*(b-a)
  have hr' : 0 < r := by unfold r; positivity
  have h₀ : 0 ∈ S := ⟨0,by simp⟩
  have hr : r ∈ S := ⟨k,by simp [r]⟩
  have hf := sampleSites_finite 0 0 r hu
  have hm := measurable_rampValue hf h₀ hr hr' a b h
  have hbound : ∀ W, |F W| ≤ M := rampValue_bound hf h₀ hr hr' ha hab hb h
  have hM := (abs_nonneg (F 0)).trans (hbound 0)
  have hi (Y : Path × Path → ℝ → ℝ) (hy : Measurable Y) :
      Integrable (fun p => F (Y p)) lineLaw :=
    (integrable_const M).mono' (hm.comp hy).aestronglyMeasurable
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hbound _)
  let X := fun p => rampTilt (linePath p) a b (-h)
  have h₁ := hi X (Measurable.of_eval fun t => by unfold X rampTilt linePath; fun_prop)
  have h₂ := hi linePath (Measurable.of_eval fun t => by unfold linePath; fun_prop)
  let C := 2*(-h)^2*(b-a)^2/r
  have hc : 0 ≤ C := by unfold C; positivity
  have he : f = fun p => F (X p) - F (linePath p) - C := by
    funext p
    have hd := rampValue_reverse hr' ha hab hb S (linePath p) (-h)
    rw [neg_neg] at hd
    change -F (linePath p) - rampValue S r a b (-h) (linePath p) = _
    change F (X p) + rampValue S r a b (-h) (linePath p) = C at hd
    linarith only [hd]
  rw [he]
  refine ⟨(h₁.sub h₂).sub (integrable_const _),?_⟩
  have hi₀ : Integrable (fun p => F (X p) - F (linePath p)) lineLaw := h₁.sub h₂
  simp only
  rw [integral_sub hi₀ (integrable_const C),integral_sub h₁ h₂,integral_const,
    probReal_univ,one_smul]
  have ht := rampTilt_integral (h:=-h) hu ha hab hb hM hm hbound
    (rampValue_congr hf h₀ hr hr' a b h)
  refine (sub_le_self _ hc).trans ((le_abs_self _).trans (ht.trans_eq ?_))
  unfold M r
  rw [abs_neg,abs_of_nonneg hh]
  ring

end OracleCount.GridCone
