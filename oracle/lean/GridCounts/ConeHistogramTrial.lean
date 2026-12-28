module
public import GridCounts.ConeGrowingTrial
import Mathlib.Tactic

/-! # Poisson trials in physical histogram coordinates

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Use a physical
origin x₀ and length h per unit of normalized space. The single cutoff
K gives the margin inside the support, the count threshold and the
mesh threshold. The later guard horizon is unrestricted.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- The same lower bound holds for all eligible centers and grids.
The normalized path uses the density at the physical origin. -/
def HistogramCoarse (P : Measure ℝ) [IsProbabilityMeasure P] (f : ℝ → ℝ)
    (p κ K : ℝ) : Prop :=
  ∀ {N : ℕ} {x₀ h : ℝ} {S : Set ℝ} {g : ℕ → ℝ} {L : ℕ} {u : ℝ},
    0 < h → K*h ≤ x₀ → x₀+K*h ≤ 1 → K ≤ (N:ℝ)*h → u ≤ 1/K →
    S.Finite → SpikeGrid S g L u → GuardSites S → (∀ z ∈ S, x₀+h*z ∈ Icc 0 1) →
    0 < ⌊κ/u⌋₊ ∧ 128*⌊κ/u⌋₊ ≤ L ∧ ∀ U : Set ℝ,
      (poissonSample P N).real
        {b | ¬ coarseTrial S U g L ⌊κ/u⌋₊
          (relativeCounts P N (√(1/((N:ℝ)*h*f x₀))) (fun z => x₀+h*z) b)} ≤ 1-p

theorem histogram_coarse_probability :
    ∃ p : ℝ, 0 < p ∧ ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {m : ℝ},
      ContinuousOn f (Icc 0 1) → 0 < m → (∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) →
      ∀ κ : ℝ, 0 < κ → κ ≤ 1/10^13 → ∃ K : ℝ, 0 < K ∧ HistogramCoarse (densLaw f) f p κ K := by
  obtain ⟨p,hp,hs⟩ := growing_density_coarse
  refine ⟨p,hp,?_⟩
  intro f _ m hf hm hl
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  obtain ⟨R,hR,hgood⟩ := hs hf hm hl (M := M) (fun x hx => hM (mem_image_of_mem f hx))
  let A := -256-R
  let B := 257+R
  let D := B-A
  have hA : A < 0 := by unfold A; linarith
  have hB : 0 < B := by unfold B; linarith
  have hD : 1 ≤ D := by unfold D B A; linarith
  have hd : 0 < D := by linarith
  intro κ hk hk'
  obtain ⟨k,hk,hcut⟩ := hgood κ hk hk'
  let K := (k+2)*D
  have hkK : k ≤ K := by unfold K; nlinarith
  refine ⟨K,hk.trans_le hkK,?_⟩
  intro N x₀ h S g L u hh hleft hright hn hu hfin hg hsites hgrid
  let a := x₀+h*A
  let w := D*h
  have hmargin : 2*D*h ≤ K*h :=
    mul_le_mul_of_nonneg_right (by unfold K; nlinarith) hh.le
  have h0 : 0 ≤ a := by
    have he : -A ≤ 2*D := by unfold D; linarith
    unfold a
    linarith only [mul_le_mul_of_nonneg_left he hh.le,hmargin,hleft]
  have hw : 0 < w := by unfold w; positivity
  have hax : a ≤ x₀ := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hh.le hA.le)
  have h1 : a+2*w ≤ 1 := by unfold w; linarith
  have hx : x₀ ∈ Icc a (a+w) := by
    refine ⟨hax,?_⟩
    unfold a w D
    linarith [mul_pos hh hB]
  have hsmall : w ≤ 1/k := by
    apply (le_div_iff₀ hk).mpr
    unfold w
    unfold K at hright
    linarith only [hright,hax,h0,mul_pos hd hh]
  have hcount : k ≤ (N:ℝ)*w := by
    refine (hkK.trans hn).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact le_mul_of_one_le_left hh.le hD
  have he : affineSite A B a w = fun z => x₀+h*z := by
    funext z
    change x₀+h*A + D*h*((z-A)/D) = _
    field_simp
    ring
  have hscale : (B-A)/((N:ℝ)*w*f x₀) = 1/((N:ℝ)*h*f x₀) := by
    change D/((N:ℝ)*(D*h)*f x₀) = _
    rw [show (N:ℝ)*(D*h)*f x₀ = D*((N:ℝ)*h*f x₀) by ring,div_mul_eq_div_div]
    simp [hd.ne']
  have htest := hcut h0 hw h1 hx hsmall hcount (hu.trans (one_div_le_one_div_of_le hk hkK))
    hfin hg hsites (by rw [he]; exact hgrid)
  rw [he,hscale] at htest
  exact htest

theorem linear_coarse_probability :
    ∃ p : ℝ, 0 < p ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1/10^13 →
      ∃ K : ℝ, 0 < K ∧ HistogramCoarse linearLaw density p κ K := by
  have : IsProbabilityMeasure (densLaw density) := inferInstanceAs (IsProbabilityMeasure linearLaw)
  obtain ⟨p,hp,h⟩ := histogram_coarse_probability
  exact ⟨p,hp,h (f := density) (by unfold density; fun_prop) (by norm_num : (0:ℝ) < 1/2)
    (fun _ hx => le_add_of_nonneg_right hx.1)⟩

end OracleCount.GridCone
