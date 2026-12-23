module

public import Uniform.Lower
public import Uniform.Pilot
public import SharpCount.ContentsRules

/-! # One rule that is uniformly as good as the oracle

The histogram fitted to the cross-validated spline has a risk whose ratio to the oracle risk tends
to one, uniformly over every set of densities with bounded energy that stays away from the uniform
density and that linear splines approximate uniformly well. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Uniform
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {S : Set (ℝ → ℝ)} {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)}
  {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}

/-- At this density and sample size the expected loss of the rule B is within the factor 1+ε of the
expected loss of the oracle. Both losses are integrable and the oracle risk is positive, so the
ratio is a genuine one. -/
structure SharpWithin (ε : ℝ) (f : ℝ → ℝ) (n : ℕ) (B : (Fin n → ℝ) → Bins) : Prop where
  loss_int : Integrable (fun X => histLoss f X (B X)) (sampleLaw f n)
  oracle_int : Integrable (oracleLoss f) (sampleLaw f n)
  oracle_pos : 0 < ∫ X, oracleLoss f X ∂sampleLaw f n
  one_le : 1 ≤ (∫ X, histLoss f X (B X) ∂sampleLaw f n) / ∫ X, oracleLoss f X ∂sampleLaw f n
  le : (∫ X, histLoss f X (B X) ∂sampleLaw f n) / (∫ X, oracleLoss f X ∂sampleLaw f n) ≤ 1 + ε

/-- **Uniform sharpness.** Let S be a set of densities in H¹[0,1] with energy at most Γ, each with a
value of at least 1+η, that linear splines approximate uniformly well. For every ε > 0 there is one
sample size N such that for all n ≥ N and all f in S the ratio of the risk of the rule to the oracle
risk is between 1 and 1+ε. The rule does not depend on S. -/
theorem uniform_sharp_spline (hR : FittedRule s B) (hS : ∀ f ∈ S, H1Density f) {Γ η : ℝ}
    (hΓ : ∀ f ∈ S, (∫ x in (0:ℝ)..1, deriv f x^2) ≤ Γ) (hη : 0 < η)
    (hsup : ∀ f ∈ S, ∃ x ∈ Icc (0:ℝ) 1, 1 + η ≤ f x) (hA : SplineClose S) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f ∈ S, SharpWithin ε f n (B n) := by
  obtain ⟨c, hc, N₁, hlow⟩ := oracle_lower_scaled Γ hη
  let D := 2/(ε/4) + 4
  have hD : 0 < D := by positivity
  let δ := ε/2*c/(4*D)
  have hδ : 0 < δ := by positivity
  obtain ⟨N₂, hpil⟩ := uniform_pilot hS hΓ hA hδ
  have hτ : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(7/3:ℝ) * (n:ℝ)^(-3:ℝ) < 2*δ :=
    rule_tol.eventually (gt_mem_nhds (by positivity))
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂, eventually_ge_atTop 1, hτ]
    with n hn1 hn2 hn hτ f hf
  have h := hS f hf
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have := sampleLaw_prob h n
  obtain ⟨hgi, hge⟩ := hpil n hn2 f hf (s n) (hR.index n) (hR.score n)
  have hge0 : (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(-3:ℝ) ≤ 2*δ := le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)) (by positivity)) hτ.le
  have hlo := hlow n hn1 f h (hΓ f hf) (hsup f hf)
  obtain ⟨C, -, hoC⟩ := oracle_risk h
  have hoi := (hoC n hn).1
  set τ := (n:ℝ)^(-3:ℝ)
  have hτ0 : 0 ≤ τ := by positivity
  have hnear := hR.near n hn
  have hgL (X : Fin n → ℝ) : MemLp (cvSpline n (s n) X) 2 unitVol := hatSum_memLp (2^top n) _
  have hcf : ContinuousOn f (Icc 0 1) := by
    have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this
  have hm : Measurable fun X => histLoss f X (B n X) :=
    (hR.countable n).measurable_comp (measurable_histLoss_fixed hcf)
  have hup1 : Integrable (fun X => 2 * oracleLoss f X +
      8 * (2 * sqDist (cvSpline n (s n) X) f + τ/2)) (sampleLaw f n) :=
    (hoi.const_mul 2).add (((hgi.const_mul 2).add (integrable_const _)).const_mul 8)
  have hli : Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) :=
    hup1.mono' hm.aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (histLoss_nonneg _ _ _)]
      exact (hnear X).loss_le hτ0 (h1_memLp h) (hgL X))
  have hup2 : Integrable (fun X => 2 * (ε/4) * oracleLoss f X +
      D * (2 * sqDist (cvSpline n (s n) X) f + τ/2)) (sampleLaw f n) :=
    (hoi.const_mul _).add (((hgi.const_mul 2).add (integrable_const _)).const_mul D)
  have h1 := integral_mono (hli.sub hoi) hup2 fun X =>
    (hnear X).excess hτ0 (h1_memLp h) (hgL X) (show 0 < ε/4 by positivity)
  have e1 := integral_sub hli hoi
  have e2 := integral_add (hoi.const_mul (2*(ε/4)))
    (((hgi.const_mul 2).add (integrable_const (τ/2))).const_mul D)
  have e3 := integral_add (hgi.const_mul 2) (integrable_const (μ := sampleLaw f n) (τ/2))
  simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul, integral_const, probReal_univ,
    one_smul] at h1 e1 e2 e3
  rw [e1, e2, e3] at h1
  set O := ∫ X, oracleLoss f X ∂sampleLaw f n
  set I := ∫ X, histLoss f X (B n X) ∂sampleLaw f n
  set G := ∫ X, sqDist (cvSpline n (s n) X) f ∂sampleLaw f n
  set T := (n:ℝ)^(2/3:ℝ)
  have hT : 0 < T := by positivity
  have hO : 0 < O := by
    by_contra! h0
    linarith [mul_nonpos_of_nonneg_of_nonpos hT.le h0]
  have hOI : O ≤ I := integral_mono hoi hli fun X => oracleLoss_le f X (hR.free n X)
  have h2 : D * (T * (2*G + τ/2)) ≤ ε/2*(T*O) := by
    have h3 : T*(2*G + τ/2) ≤ 4*δ := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hD.le
    have h5 : D*(4*δ) = ε/2*c := by simp only [δ]; field_simp
    linarith [mul_le_mul_of_nonneg_left hlo (show 0 ≤ ε/2 by positivity)]
  have h3 : I ≤ (1+ε)*O := by
    refine le_of_mul_le_mul_left ?_ hT
    linarith [mul_le_mul_of_nonneg_left h1 hT.le]
  exact ⟨hli, hoi, hO, (one_le_div hO).mpr hOI, (div_le_iff₀ hO).mpr h3⟩

/-- **Uniform sharpness**, with the condition on the slopes: the means of f' over 2^i equal cells
converge to f' in L²[0,1], uniformly over f in S. -/
theorem uniform_sharp (hR : FittedRule s B) (hS : ∀ f ∈ S, H1Density f) {Γ η : ℝ}
    (hΓ : ∀ f ∈ S, (∫ x in (0:ℝ)..1, deriv f x^2) ≤ Γ) (hη : 0 < η)
    (hsup : ∀ f ∈ S, ∃ x ∈ Icc (0:ℝ) 1, 1 + η ≤ f x) (hA : SlopesClose S) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f ∈ S, SharpWithin ε f n (B n) :=
  uniform_sharp_spline hR hS hΓ hη hsup (hA.spline hS) hε

end OracleCount.Uniform
