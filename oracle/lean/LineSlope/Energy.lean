module

public import LineSlope.Smooth
public import KernelCv.Rate
public import KernelCv.Expand

/-! # The energy of the slope between two bandwidths

`bandEnergy p h f` is the squared distance of the slopes smoothed with bandwidths p and h.
`lineEnergy p h X` estimates it without bias from the pairs of distinct observations.
`energy_error` and `slope_noise` bound the errors for every density in H¹(ℝ). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open GeneralPilot SharpRisk LineRisk KernelCv
variable {f u k : ℝ → ℝ} {n : ℕ} {b c p h : ℝ}

/-! ### Kernels of both signs -/

theorem abs_mass (hi : Integrable k) (h1 : ∫ t, |k t| ≤ c) :
    ∫⁻ t, ENNReal.ofReal |k t| ≤ ENNReal.ofReal c := by
  rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h1

/-- Convolution with k has norm at most ∫ |k| on L². -/
theorem conv_bound (hk : Continuous k) (hi : Integrable k) (hc : 0 < c) (h1 : ∫ t, |k t| ≤ c)
    (hm : Measurable u) (hu : MemLp u 2 volume) :
    MemLp (fun x => ∫ t, k (x - t) * u t) 2 volume ∧
      ∫ x, (∫ t, k (x - t) * u t) ^ 2 ≤ c ^ 2 * ∫ x, u x ^ 2 := by
  have hj : Measurable fun z : ℝ × ℝ => |k (z.1 - z.2)| / c :=
    (Continuous.measurable (by fun_prop : Continuous fun z : ℝ × ℝ => |k (z.1 - z.2)|)).div_const c
  have hc1 : ENNReal.ofReal c⁻¹ * ENNReal.ofReal c = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  have hmass := abs_mass hi h1
  have hmk : Measurable fun t => ENNReal.ofReal |k t| := hk.abs.measurable.ennreal_ofReal
  have e (g : ℝ → ℝ) (hg : ∫⁻ t, ENNReal.ofReal |k (g t)| = ∫⁻ t, ENNReal.ofReal |k t|)
      (hgm : Measurable g) : ∫⁻ t, ENNReal.ofReal (|k (g t)| / c) ≤ 1 := by
    simp_rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.mpr hc).le]
    rw [lintegral_const_mul (f := fun t => ENNReal.ofReal |k (g t)|) _ (hmk.comp hgm), hg, ← hc1]
    exact mul_le_mul_right hmass _
  have hma : Measurable fun x => |u x| := continuous_abs.measurable.comp hm
  obtain ⟨a1, a2⟩ := schur_bound (μ := volume) (u := fun x => |u x|) (K := fun x t => |k (x - t)| / c) hj
    (fun x t => by positivity)
    (fun x => e (fun t => x - t) (lintegral_sub_left_eq_self (fun t => ENNReal.ofReal |k t|) x)
      (by fun_prop))
    (fun t => e (fun x => x - t) (lintegral_sub_right_eq_self (fun t => ENNReal.ofReal |k t|) t)
      (by fun_prop)) hma hu.abs
  have hs : AEStronglyMeasurable (fun x => ∫ t, k (x - t) * u t) volume :=
    (((Continuous.measurable (by fun_prop : Continuous fun z : ℝ × ℝ => k (z.1 - z.2))).mul
      (hm.comp measurable_snd)).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  have hp (x : ℝ) : |∫ t, k (x - t) * u t| ≤ c * ∫ t, |k (x - t)| / c * |u t| := by
    refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [abs_mul]; field_simp
  have h0 (x : ℝ) : 0 ≤ ∫ t, |k (x - t)| / c * |u t| := integral_nonneg fun _ => by positivity
  have hM : MemLp (fun x => ∫ t, k (x - t) * u t) 2 volume :=
    a1.of_le_mul hs (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (h0 x)]; exact hp x)
  refine ⟨hM, ?_⟩
  simp only [sq_abs] at a2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a2 (sq_nonneg c))
  rw [← integral_const_mul]
  refine integral_mono hM.integrable_sq (a1.integrable_sq.const_mul _) fun x => ?_
  dsimp only
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hp x) 2

/-- The bound for the density. -/
def supBound (f : ℝ → ℝ) : ℝ := 1 + ((∫ y, f y ^ 2) + ∫ y, deriv f y ^ 2) / 2

/-- The setting of the moment bounds for a convolution kernel of any sign. -/
theorem conv_setup (h : LineH1 f) (hk : Continuous k) (hi : Integrable k) (hc : 0 < c)
    (h1 : ∫ t, |k t| ≤ c) (h2 : Integrable fun t => k t ^ 2) {D : ℝ} (hD : ∫ t, k t ^ 2 ≤ D) :
    KerSetup volume (tailLaw f) f (supBound f) (c ^ 2) D fun x t => k (x - t) where
  dens_meas := (lineH1_cont h).measurable
  dens_nonneg := h.density.nonneg
  dens_le x := (le_abs_self _).trans ((slopePair h).bound x)
  dens_memLp := (slopePair h).usq
  law := rfl
  A_nonneg := sq_nonneg c
  meas := Continuous.measurable (by fun_prop : Continuous fun z : ℝ × ℝ => k (z.1 - z.2))
  op := (conv_bound hk hi hc h1 (lineH1_cont h).measurable (slopePair h).usq).2
  adj u hm hu := by
    have h3 := conv_bound (k := fun t => k (-t)) (hk.comp continuous_neg) hi.comp_neg hc
      (by rw [integral_neg_eq_self (fun t => |k t|)]; exact h1) hm hu
    simp only [neg_sub] at h3
    exact h3
  col_memLp := ae_of_all _ fun t =>
    ((memLp_two_iff_integrable_sq hk.aestronglyMeasurable).mpr h2).comp_measurePreserving
      (measurePreserving_sub_right volume t)
  col := ae_of_all _ fun t => (integral_sub_right_eq_self (fun x => k x ^ 2) t).trans_le hD

/-! ### The kernel of the band -/

theorem slopeKernel_integrable (hb : 0 < b) : Integrable (slopeKernel b) := by
  have h1 : Integrable (slopeKernel 1) := by
    refine ((integrable_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)).const_mul
      (-(1 / √(2 * Real.pi)))).congr (ae_of_all _ fun u => ?_)
    simp only [slopeKernel, gaussKernel, div_one, one_mul, one_pow]
    rw [show -(1/2) * u ^ 2 = -u ^ 2 / 2 by ring]; ring
  refine ((h1.comp_div hb.ne').div_const (b ^ 2)).congr (ae_of_all _ fun u => ?_)
  exact (slopeKernel_scale hb u).symm

/-- The integral of the absolute slope of the kernel with b = 1. -/
def slopeAbs : ℝ := ∫ u, |slopeKernel 1 u|

theorem slopeAbs_nonneg : 0 ≤ slopeAbs := integral_nonneg fun _ => abs_nonneg _

theorem slopeKernel_abs (hb : 0 < b) : ∫ u, |slopeKernel b u| = slopeAbs / b := by
  have h1 (u : ℝ) : |slopeKernel b u| = |slopeKernel 1 (u / b)| / b ^ 2 := by
    rw [slopeKernel_scale hb, abs_div, abs_of_pos (by positivity : 0 < b ^ 2)]
  simp_rw [h1]
  rw [integral_div, Measure.integral_comp_div (fun u => |slopeKernel 1 u|), abs_of_pos hb,
    smul_eq_mul, slopeAbs]
  field_simp

/-- The kernel of the difference of two slopes. -/
def bandKernel (p h u : ℝ) : ℝ := slopeKernel p u - slopeKernel h u

/-- The estimate of the energy between the bandwidths, from pairs of distinct observations. -/
def lineEnergy {n : ℕ} (p h : ℝ) (X : Fin n → ℝ) : ℝ :=
  pairMean (fun s t => ∫ x, bandKernel p h (x - s) * bandKernel p h (x - t)) X

/-- The energy between the bandwidths. -/
def bandEnergy (p h : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x, (smoothed p (deriv f) x - smoothed h (deriv f) x) ^ 2

theorem bandEnergy_nonneg (p h : ℝ) (f : ℝ → ℝ) : 0 ≤ bandEnergy p h f :=
  integral_nonneg fun _ => sq_nonneg _

/-- The constant for the norm of the band kernel. -/
def bandConst : ℝ := 2 * slopeAbs + 1

theorem band_setup (hf : LineH1 f) (h0 : 0 < h) (hp : h ≤ p) :
    KerSetup volume (tailLaw f) f (supBound f) ((bandConst / h) ^ 2) (4 * slopeConst / h ^ 3)
      fun x t => bandKernel p h (x - t) := by
  have p0 := h0.trans_le hp
  have i1 := slopeKernel_integrable p0
  have i2 := slopeKernel_integrable h0
  have s1 := slopeKernel_sq_int p0
  have s2 := slopeKernel_sq_int h0
  have ha := slopeAbs_nonneg
  have hc := slopeConst_nonneg
  have m1 : MemLp (bandKernel p h) 2 volume := (slopeKernel_memLp p0).sub (slopeKernel_memLp h0)
  refine conv_setup hf ((slopeKernel_cont p).sub (slopeKernel_cont h)) (i1.sub i2)
    (div_pos (by unfold bandConst; linarith) h0) ?_ m1.integrable_sq ?_
  · refine (integral_mono (i1.sub i2).abs (i1.abs.add i2.abs) fun u =>
      abs_sub (slopeKernel p u) (slopeKernel h u)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add i1.abs i2.abs, slopeKernel_abs p0, slopeKernel_abs h0]
    have : slopeAbs / p ≤ slopeAbs / h := by gcongr
    have h3 : bandConst / h = slopeAbs / h + slopeAbs / h + 1 / h := by unfold bandConst; ring
    have : 0 < 1 / h := by positivity
    linarith
  · refine (integral_mono m1.integrable_sq ((s1.const_mul 2).add (s2.const_mul 2)) fun u => ?_).trans ?_
    · simp only [bandKernel, Pi.add_apply]
      nlinarith [sq_nonneg (slopeKernel p u + slopeKernel h u)]
    · simp only [Pi.add_apply]
      rw [integral_add (s1.const_mul 2) (s2.const_mul 2), integral_const_mul, integral_const_mul,
        slopeKernel_sq p0, slopeKernel_sq h0]
      have : slopeConst / p ^ 3 ≤ slopeConst / h ^ 3 := by gcongr
      have h3 : 4 * slopeConst / h ^ 3 = 2 * (slopeConst / h ^ 3) + 2 * (slopeConst / h ^ 3) := by
        ring
      linarith

theorem band_cen (hf : LineH1 f) (p0 : 0 < p) (h0 : 0 < h) (x : ℝ) :
    cen (tailLaw f) (fun x t => bandKernel p h (x - t)) x =
      smoothed p (deriv f) x - smoothed h (deriv f) x := by
  have hu := (slopePair hf).usq
  have hS {b : ℝ} (hb : 0 < b) : Integrable fun y => slopeKernel b (x - y) * f y :=
    ((slopeKernel_memLp hb).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)).integrable_mul hu
  rw [cen, integral_tailLaw hf.density, smoothed, smoothed, ← smooth_slope hf p0,
    ← smooth_slope hf h0, ← integral_sub (hS p0) (hS h0)]
  exact integral_congr_ae (ae_of_all _ fun y => sub_mul _ _ _)

theorem bandEnergy_le (hf : LineH1 f) (p0 : 0 < p) (h0 : 0 < h) :
    bandEnergy p h f ≤ 4 * ∫ x, deriv f x ^ 2 := by
  have h1 := smoothed_memLp p0 (measurable_deriv f) (deriv_memLp hf)
  have h2 := smoothed_memLp h0 (measurable_deriv f) (deriv_memLp hf)
  refine (integral_mono (h1.1.sub h2.1).integrable_sq ((h1.1.integrable_sq.const_mul 2).add
    (h2.1.integrable_sq.const_mul 2)) fun x => ?_).trans ?_
  · simp only [Pi.add_apply, Pi.sub_apply]
    nlinarith [sq_nonneg (smoothed p (deriv f) x + smoothed h (deriv f) x)]
  · simp only [Pi.add_apply]
    rw [integral_add (h1.1.integrable_sq.const_mul 2) (h2.1.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul]
    linarith [h1.2, h2.2]

/-- The estimate minus the energy is a centered pair average plus a centered mean. -/
theorem energy_split {K : ℝ → ℝ → ℝ} {F A D : ℝ} [IsProbabilityMeasure (tailLaw f)]
    (hK : KerSetup volume (tailLaw f) f F A D K) (hn : 2 ≤ n) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin n => tailLaw f),
      pairMean (fun s t => ∫ x, K x s * K x t) X - ∫ x, cen (tailLaw f) K x ^ 2 =
        pairMean (gram volume (tailLaw f) K) X +
          2 * devMean (tailLaw f) (tr volume K (cen (tailLaw f) K)) X := by
  set P := tailLaw f
  set l := tr volume K (cen P K)
  set ω := ∫ x, cen P K x ^ 2
  have hl : ∫ t, l t ∂P = ω := by
    rw [hK.tr_mean hK.cen_memLp]; simp only [← sq]; rfl
  filter_upwards [KerData.sample_ae hK.col_ae] with X hX
  have e (i j : Fin n) : ∫ x, K x (X i) * K x (X j) =
      gram volume P K (X i) (X j) + l (X i) + l (X j) - ω := by
    have a1 := (hX i).1
    have a2 := (hX j).1
    have hc := hK.cen_memLp
    have j1 : Integrable fun x => K x (X i) * K x (X j) := a1.integrable_mul a2
    have j2 : Integrable fun x => K x (X i) * cen P K x := a1.integrable_mul hc
    have j3 : Integrable fun x => K x (X j) * cen P K x := a2.integrable_mul hc
    have j4 : Integrable fun x => cen P K x ^ 2 := hc.integrable_sq
    have : gram volume P K (X i) (X j) = (∫ x, K x (X i) * K x (X j)) - l (X i) - l (X j) + ω := by
      have e1 : gram volume P K (X i) (X j) = ∫ x, (K x (X i) * K x (X j) -
          K x (X i) * cen P K x - K x (X j) * cen P K x + cen P K x ^ 2) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [cenK]; ring
      have j5 : Integrable fun x => K x (X i) * K x (X j) - K x (X i) * cen P K x := j1.sub j2
      have j6 : Integrable fun x => K x (X i) * K x (X j) - K x (X i) * cen P K x -
        K x (X j) * cen P K x := j5.sub j3
      rw [e1, integral_add j6 j4, integral_sub j5 j3, integral_sub j1 j2]
      rfl
    linarith
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n:ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hc : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ω = ((n:ℝ) - 1) * (n * ω) := by
    have := sum_pairs_fst fun _ : Fin n => ω
    simpa using this
  rw [pairMean, pairMean, devMean, hl]
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_pairs_fst fun i => l (X i), sum_pairs_snd fun i => l (X i), hc]
  field_simp; ring

/-- **The error of the energy.** -/
theorem energy_error (hf : LineH1 f) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ p h : ℝ, 0 < h → h ≤ p →
    Integrable (fun X : Fin n → ℝ => (lineEnergy p h X - bandEnergy p h f) ^ 2)
      (sampleLaw n (tailLaw f)) ∧
    ∫ X, (lineEnergy p h X - bandEnergy p h f) ^ 2 ∂sampleLaw n (tailLaw f) ≤
      C * (1 / ((n:ℝ) ^ 2 * h ^ 5) + 1 / (n * h ^ 2)) := by
  have := hf.density.prob
  set P := tailLaw f
  set J := ∫ x, deriv f x ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hF : 0 ≤ supBound f := by
    have := (abs_nonneg _).trans ((slopePair hf).bound 0); exact this
  have hs := slopeConst_nonneg
  refine ⟨32 * supBound f * bandConst ^ 2 * (slopeConst + J) + 1, by positivity,
    fun n hn p h h0 hp => ?_⟩
  have p0 := h0.trans_le hp
  have hK := band_setup hf h0 hp
  set K : ℝ → ℝ → ℝ := fun x t => bandKernel p h (x - t)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hω : ∫ x, cen P K x ^ 2 = bandEnergy p h f := by
    unfold bandEnergy
    exact integral_congr_ae (ae_of_all _ fun x => congrArg (· ^ 2) (band_cen hf p0 h0 x))
  have hsplit := energy_split hK hn
  rw [hω] at hsplit
  have m1 : MemLp (tr volume K (cen P K)) 2 P := hK.toP (hK.tr_memLp hK.cen_meas hK.cen_memLp)
  have i1 := (KerData.pairMean_memLp (n := n) hK.gram_memLp).integrable_sq
  have i2 := devMean_sq_le (n := n) (by omega) m1
  have b1 := pairMean_sq_le' hn hK.gram_memLp hK.gram_zero
    (by simpa only [KerSetup.gram_comm] using hK.gram_zero)
  have b2 := hK.tr_sq hK.cen_meas hK.cen_memLp
  rw [hω] at b2
  have hA : 0 ≤ (bandConst / h) ^ 2 := sq_nonneg _
  have b3 : ∫ z, gram volume P K z.1 z.2 ^ 2 ∂(P.prod P) ≤
      supBound f * (bandConst / h) ^ 2 * (4 * slopeConst / h ^ 3) :=
    hK.gram_sq.trans (mul_le_mul_of_nonneg_left hK.colVar_le (by positivity))
  have b4 : ∫ t, tr volume K (cen P K) t ^ 2 ∂P ≤ supBound f * (bandConst / h) ^ 2 * (4 * J) :=
    b2.trans (mul_le_mul_of_nonneg_left (bandEnergy_le hf p0 h0) (by positivity))
  have hpt : ∀ᵐ X ∂sampleLaw n P, (lineEnergy p h X - bandEnergy p h f) ^ 2 =
      (pairMean (gram volume P K) X + 2 * devMean P (tr volume K (cen P K)) X) ^ 2 :=
    hsplit.mono fun X hX => by rw [← hX]; rfl
  have m2 : MemLp (fun X : Fin n → ℝ => pairMean (gram volume P K) X +
      2 * devMean P (tr volume K (cen P K)) X) 2 (sampleLaw n P) :=
    (KerData.pairMean_memLp (n := n) hK.gram_memLp).add ((KerData.devMean_memLp m1).const_mul 2)
  refine ⟨m2.integrable_sq.congr (hpt.mono fun X hX => hX.symm), ?_⟩
  rw [integral_congr_ae hpt]
  refine (integral_mono m2.integrable_sq ((i1.const_mul 2).add (i2.1.const_mul 8)) fun X => ?_).trans ?_
  · simp only [Pi.add_apply]
    nlinarith [sq_nonneg (pairMean (gram volume P K) X -
      2 * devMean P (tr volume K (cen P K)) X)]
  simp only [Pi.add_apply]
  have q := integral_add (i1.const_mul 2) (i2.1.const_mul 8)
  rw [integral_const_mul, integral_const_mul] at q
  refine q.trans_le ?_
  have c1 := b1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b3
    (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg (n:ℝ)))
  have c2 := i2.2.trans (div_le_div_of_nonneg_right b4 hn0.le)
  set a := supBound f * bandConst ^ 2
  have ha : 0 ≤ a := by positivity
  have e1 : 4 * (supBound f * (bandConst / h) ^ 2 * (4 * slopeConst / h ^ 3)) / (n:ℝ) ^ 2 =
      16 * a * slopeConst * (1 / ((n:ℝ) ^ 2 * h ^ 5)) := by simp only [a]; field_simp; ring
  have e2 : supBound f * (bandConst / h) ^ 2 * (4 * J) / n = 4 * a * J * (1 / (n * h ^ 2)) := by
    simp only [a]; field_simp
  rw [e1] at c1
  rw [e2] at c2
  have d1 : 0 ≤ 1 / ((n:ℝ) ^ 2 * h ^ 5) := by positivity
  have d2 : 0 ≤ 1 / ((n:ℝ) * h ^ 2) := by positivity
  have g1 : 32 * a * slopeConst * (1 / ((n:ℝ) ^ 2 * h ^ 5)) ≤
      (32 * a * (slopeConst + J) + 1) * (1 / ((n:ℝ) ^ 2 * h ^ 5)) := by
    refine mul_le_mul_of_nonneg_right ?_ d1; nlinarith [mul_nonneg ha hJ]
  have g2 : 32 * a * J * (1 / ((n:ℝ) * h ^ 2)) ≤
      (32 * a * (slopeConst + J) + 1) * (1 / ((n:ℝ) * h ^ 2)) := by
    refine mul_le_mul_of_nonneg_right ?_ d2; nlinarith [mul_nonneg ha hs]
  rw [show 32 * supBound f * bandConst ^ 2 = 32 * a by simp only [a]; ring, mul_add]
  linarith

/-! ### The noise of the pilot slope -/

theorem slope_noise (h : LineH1 f) (hn : 0 < n) (hb : 0 < b) :
    Integrable (fun X : Fin n → ℝ => ∫ x, (gaussSlope b X x - smoothed b (deriv f) x) ^ 2)
      (sampleLaw n (tailLaw f)) ∧
    ∫ X, (∫ x, (gaussSlope b X x - smoothed b (deriv f) x) ^ 2) ∂sampleLaw n (tailLaw f) ≤
      slopeConst / (n * b ^ 3) := by
  have := h.density.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by unfold sampleLaw; infer_instance
  set μ := sampleLaw n (tailLaw f)
  have hd := (smoothed_memLp hb (measurable_deriv f) (deriv_memLp h)).1
  have hdm := (smoothed_slope_cont h hb).measurable
  obtain ⟨M, hM⟩ := slopeKernel_bound hb
  have hj : Measurable fun p : (Fin n → ℝ) × ℝ =>
      (gaussSlope b p.1 p.2 - smoothed b (deriv f) p.2) ^ 2 :=
    ((gaussSlope_joint b).sub (hdm.comp measurable_snd)).pow_const 2
  have hind : iIndepFun (fun k (X : Fin n → ℝ) => X k) μ :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have hlaw (k : Fin n) : μ.map (fun X => X k) = tailLaw f :=
    (measurePreserving_eval (fun _ : Fin n => tailLaw f) k).map_eq
  have hc : 0 ≤ slopeConst / (n * b ^ 3) := div_nonneg slopeConst_nonneg (by positivity)
  have h1 : ∫⁻ X, ENNReal.ofReal (∫ x, (gaussSlope b X x - smoothed b (deriv f) x) ^ 2) ∂μ ≤
      ENNReal.ofReal (slopeConst / (n * b ^ 3)) := by
    have e1 (X : Fin n → ℝ) : ENNReal.ofReal (∫ x, (gaussSlope b X x - smoothed b (deriv f) x) ^ 2) =
        ∫⁻ x, ‖gaussSlope b X x - smoothed b (deriv f) x‖ₑ ^ 2 := by
      have hi : Integrable fun x => (gaussSlope b X x - smoothed b (deriv f) x) ^ 2 :=
        ((gaussSlope_memLp hb X).sub hd).integrable_sq
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
      simp_rw [enorm_sq]
    have hj' : Measurable fun p : (Fin n → ℝ) × ℝ =>
        ‖gaussSlope b p.1 p.2 - smoothed b (deriv f) p.2‖ₑ ^ 2 :=
      ((gaussSlope_joint b).sub (hdm.comp measurable_snd)).eNorm.pow_const 2
    simp_rw [e1]
    rw [lintegral_lintegral_swap hj'.aemeasurable]
    refine (lintegral_mono fun x => kernel_point h.density hn (slopeKernel_cont b) hM
      (fun k => measurable_pi_apply k) hind hlaw x (smoothed b (deriv f) x)).trans ?_
    simp_rw [smooth_slope h hb, smoothed, sub_self, eNorm_zero, zero_pow two_ne_zero, zero_add]
    rw [kernel_variance h.density (slopeKernel_cont b) hM (slopeKernel_sq_int hb),
      slopeKernel_sq hb, show slopeConst / b ^ 3 / n = slopeConst / (n * b ^ 3) by
        rw [div_div, mul_comm]]
  have h0 (X : Fin n → ℝ) : 0 ≤ ∫ x, (gaussSlope b X x - smoothed b (deriv f) x) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hm : AEStronglyMeasurable (fun X : Fin n → ℝ =>
      ∫ x, (gaussSlope b X x - smoothed b (deriv f) x) ^ 2) μ :=
    hj.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine ⟨⟨hm, hasFiniteIntegral_iff_ofReal (ae_of_all μ h0) |>.mpr
    (h1.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm]
  exact ENNReal.toReal_le_of_le_ofReal hc h1

end OracleCount.LineSlope
