module

public import NoUniform.Event
public import Uniform.Lower
import Mathlib.Tactic

/-! # No rule is uniformly sharp over Lipschitz densities

For every L > 0, every rule and every large n there is a density with Lipschitz constant L on [0,1]
that is not close to the uniform density, and for which the risk of the rule exceeds the oracle risk
by a fixed factor. The factor does not depend on L. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open GeneralPilot

variable {M n : ℕ} {D b l y : ℝ}

attribute [local instance] unitVol_isProb

/-- **The average over the signs.** g σ is a majorant of the loss of the rule B. -/
theorem average (G : Good M (y^3) D b l) (hy : 32 ≤ y) (hD : 400*y+2 ≤ D)
    (hn : n*(b^2*l^3) = 1) (hn1 : 1 ≤ n) {H : Fin M → Set (Fin n → ℝ)}
    (hm : ∀ j, MeasurableSet (H j))
    (ht : ∀ᵐ X ∂refLaw n, ∀ j, X ∈ H j → Typical y D b l j X)
    (hp : ∀ j σ, σ j = true → 1/2 ≤ (sampleLaw (fam (y^3) D b l σ) n).real (H j))
    {B : (Fin n → ℝ) → Bins} (hB : ∀ X, FreePartition (B X))
    {g : (Fin M → Bool) → (Fin n → ℝ) → ℝ}
    (hgi : ∀ σ, Integrable (g σ) (sampleLaw (fam (y^3) D b l σ) n))
    (hg : ∀ σ, ∀ᵐ X ∂sampleLaw (fam (y^3) D b l σ) n,
      histLoss (fam (y^3) D b l σ) X (B X) ≤ g σ X) :
    y^6/5*(b^2*l^3)*(M*(2^M*(1/(4*(1+Real.exp (2*(48/5*(y^3)^2))))/2))) ≤
      ∑ σ, ((∫ X, g σ X ∂sampleLaw (fam (y^3) D b l σ) n) -
        ∫ X, oracleLoss (fam (y^3) D b l σ) X ∂sampleLaw (fam (y^3) D b l σ) n) := by
  have hb := G.b0
  have hl := G.l0
  have hy0 : 0 < y := by linarith
  set c := y^6/5*(b^2*l^3) with hc
  have hc0 : 0 < c := by positivity
  set q := 1/(4*(1+Real.exp (2*(48/5*(y^3)^2))))
  let F (σ : Fin M → Bool) := fam (y^3) D b l σ
  let w (σ : Fin M → Bool) (X : Fin n → ℝ) := weight (y^3) D b l σ X
  let m (j : Fin M) (σ : Fin M → Bool) (X : Fin n → ℝ) := min (w σ X) (w (flip j σ) X)/2
  have hwi (σ) : Integrable (w σ) (refLaw n) := weight_int G σ
  have hmi (j σ) : Integrable (m j σ) (refLaw n) := ((hwi σ).inf (hwi (flip j σ))).div_const 2
  have hLi (σ) : Integrable (oracleLoss (F σ)) (sampleLaw (F σ) n) := by
    obtain ⟨_, _, ho⟩ := oracle_risk (G.fam_h1 σ)
    exact (ho n hn1).1
  -- pointwise
  have h1 : ∀ᵐ X ∂refLaw n, c * ∑ j, (H j).indicator (fun X => ∑ σ, m j σ X) X ≤
      ∑ σ, w σ X * (g σ X - oracleLoss (F σ) X) := by
    filter_upwards [ht, ae_all_iff.mpr fun σ => (ae_law G σ).mp (hg σ)] with X hX hgX
    classical
    have key := signs_average (ok := FreePartition) (loss := fun P σ => lossOf (F σ) X P)
      (L := fun σ => oracleLoss (F σ) X) (w := fun σ => w σ X) (fun σ => (weight_pos G σ X).le)
      hc0.le (fun P hP σ => by
        rw [← hP.histLoss_cont X (fam_cont σ)]; exact oracleLoss_le _ X hP)
      (Finset.univ.filter fun j => X ∈ H j) (fun P hP j hj => by
        have hj := hX j (Finset.mem_filter.mp hj).2
        have hx1 : pt D l j + 5*l ≤ 1 := by
          have := G.pt_le j
          have := mul_le_mul_of_nonneg_right G.D5 hl.le
          linarith
        obtain ⟨s, Q, hQ, h⟩ := repair hl hb hy0 (pt_nonneg G.D0 hl j) hx1
          (1 + b*(pt D l j - 1/2)) X hP
        exact ⟨s, Q, hQ, fun σ hs => h _ (hs ▸ window_of_typical G hy hD σ hj)⟩) (B X) (hB X)
    rw [Finset.sum_filter] at key
    refine le_trans (le_of_eq ?_) (key.trans (Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (weight_pos G σ X).le))
    · congr 1
    · have := hgX σ
      rwa [(hB X).histLoss_cont X (fam_cont σ)] at this
  -- integrals
  have hwg (σ) : Integrable (fun X => w σ X * (g σ X - oracleLoss (F σ) X)) (refLaw n) :=
    (integrable_law G σ).mp ((hgi σ).sub (hLi σ))
  have hind (j) : Integrable ((H j).indicator fun X => ∑ σ, m j σ X) (refLaw n) :=
    (integrable_finsetSum _ fun σ _ => hmi j σ).indicator (hm j)
  have h2 := integral_mono_ae ((integrable_finsetSum _ fun j _ => hind j).const_mul c)
    (integrable_finsetSum _ fun σ _ => hwg σ) h1
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hind j,
    integral_finsetSum _ fun σ _ => hwg σ] at h2
  have h3 (j : Fin M) : 2^M*(q/2) ≤ ∫ X, (H j).indicator (fun X => ∑ σ, m j σ X) X ∂refLaw n := by
    rw [integral_indicator (hm j), integral_finsetSum _ fun σ _ => (hmi j σ).integrableOn]
    have h4 (σ : Fin M → Bool) : q/2 ≤ ∫ X in H j, m j σ X ∂refLaw n := by
      simp only [m]
      rw [integral_div]
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      cases hs : σ j with
      | true => exact likely G hn σ j (hm j) (hp j σ hs)
      | false =>
        have := likely G hn (flip j σ) j (hm j) (hp j _ (by rw [flip_same, hs]; rfl))
        rw [flip_flip] at this
        refine this.trans_eq (integral_congr_ae (ae_of_all _ fun X => min_comm _ _))
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun σ _ => h4 σ)
    simp
  have h5 : c*(M*(2^M*(q/2))) ≤
      c*∑ j, ∫ X, (H j).indicator (fun X => ∑ σ, m j σ X) X ∂refLaw n := by
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      (Finset.sum_le_sum fun j _ => h3 j)) hc0.le
    simp
  refine h5.trans (h2.trans_eq (Finset.sum_congr rfl fun σ _ => ?_))
  rw [← integral_law G σ fun X => g σ X - oracleLoss (F σ) X]
  exact integral_sub (hgi σ) (hLi σ)

/-- **No rule is uniformly sharp over the densities with Lipschitz constant L.** There is an
absolute constant c > 0. For every L > 0 there is η > 0 such that for all large n and every rule B
some density f with Lipschitz constant L on [0,1], with f ≥ 1/2 on [0,1] and with a value of at
least 1+η makes the risk of B at least 1+c times the oracle risk. The oracle risk is finite and
positive, and the threshold for n does not depend on the rule. The rule is any function of the
sample. As its loss need not be measurable, the risk is the upper integral: the bound holds for
every measurable majorant G of the loss. -/
theorem no_uniform_lipschitz : ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 0 < L → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ B : (Fin n → ℝ) → Bins, (∀ X, FreePartition (B X)) → ∃ f : ℝ → ℝ, H1Density f ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, |f x - f z| ≤ L*|x - z|) ∧
      (∀ x ∈ Icc (0:ℝ) 1, 1/2 ≤ f x) ∧ (∃ x ∈ Icc (0:ℝ) 1, 1 + η ≤ f x) ∧
      Integrable (oracleLoss f) (sampleLaw f n) ∧ 0 < ∫ X, oracleLoss f X ∂sampleLaw f n ∧
      ∀ G : (Fin n → ℝ) → ℝ≥0∞, Measurable G →
        (∀ᵐ X ∂sampleLaw f n, ENNReal.ofReal (histLoss f X (B X)) ≤ G X) →
        ENNReal.ofReal ((1+c) * ∫ X, oracleLoss f X ∂sampleLaw f n) ≤
          ∫⁻ X, G X ∂sampleLaw f n := by
  obtain ⟨y, hy, l₀, hl₀, -, tube⟩ := exists_tube
  have hy0 : 0 < y := by linarith
  let D := 400*y+5
  have hD : 0 < D := by positivity
  let K := 1+24*y^3
  have hK1 : 1 ≤ K := by simp only [K]; linarith [pow_pos hy0 3]
  have hK : 0 < K := by linarith
  let q := 1/(4*(1+Real.exp (2*(48/5*(y^3)^2))))
  have hq : 0 < q := by positivity
  let K₀ := K^2+2
  have hK₀ : 0 < K₀ := by positivity
  let c := y^6*q/(40*D*K₀)
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun L hL => ?_⟩
  let b := min L 1/K
  have hb : 0 < b := div_pos (lt_min hL one_pos) hK
  have hbK : b*K = min L 1 := div_mul_cancel₀ _ hK.ne'
  have hb1 : b ≤ 1 := (le_mul_of_one_le_right hb.le hK1).trans (hbK.trans_le (min_le_right _ _))
  obtain ⟨c', hc', N₀, hlow⟩ := Uniform.oracle_lower 1 (half_pos hb)
  let δ := min l₀ (1/D)
  have hδ : 0 < δ := lt_min hl₀ (by positivity)
  refine ⟨b/2, half_pos hb, max (max N₀ 2) ⌈1/(b^2*δ^3)⌉₊, fun n hn B hB => ?_⟩
  have hnN : N₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : 2 ≤ n := (le_max_right N₀ 2).trans ((le_max_left _ _).trans hn)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnδ : 1/(b^2*δ^3) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  let l := ((n*b^2)⁻¹:ℝ)^(1/3:ℝ)
  have hl : 0 < l := by positivity
  have hl3 : l^3 = (n*b^2)⁻¹ := by
    simp only [l]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hnl : n*(b^2*l^3) = 1 := by rw [hl3]; field_simp
  have hlδ : l ≤ δ := by
    refine (pow_le_pow_iff_left₀ hl.le hδ.le (by norm_num : 3 ≠ 0)).mp ?_
    rw [hl3, inv_le_comm₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hnδ
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; linarith
  have hDl : D*l ≤ 1 := by
    have := hlδ.trans (min_le_right _ _)
    rwa [le_div_iff₀ hD, mul_comm] at this
  have hDl0 : 0 < D*l := by positivity
  let M := ⌊1/(D*l)⌋₊
  have hM1 : (M:ℝ) ≤ 1/(D*l) := Nat.floor_le (by positivity)
  have hM2 : 1/2 ≤ M*(D*l) := by
    have h1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hDl0).mpr hDl)
    have h1' : (1:ℝ) ≤ M := by exact_mod_cast h1
    have h2 : 1/(D*l) < M + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hDl0] at h2
    have := mul_le_mul_of_nonneg_right h1' hDl0.le
    linarith
  have G : Good M (y^3) D b l := by
    refine ⟨one_le_pow₀ (by linarith), by simp only [D]; linarith, hb,
      hbK.trans_le (min_le_right _ _), hl, ?_, by rwa [le_div_iff₀ hDl0] at hM1⟩
    have : 1 ≤ D := by simp only [D]; linarith
    exact (le_mul_of_one_le_left hl.le this).trans hDl
  let F (σ : Fin M → Bool) := fam (y^3) D b l σ
  have hint (σ) : Integrable (oracleLoss (F σ)) (sampleLaw (F σ) n) := by
    obtain ⟨_, _, ho⟩ := oracle_risk (G.fam_h1 σ)
    exact (ho n (by omega)).1
  have hone (σ) : ∃ x ∈ Icc (0:ℝ) 1, 1 + b/2 ≤ F σ x :=
    ⟨1, right_mem_Icc.mpr zero_le_one, (G.fam_one σ).ge⟩
  by_contra hno
  -- a bad majorant for each member
  have bad (σ) : ∃ g : (Fin n → ℝ) → ℝ, Integrable g (sampleLaw (F σ) n) ∧
      (∀ᵐ X ∂sampleLaw (F σ) n, histLoss (F σ) X (B X) ≤ g X) ∧
      ∫ X, g X ∂sampleLaw (F σ) n < (1+c)*∫ X, oracleLoss (F σ) X ∂sampleLaw (F σ) n := by
    by_contra hg
    refine hno ⟨F σ, G.fam_h1 σ, fun x _ z _ => (G.fam_lip σ x z).trans ?_,
      fun x _ => (G.fam_mem σ x).1, hone σ, hint σ, ?_, fun g hgm hgle => ?_⟩
    · exact mul_le_mul_of_nonneg_right (hbK.trans_le (min_le_left _ _)) (abs_nonneg _)
    · refine lt_of_lt_of_le (by positivity) (hlow n hnN (F σ) (G.fam_h1 σ) ?_ (hone σ))
      refine le_trans (le_of_eq ?_) ((G.energy σ).trans ?_)
      · rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        simp only [famDeriv, indicator_of_mem hx, F]
      · exact pow_le_one₀ (by positivity) G.b1
    · by_contra hlt
      rw [not_le] at hlt
      have hfin := (hlt.trans ENNReal.ofReal_lt_top).ne
      have hae := ae_lt_top hgm hfin
      refine hg ⟨fun X => (g X).toReal, integrable_toReal_of_lintegral_ne_top hgm.aemeasurable hfin,
        ?_, ?_⟩
      · filter_upwards [hae, hgle] with X h1 h2
        exact (ENNReal.ofReal_le_iff_le_toReal h1.ne).mp h2
      · rw [integral_toReal hgm.aemeasurable hae]
        exact ENNReal.toReal_lt_of_lt_ofReal hlt
  choose g hgi hgle hglt using bad
  -- the events
  have hpt (j : Fin M) : pt D l j ∈ Icc (0:ℝ) 1 :=
    ⟨pt_nonneg G.D0 hl j, by linarith [G.pt_le j]⟩
  choose T hT1 hT2 hT3 using fun (σ : Fin M → Bool) (j : Fin M) =>
    tube y b l le_rfl hb hb1 hl (hlδ.trans (min_le_left _ _)) n hn2 hnl (F σ) _ (G.dens σ)
      (fun x => (G.fam_mem σ x).2) (pt D l j) (hpt j)
  have hDy : 400*y+2 ≤ D := by simp only [D]; linarith
  have havg := average G hy hDy hnl (by omega) (H := fun j => ⋃ σ, ⋃ (_ : σ j = true), T σ j)
    (fun j => MeasurableSet.iUnion fun σ => MeasurableSet.iUnion fun _ => hT1 σ j)
    (by
      rw [ae_all_iff]; intro j
      have h1 : ∀ᵐ X ∂refLaw n, ∀ σ, X ∈ T σ j → ∀ t ∈ Icc (0:ℝ) 1,
          |cdfErr (F σ) X t - cdfErr (F σ) X (pt D l j)| ≤
            b*l^2*((y^3 + y^2*(|t - pt D l j|/l))/400) :=
        ae_all_iff.mpr fun σ => (ae_law G σ).mp (hT3 σ j)
      filter_upwards [h1] with X hX hmem
      simp only [mem_iUnion] at hmem
      obtain ⟨σ, hσ, hmem⟩ := hmem
      exact typical_of_tube G hy hDy hσ (hX σ hmem))
    (fun j σ hσ => by
      have := (G.dens σ).prob
      exact (hT2 σ j).trans (measureReal_mono (subset_iUnion₂_of_subset σ hσ subset_rfl)
        (measure_ne_top _ _)))
    hB hgi hgle
  have hsum : ∑ σ, ((∫ X, g σ X ∂sampleLaw (F σ) n) -
      ∫ X, oracleLoss (F σ) X ∂sampleLaw (F σ) n) < 2^M*(c*(K₀/(n*l))) := by
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ =>
      (show _ < c*(K₀/(n*l)) from ?_)).trans_eq (by simp)
    have h1 := hglt σ
    have h2 := mul_le_mul_of_nonneg_left (oracle_fam G hnl (by omega) σ) hc.le
    change c*(∫ X, oracleLoss (F σ) X ∂sampleLaw (F σ) n) ≤ c*(K₀/(n*l)) at h2
    linarith
  have h1 := havg.trans_lt hsum
  have e1 : b^2*l^3 = 1/n := by rw [eq_div_iff hn0.ne']; linarith
  have e2 : c*(K₀/(n*l)) = y^6*q/(40*n)*(1/(D*l)) := by simp only [c]; field_simp
  have e3 : y^6/5*(b^2*l^3)*(M*(2^M*(q/2))) = 2^M*(y^6*q/(40*n)*(4*M)) := by
    rw [e1]; field_simp; ring
  change y^6/5*(b^2*l^3)*(M*(2^M*(q/2))) < _ at h1
  rw [e2, e3] at h1
  have h2 := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h1 (by positivity)) (by positivity)
  rw [lt_div_iff₀ hDl0] at h2
  linarith

/-- The same with the mean loss itself. If the loss of the rule is a.e. measurable, then its mean,
finite or not, is at least 1+c times the oracle risk. If the loss is integrable, then this holds for
the usual integrals. -/
theorem no_uniform_mean : ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 0 < L → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ B : (Fin n → ℝ) → Bins, (∀ X, FreePartition (B X)) → ∃ f : ℝ → ℝ, H1Density f ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, |f x - f z| ≤ L*|x - z|) ∧
      (∀ x ∈ Icc (0:ℝ) 1, 1/2 ≤ f x) ∧ (∃ x ∈ Icc (0:ℝ) 1, 1 + η ≤ f x) ∧
      Integrable (oracleLoss f) (sampleLaw f n) ∧ 0 < ∫ X, oracleLoss f X ∂sampleLaw f n ∧
      (AEMeasurable (fun X => histLoss f X (B X)) (sampleLaw f n) →
        ENNReal.ofReal ((1+c) * ∫ X, oracleLoss f X ∂sampleLaw f n) ≤
          ∫⁻ X, ENNReal.ofReal (histLoss f X (B X)) ∂sampleLaw f n) ∧
      (Integrable (fun X => histLoss f X (B X)) (sampleLaw f n) →
        (1+c) * ∫ X, oracleLoss f X ∂sampleLaw f n ≤
          ∫ X, histLoss f X (B X) ∂sampleLaw f n) := by
  obtain ⟨c, hc, h⟩ := no_uniform_lipschitz
  refine ⟨c, hc, fun L hL => ?_⟩
  obtain ⟨η, hη, N, h⟩ := h L hL
  refine ⟨η, hη, N, fun n hn B hB => ?_⟩
  obtain ⟨f, h1, h2, h3, h4, h5, h6, h7⟩ := h n hn B hB
  have key (hm : AEMeasurable (fun X => histLoss f X (B X)) (sampleLaw f n)) :
      ENNReal.ofReal ((1+c) * ∫ X, oracleLoss f X ∂sampleLaw f n) ≤
        ∫⁻ X, ENNReal.ofReal (histLoss f X (B X)) ∂sampleLaw f n := by
    rw [lintegral_congr_ae hm.ennreal_ofReal.ae_eq_mk]
    exact h7 _ hm.ennreal_ofReal.measurable_mk hm.ennreal_ofReal.ae_eq_mk.le
  refine ⟨f, h1, h2, h3, h4, h5, h6, key, fun hi => ?_⟩
  have h8 := key hi.aemeasurable
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun X => histLoss_nonneg f X _)] at h8
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun X => histLoss_nonneg f X _)).mp h8

end OracleCount.NoUniform
