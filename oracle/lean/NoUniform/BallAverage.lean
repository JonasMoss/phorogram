module

public import NoUniform.BallLaw
public import Uniform.Lower
import Mathlib.Tactic

/-! # One base density

For a base density with a linear piece of length 4r, every rule and every large n there is a
member of the family for which the excess of the risk is at least of order r times the oracle
risk. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open GeneralPilot

variable {M n : ℕ} {f₁ : ℝ → ℝ} {lo r k D b l y : ℝ}

/-- **Two more knots**, one on each side of the bumps. -/
theorem two_knots (F : Flat f₁ lo r b k) (X : Fin n → ℝ) {P : Bins} (hP : FreePartition P) :
    ∃ z₁ ∈ Icc lo (lo+r), ∃ z₂ ∈ Icc (lo+3*r) (lo+4*r), ∃ Q, Kept z₁ z₂ Q ∧
      ∀ f, Continuous f → ∀ S,
        (∀ p q, 0 ≤ p → p ≤ q → q ≤ 1 → massErr f X p q ^ 2 ≤ S) →
          lossOf f X Q ≤ lossOf f X P + 8/r*S := by
  have hr := F.r0
  have h0 := F.lo0
  have h1 := F.hi1
  obtain ⟨z₁, hz₁, P', a1, a2, -, a4⟩ :=
    add_knot X hP h0 (show lo < lo+r by linarith) (by linarith)
  obtain ⟨z₂, hz₂, Q, b1, b2, b3, b4⟩ :=
    add_knot X a1 (show 0 ≤ lo+3*r by linarith) (show lo+3*r < lo+4*r by linarith) h1
  refine ⟨z₁, hz₁, z₂, hz₂, Q, ⟨b1, b3 _ a2, b2⟩, fun f hf S hS => ?_⟩
  have c1 := a4 f hf S hS
  have c2 := b4 f hf S hS
  rw [show lo+r-lo = r by ring] at c1
  rw [show lo+4*r-(lo+3*r) = r by ring] at c2
  have e : 8/r*S = 4*S/r + 4*S/r := by ring
  linarith

/-- **The average over the signs.** g σ is a majorant of the loss of the partition B, which has a
knot on each side of the bumps. -/
theorem average_on (G : Fits M r (y^3) D b l) (F : Flat f₁ lo r b k) (hy : 32 ≤ y)
    (hD : 400*y+2 ≤ D) (hn : n*(b^2*l^3) = 1) (hn1 : 1 ≤ n) {H : Fin M → Set (Fin n → ℝ)}
    (hm : ∀ j, MeasurableSet (H j))
    (ht : ∀ᵐ X ∂sampleLaw f₁ n, ∀ j, X ∈ H j → TypicalOn f₁ lo r y D b l j X)
    (hp : ∀ j σ, σ j = true → 1/2 ≤ (sampleLaw (ball f₁ lo r (y^3) D b l σ) n).real (H j))
    {B : (Fin n → ℝ) → Bins}
    (hB : ∀ X, ∃ z₁ ∈ Icc lo (lo+r), ∃ z₂ ∈ Icc (lo+3*r) (lo+4*r), Kept z₁ z₂ (B X))
    {g : (Fin M → Bool) → (Fin n → ℝ) → ℝ}
    (hgi : ∀ σ, Integrable (g σ) (sampleLaw (ball f₁ lo r (y^3) D b l σ) n))
    (hg : ∀ σ, ∀ᵐ X ∂sampleLaw (ball f₁ lo r (y^3) D b l σ) n,
      lossOf (ball f₁ lo r (y^3) D b l σ) X (B X) ≤ g σ X) :
    y^6/5*(b^2*l^3)*(M*(2^M*(1/(4*(1+Real.exp (2*(96/5*(y^3)^2))))/2))) ≤
      ∑ σ, ((∫ X, g σ X ∂sampleLaw (ball f₁ lo r (y^3) D b l σ) n) -
        ∫ X, oracleLoss (ball f₁ lo r (y^3) D b l σ) X
          ∂sampleLaw (ball f₁ lo r (y^3) D b l σ) n) := by
  have hb := G.good.b0
  have hl := G.good.l0
  have hy0 : 0 < y := by linarith
  have hr := F.r0
  set c := y^6/5*(b^2*l^3) with hc
  have hc0 : 0 < c := by positivity
  set q := 1/(4*(1+Real.exp (2*(96/5*(y^3)^2))))
  let f (σ : Fin M → Bool) := ball f₁ lo r (y^3) D b l σ
  let w (σ : Fin M → Bool) (X : Fin n → ℝ) := wt f₁ lo r (y^3) D b l σ X
  let m (j : Fin M) (σ : Fin M → Bool) (X : Fin n → ℝ) := min (w σ X) (w (flip j σ) X)/2
  have hwi (σ) : Integrable (w σ) (sampleLaw f₁ n) := G.wt_int F σ
  have hmi (j σ) : Integrable (m j σ) (sampleLaw f₁ n) :=
    ((hwi σ).inf (hwi (flip j σ))).div_const 2
  have hLi (σ) : Integrable (oracleLoss (f σ)) (sampleLaw (f σ) n) := by
    obtain ⟨_, _, ho⟩ := oracle_risk (G.ball_h1 F σ).1
    exact (ho n hn1).1
  -- pointwise
  have h1 : ∀ᵐ X ∂sampleLaw f₁ n, c * ∑ j, (H j).indicator (fun X => ∑ σ, m j σ X) X ≤
      ∑ σ, w σ X * (g σ X - oracleLoss (f σ) X) := by
    filter_upwards [ht, ae_all_iff.mpr fun σ => (G.ae_law F σ).mp (hg σ)] with X hX hgX
    classical
    obtain ⟨z₁, hz₁, z₂, hz₂, hK⟩ := hB X
    have key := signs_average (ok := Kept z₁ z₂) (loss := fun P σ => lossOf (f σ) X P)
      (L := fun σ => oracleLoss (f σ) X) (w := fun σ => w σ X) (fun σ => (G.wt_pos F σ X).le)
      hc0.le (fun P hP σ => by
        rw [← hP.1.histLoss_cont X (ball_cont F σ)]; exact oracleLoss_le _ X hP.1)
      (Finset.univ.filter fun j => X ∈ H j) (fun P hP j hj => by
        have hj := hX j (Finset.mem_filter.mp hj).2
        have a1 := G.pt_le j
        have a2 := mul_le_mul_of_nonneg_right G.good.D5 hl.le
        have a3 := pt_nonneg G.good.D0 hl j
        obtain ⟨s, Q, hQ, h⟩ := repair_on hl hb hy0 F.lo0 F.hi1 hz₁.1
          (show z₁ ≤ lo+r+pt D l j by linarith [hz₁.2])
          (show lo+r+pt D l j + 5*l ≤ z₂ by linarith [hz₂.1]) hz₂.2 (k + b*(r+pt D l j)) X hP
        exact ⟨s, Q, hQ, fun σ hs => h _ (hs ▸ site_of_typical G F hy hD σ hj)⟩) (B X) hK
    rw [Finset.sum_filter] at key
    refine le_trans (le_of_eq ?_) (key.trans (Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hgX σ) _) (G.wt_pos F σ X).le))
    congr 1
  -- integrals
  have hwg (σ) : Integrable (fun X => w σ X * (g σ X - oracleLoss (f σ) X)) (sampleLaw f₁ n) :=
    (G.integrable_law F σ).mp ((hgi σ).sub (hLi σ))
  have hind (j) : Integrable ((H j).indicator fun X => ∑ σ, m j σ X) (sampleLaw f₁ n) :=
    (integrable_finsetSum _ fun σ _ => hmi j σ).indicator (hm j)
  have h2 := integral_mono_ae ((integrable_finsetSum _ fun j _ => hind j).const_mul c)
    (integrable_finsetSum _ fun σ _ => hwg σ) h1
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hind j,
    integral_finsetSum _ fun σ _ => hwg σ] at h2
  have h3 (j : Fin M) :
      2^M*(q/2) ≤ ∫ X, (H j).indicator (fun X => ∑ σ, m j σ X) X ∂sampleLaw f₁ n := by
    rw [integral_indicator (hm j), integral_finsetSum _ fun σ _ => (hmi j σ).integrableOn]
    have h4 (σ : Fin M → Bool) : q/2 ≤ ∫ X in H j, m j σ X ∂sampleLaw f₁ n := by
      simp only [m]
      rw [integral_div]
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      cases hs : σ j with
      | true => exact G.likely F hn σ j (hm j) (hp j σ hs)
      | false =>
        have := G.likely F hn (flip j σ) j (hm j) (hp j _ (by rw [flip_same, hs]; rfl))
        rw [flip_flip] at this
        refine this.trans_eq (integral_congr_ae (ae_of_all _ fun X => min_comm _ _))
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun σ _ => h4 σ)
    simp
  have h5 : c*(M*(2^M*(q/2))) ≤
      c*∑ j, ∫ X, (H j).indicator (fun X => ∑ σ, m j σ X) X ∂sampleLaw f₁ n := by
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      (Finset.sum_le_sum fun j _ => h3 j)) hc0.le
    simp
  refine h5.trans (h2.trans_eq (Finset.sum_congr rfl fun σ _ => ?_))
  rw [← G.integral_law F σ fun X => g σ X - oracleLoss (f σ) X]
  exact integral_sub (hgi σ) (hLi σ)

/-- The base density is above one somewhere. -/
theorem Flat.above (F : Flat f₁ lo r b k) (hb : 0 < b) : ∃ x ∈ Icc (0:ℝ) 1, 1 < f₁ x := by
  by_contra! h
  have hr := F.r0
  have h0 := F.lo0
  have h1 := F.hi1
  have e1 := F.lin lo ⟨le_rfl, by linarith⟩
  have e2 := F.lin (lo+4*r) ⟨by linarith, le_rfl⟩
  have h2 := h (lo+4*r) ⟨by linarith, h1⟩
  have h3 : 0 < b*(4*r) := by positivity
  have h4 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (a := 0)
    (b := 1) (f := f₁) (g := fun _ => (1:ℝ)) zero_lt_one F.dens.cont.continuousOn
    continuousOn_const (fun x hx => h x (Ioc_subset_Icc_self hx))
    ⟨lo, ⟨h0, by linarith⟩, by
      rw [show lo+4*r-lo = 4*r by ring] at e2
      rw [sub_self, mul_zero] at e1
      linarith⟩
  rw [F.h1.mass] at h4
  simp at h4

/-- An upper integral below a bound has an integrable majorant below it. -/
theorem majorant {P : Measure (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ} {t : ℝ}
    (h : ¬ ∀ G : (Fin n → ℝ) → ℝ≥0∞, Measurable G → (∀ᵐ X ∂P, ENNReal.ofReal (u X) ≤ G X) →
      ENNReal.ofReal t ≤ ∫⁻ X, G X ∂P) :
    ∃ g : (Fin n → ℝ) → ℝ, Integrable g P ∧ (∀ᵐ X ∂P, u X ≤ g X) ∧ ∫ X, g X ∂P < t := by
  push Not at h
  obtain ⟨g, hgm, hgle, hlt⟩ := h
  have hfin := (hlt.trans ENNReal.ofReal_lt_top).ne
  have hae := ae_lt_top hgm hfin
  refine ⟨fun X => (g X).toReal, integrable_toReal_of_lintegral_ne_top hgm.aemeasurable hfin,
    ?_, ?_⟩
  · filter_upwards [hae, hgle] with X h1 h2
    exact (ENNReal.ofReal_le_iff_le_toReal h1.ne).mp h2
  · rw [integral_toReal hgm.aemeasurable hae]
    exact ENNReal.toReal_lt_of_lt_ofReal hlt

/-- The oracle risk of a member. -/
theorem Fits.oracle (G : Fits M r (y^3) D b l) (F : Flat f₁ lo r b k) (hb1 : b ≤ 1)
    (hn : n*(b^2*l^3) = 1) (hn1 : 1 ≤ n) (σ : Fin M → Bool) :
    ∫ X, oracleLoss (ball f₁ lo r (y^3) D b l σ) X ∂sampleLaw (ball f₁ lo r (y^3) D b l σ) n ≤
      4*((∫ x in (0:ℝ)..1, deriv f₁ x ^ 2) + 1)/b^2/(n*l) := by
  have hl := G.good.l0
  have hb := G.good.b0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  have hE : 0 ≤ ∫ x in (0:ℝ)..1, deriv f₁ x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set E := ∫ x in (0:ℝ)..1, deriv f₁ x ^ 2
  obtain ⟨h1, h2⟩ := G.ball_h1 F σ
  have h3 : ∫ x in (0:ℝ)..1, (Ioc (0:ℝ) 1).indicator (deriv (ball f₁ lo r (y^3) D b l σ)) x ^ 2 ≤
      2*E + 2 := by
    refine le_trans (le_of_eq ?_) h2
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by simp only [indicator_of_mem hx]
  refine (oracle_width h1 (G.dens F σ) h3 hl G.good.l1 hn1).trans ?_
  have e : l^2*(2*E+2) = (2*E+2)/b^2/(n*l) := by
    rw [eq_div_iff (by positivity), eq_div_iff (by positivity)]
    linear_combination (2*E+2)*hn
  rw [e, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_add' _ _ _ (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := pow_le_one₀ hb.le hb1 (n := 2)
  linarith

/-- **One base density.** There are absolute constants b and c. For a density f₁ that is linear
with slope b on an interval of length 4r, a small change φ of f₁ on this interval gives a density
at which the excess of the rule is at least of order r. -/
theorem flat_bad : ∃ b c : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < c ∧ ∀ (f₁ : ℝ → ℝ) (lo r k : ℝ),
    Flat f₁ lo r b k → ∃ N : ℕ, ∀ n ≥ N, ∀ B : (Fin n → ℝ) → Bins,
      (∀ X, FreePartition (B X)) → ∃ φ : ℝ → ℝ, LipschitzWith 1 φ ∧ (∀ t, |φ t| ≤ 1) ∧
        (∀ t, t ≤ lo ∨ lo+4*r ≤ t → φ t = 0) ∧ H1Density (fun x => f₁ x + φ x) ∧
        Integrable (oracleLoss fun x => f₁ x + φ x) (sampleLaw (fun x => f₁ x + φ x) n) ∧
        0 < ∫ X, oracleLoss (fun x => f₁ x + φ x) X ∂sampleLaw (fun x => f₁ x + φ x) n ∧
        ∀ G : (Fin n → ℝ) → ℝ≥0∞, Measurable G →
          (∀ᵐ X ∂sampleLaw (fun x => f₁ x + φ x) n,
            ENNReal.ofReal (histLoss (fun x => f₁ x + φ x) X (B X)) ≤ G X) →
          ENNReal.ofReal ((1 + c*r/((∫ x in (0:ℝ)..1, deriv f₁ x ^ 2) + 1)) *
              ∫ X, oracleLoss (fun x => f₁ x + φ x) X ∂sampleLaw (fun x => f₁ x + φ x) n) ≤
            ∫⁻ X, G X ∂sampleLaw (fun x => f₁ x + φ x) n := by
  obtain ⟨y, hy, tube⟩ := exists_tube_on
  obtain ⟨C, hC, herr⟩ := sup_err
  have hy0 : 0 < y := by linarith
  let D := 400*y+5
  have hD : 0 < D := by positivity
  let b := 1/(1+24*y^3)
  have hb : 0 < b := by positivity
  have hbK : b*(1+24*y^3) = 1 := by simp only [b]; field_simp
  have hb1 : b ≤ 1 := (le_mul_of_one_le_right hb.le (by linarith [pow_pos hy0 3])).trans_eq hbK
  let q := 1/(4*(1+Real.exp (2*(96/5*(y^3)^2))))
  have hq : 0 < q := by positivity
  let c := y^6*q*b^2/(80*D)
  have hc : 0 < c := by positivity
  refine ⟨b, c, hb, hb1, hc, fun f₁ lo r k F => ?_⟩
  have hr := F.r0
  have hE : 0 ≤ ∫ x in (0:ℝ)..1, deriv f₁ x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set E := ∫ x in (0:ℝ)..1, deriv f₁ x ^ 2
  obtain ⟨x₁, hx₁, hf₁⟩ := F.above hb
  set η := (f₁ x₁ - 1)/2 with hη
  have hη0 : 0 < η := by linarith
  obtain ⟨c', hc', N₀, hlow⟩ := Uniform.oracle_lower (2*E+2) hη0
  let δ := min (min 1 (r/D)) (min η (y^6*q*r^2/(160*D*C)))
  have hδ : 0 < δ := by positivity
  refine ⟨max (max N₀ 2) ⌈1/(b^2*δ^3)⌉₊, fun n hn B hB => ?_⟩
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
  clear_value l
  obtain ⟨⟨hl1, hlD⟩, hlη, hlC⟩ : (l ≤ 1 ∧ l ≤ r/D) ∧ l ≤ η ∧
      l ≤ y^6*q*r^2/(160*D*C) := by
    simpa only [δ, le_min_iff] using hlδ
  have hDl0 : 0 < D*l := by positivity
  have hDl : D*l ≤ r := by rwa [le_div_iff₀ hD, mul_comm] at hlD
  let M := ⌊2*r/(D*l)⌋₊
  have hM1 : (M:ℝ)*(D*l) ≤ 2*r := by
    rw [← le_div_iff₀ hDl0]; exact Nat.floor_le (by positivity)
  have hM2 : r/(D*l) ≤ M := by
    have h1 : 1 ≤ r/(D*l) := (one_le_div hDl0).mpr hDl
    have h2 : 2*r/(D*l) < M + 1 := Nat.lt_floor_add_one _
    rw [mul_div_assoc] at h2
    linarith
  have G : Fits M r (y^3) D b l := by
    refine ⟨⟨one_le_pow₀ (by linarith), by simp only [D]; linarith, hb, hbK.le, hl, hl1, ?_⟩, hM1⟩
    linarith [F.r1]
  let f (σ : Fin M → Bool) := ball f₁ lo r (y^3) D b l σ
  have hint (σ) : Integrable (oracleLoss (f σ)) (sampleLaw (f σ) n) := by
    obtain ⟨_, _, ho⟩ := oracle_risk (G.ball_h1 F σ).1
    exact (ho n (by omega)).1
  by_contra hno
  -- a bad majorant for each member
  have bad (σ) : ∃ g : (Fin n → ℝ) → ℝ, Integrable g (sampleLaw (f σ) n) ∧
      (∀ᵐ X ∂sampleLaw (f σ) n, histLoss (f σ) X (B X) ≤ g X) ∧
      ∫ X, g X ∂sampleLaw (f σ) n <
        (1 + c*r/(E+1))*∫ X, oracleLoss (f σ) X ∂sampleLaw (f σ) n := by
    refine majorant fun h => hno ⟨bumps (lo+r) (y^3) D b l σ, G.bumps_lip _ σ,
      fun t => (G.bumps_abs _ σ t).trans (by linarith), fun t ht => G.bumps_out σ ?_,
      (G.ball_h1 F σ).1, hint σ, ?_, h⟩
    · rcases ht with ht | ht
      · left; linarith
      · right; linarith
    · refine lt_of_lt_of_le (by positivity) (hlow n hnN (f σ) (G.ball_h1 F σ).1
        (G.ball_h1 F σ).2 ⟨x₁, hx₁, ?_⟩)
      have := abs_le.mp (G.bumps_abs (lo+r) σ x₁)
      change 1 + η ≤ f₁ x₁ + bumps (lo+r) (y^3) D b l σ x₁
      linarith
  choose g hgi hgle hglt using bad
  -- two more knots
  choose z₁ hz₁ z₂ hz₂ B' hB' hB'l using fun X => two_knots F X (hB X)
  choose S hS1 hS2 hS3 using fun σ => herr (f σ) _ (G.dens F σ) n hn2
  -- the events
  have hpt (j : Fin M) : lo+r+pt D l j ∈ Icc lo (lo+4*r) := by
    have a1 := G.pt_le j
    have a2 := pt_nonneg G.good.D0 hl j
    exact ⟨by linarith, by linarith⟩
  choose T hT1 hT2 hT3 using fun (σ : Fin M → Bool) (j : Fin M) =>
    tube b l hb hb1 hl hl1 n hn2 hnl (f σ) _ (G.dens F σ) lo (lo+4*r) F.lo0 F.hi1
      (by linarith [F.r1]) (fun x hx => (G.ball_mem F σ hx).2) _ (hpt j)
  have hDy : 400*y+2 ≤ D := by simp only [D]; linarith
  have havg := average_on G F hy hDy hnl (by omega) (H := fun j => ⋃ σ, ⋃ (_ : σ j = true), T σ j)
    (fun j => MeasurableSet.iUnion fun σ => MeasurableSet.iUnion fun _ => hT1 σ j)
    (by
      rw [ae_all_iff]; intro j
      have h1 := ae_all_iff.mpr fun σ => (G.ae_law F σ).mp (hT3 σ j)
      filter_upwards [h1] with X hX hmem
      simp only [mem_iUnion] at hmem
      obtain ⟨σ, hσ, hmem⟩ := hmem
      exact typical_on G F hy hDy hσ (hX σ hmem))
    (fun j σ hσ => by
      have := (G.dens F σ).prob
      exact (hT2 σ j).trans (measureReal_mono (subset_iUnion₂_of_subset σ hσ subset_rfl)
        (measure_ne_top _ _)))
    (B := B') (fun X => ⟨_, hz₁ X, _, hz₂ X, hB' X⟩) (g := fun σ X => g σ X + 8/r*S σ X)
    (fun σ => (hgi σ).add ((hS1 σ).const_mul _)) (fun σ => by
      filter_upwards [hgle σ, hS3 σ] with X h1 h2
      rw [(hB X).histLoss_cont X (ball_cont F σ)] at h1
      exact (hB'l X _ (ball_cont F σ) _ h2).trans (add_le_add h1 le_rfl))
  set K₀ := 4*(E+1)/b^2
  have hsum : ∑ σ, ((∫ X, (g σ X + 8/r*S σ X) ∂sampleLaw (f σ) n) -
      ∫ X, oracleLoss (f σ) X ∂sampleLaw (f σ) n) < 2^M*(c*r/(E+1)*(K₀/(n*l)) + 8/r*(C/n)) := by
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ =>
      (show _ < c*r/(E+1)*(K₀/(n*l)) + 8/r*(C/n) from ?_)).trans_eq (by simp; ring)
    have h1 := hglt σ
    have h2 := mul_le_mul_of_nonneg_left (G.oracle F hb1 hnl (by omega) σ)
      (show 0 ≤ c*r/(E+1) by positivity)
    have h3 := mul_le_mul_of_nonneg_left (hS2 σ) (show 0 ≤ 8/r by positivity)
    rw [integral_add (hgi σ) ((hS1 σ).const_mul _), integral_const_mul]
    change c*r/(E+1)*(∫ X, oracleLoss (f σ) X ∂sampleLaw (f σ) n) ≤ c*r/(E+1)*(K₀/(n*l)) at h2
    linarith
  have h1 := havg.trans_lt hsum
  have e1 : b^2*l^3 = 1/n := by rw [eq_div_iff hn0.ne']; linarith
  have e2 : c*r/(E+1)*(K₀/(n*l)) + 8/r*(C/n) = 1/n*(y^6*q*r/(20*D*l) + 8*C/r) := by
    simp only [c, K₀]; field_simp; ring
  have e3 : y^6/5*(b^2*l^3)*(M*(2^M*(q/2))) = 2^M*(1/n*(y^6*q/10*M)) := by
    rw [e1]; ring
  change y^6/5*(b^2*l^3)*(M*(2^M*(q/2))) < _ at h1
  rw [e2, e3] at h1
  have h2 := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h1 (by positivity)) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hM2 (show 0 ≤ y^6*q/10 by positivity)
  have h4 : 8*C/r ≤ y^6*q*r/(20*D*l) := by
    rw [le_div_iff₀ (by positivity)] at hlC
    rw [div_le_div_iff₀ hr (by positivity)]
    linarith
  have e4 : y^6*q/10*(r/(D*l)) = y^6*q*r/(20*D*l) + y^6*q*r/(20*D*l) := by field_simp; norm_num
  linarith

end OracleCount.NoUniform
