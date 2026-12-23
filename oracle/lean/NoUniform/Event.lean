module

public import NoUniform.Family
public import NoUniform.Tube
public import NoUniform.Repair
public import NoUniform.Ratio
public import NoUniform.Signs
public import GeneralPilot.Compact
public import GeneralPilot.Loss
import Mathlib.Tactic

/-! # The event around a bump

An event that does not depend on the signs: the count errors around the point j are typical for the
sign +. On this event the sample has a window at j for each member of the family. For a member with
the sign + the event has probability at least 1/2, and so it has common mass for the two signs. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open GeneralPilot

variable {M n : ℕ} {D b l y t : ℝ} {σ : Fin M → Bool} {j : Fin M}

/-- The count errors around the point j are typical for the sign +. -/
def Typical (y D b l : ℝ) (j : Fin M) (X : Fin n → ℝ) : Prop := ∀ t ∈ Icc (0:ℝ) 1,
  |cdfErr (tilt b) X t - cdfErr (tilt b) X (pt D l j) - y^3*b*l^2*rise ((t - pt D l j)/l)| ≤
    b*l^2*((y^3 + y^2*(|t - pt D l j|/l))/200)

theorem rise_abs (u : ℝ) : |rise u| ≤ 1 := abs_le.mpr ⟨by linarith [rise_nonneg u], rise_le u⟩

theorem sg_flip (s : Bool) : sg (!s) = -sg s := by cases s <;> simp [sg]

/-- The other copies of rise are absent near the point j, and small against the tube far away. -/
theorem copies (G : Good M (y^3) D b l) (hy : 32 ≤ y) (hD : 400*y+2 ≤ D) (σ : Fin M → Bool)
    (j : Fin M) (t : ℝ) : y^3*|signed rise D l σ t - sg (σ j)*rise ((t - pt D l j)/l)| ≤
      y^2*(|t - pt D l j|/l)/400 := by
  have hl := G.l0
  rcases le_or_gt |t - pt D l j| ((D-2)*l) with h | h
  · rw [rise_short.near G.D2 hl σ j h, sub_self, abs_zero, mul_zero]; positivity
  have h1 : D - 2 < |t - pt D l j|/l := (lt_div_iff₀ hl).mpr h
  have h0 : rise ((t - pt D l j)/l) = 0 := by
    refine rise_short _ ?_
    by_contra! h2
    have h3 : |t - pt D l j|/l < 2 := by
      rw [← abs_of_pos hl, ← abs_div, abs_of_pos hl, abs_lt]; exact ⟨by linarith, h2.2⟩
    linarith
  rw [h0, mul_zero, sub_zero]
  have h2 := rise_short.bound G.D2 hl zero_le_one rise_abs σ t
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ y^3 by positivity)
  have h4 := mul_le_mul_of_nonneg_left (show 400*y ≤ |t - pt D l j|/l by linarith) (sq_nonneg y)
  linarith

theorem signed_pt (G : Good M (y^3) D b l) (σ : Fin M → Bool) (j : Fin M) :
    signed rise D l σ (pt D l j) = 0 := by
  have h : |pt D l j - pt D l j| ≤ (D-2)*l := by
    rw [sub_self, abs_zero]; exact mul_nonneg (by linarith [G.D2]) G.l0.le
  rw [rise_short.near G.D2 G.l0 σ j h, sub_self, zero_div, rise_of_le le_rfl, mul_zero]

/-- Count errors for a member and for the linear density. -/
theorem err_fam (G : Good M (y^3) D b l) (σ : Fin M → Bool) (j : Fin M) (X : Fin n → ℝ) (t : ℝ) :
    cdfErr (fam (y^3) D b l σ) X t - cdfErr (fam (y^3) D b l σ) X (pt D l j) =
      cdfErr (tilt b) X t - cdfErr (tilt b) X (pt D l j) - y^3*b*l^2*signed rise D l σ t := by
  rw [cdfErr, cdfErr, cdfErr, cdfErr, G.prim_fam, G.prim_fam, signed_pt G]; ring

/-- The tube of a member with the sign + at j lies in the event. -/
theorem typical_of_tube (G : Good M (y^3) D b l) (hy : 32 ≤ y) (hD : 400*y+2 ≤ D)
    (hσ : σ j = true) {X : Fin n → ℝ} (h : ∀ t ∈ Icc (0:ℝ) 1,
      |cdfErr (fam (y^3) D b l σ) X t - cdfErr (fam (y^3) D b l σ) X (pt D l j)| ≤
        b*l^2*((y^3 + y^2*(|t - pt D l j|/l))/400)) : Typical y D b l j X := by
  intro t ht
  have h1 := h t ht
  have h2 := copies G hy hD σ j t
  have hb := G.b0
  have hl := G.l0
  rw [err_fam G] at h1
  rw [hσ, show sg true = 1 from rfl, one_mul] at h2
  set r := rise ((t - pt D l j)/l)
  set S := signed rise D l σ t
  have e : cdfErr (tilt b) X t - cdfErr (tilt b) X (pt D l j) - y^3*b*l^2*r =
      (cdfErr (tilt b) X t - cdfErr (tilt b) X (pt D l j) - y^3*b*l^2*S) +
        b*l^2*(y^3*(S - r)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (b*l^2), abs_mul (y^3), abs_of_pos (show 0 < b*l^2 by positivity),
    abs_of_pos (show 0 < y^3 by positivity)]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ b*l^2 by positivity)
  have h4 : 0 ≤ b*l^2*y^3 := by positivity
  linarith

/-- On the event the sample has a window at j for each member. -/
theorem window_of_typical (G : Good M (y^3) D b l) (hy : 32 ≤ y) (hD : 400*y+2 ≤ D)
    (σ : Fin M → Bool) {X : Fin n → ℝ} (h : Typical y D b l j X) :
    Window (fam (y^3) D b l σ) X (pt D l j) l b y (1 + b*(pt D l j - 1/2)) (σ j) := by
  have hb := G.b0
  have hl := G.l0
  have hx0 := pt_nonneg G.D0 hl j
  have hx1 : pt D l j + 5*l ≤ 1 := by
    have := G.pt_le j
    have := mul_le_mul_of_nonneg_right G.D5 hl.le
    linarith
  refine ⟨fam_cont σ, hl, hb, hy, hx0, hx1, fun t h1 h2 h0 => ?_, fun p q hp hpq hq => ?_,
    fun t h0 h1 hc => ?_⟩
  · have h3 : |t - pt D l j| ≤ (D-2)*l := by
      have := mul_le_mul_of_nonneg_right (show 3 ≤ D-2 by linarith) hl.le
      rw [abs_le]; constructor <;> linarith
    rw [fam, bump_short.near G.D2 hl σ j h3, tilt, clip_of_mem h0 (by linarith)]
    unfold sg; ring
  · have hm : (p+q)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [G.prim_fam, G.prim_fam, G.prim_fam, prim_tilt hp (hpq.trans hq),
      prim_tilt (hp.trans hpq) hq, prim_tilt hm.1 hm.2]
    have a (t : ℝ) := abs_le.mp (rise_short.bound G.D2 hl zero_le_one rise_abs σ t)
    have e : q + b*(q^2/2 - q/2) + y^3*b*l^2*signed rise D l σ q -
        2*((p+q)/2 + b*(((p+q)/2)^2/2 - (p+q)/2/2) + y^3*b*l^2*signed rise D l σ ((p+q)/2)) +
        (p + b*(p^2/2 - p/2) + y^3*b*l^2*signed rise D l σ p) - b*(q-p)^2/4 =
        y^3*(b*l^2)*(signed rise D l σ q - 2*signed rise D l σ ((p+q)/2) +
          signed rise D l σ p) := by
      ring
    have h4 : |signed rise D l σ q - 2*signed rise D l σ ((p+q)/2) + signed rise D l σ p| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith [(a q).1, (a q).2, (a p).1, (a p).2, (a ((p+q)/2)).1,
        (a ((p+q)/2)).2]
    have hc : 0 < y^3*(b*l^2) := by positivity
    rw [e, abs_mul, abs_of_pos hc]
    linarith [mul_le_mul_of_nonneg_left h4 hc.le]
  · have h2 := copies G hy hD σ j t
    have h3 := h t ⟨h0, h1⟩
    change |cdfErr (fam (y^3) D b l σ) X t - cdfErr (fam (y^3) D b l σ) X (pt D l j)| ≤ _
    rw [err_fam G]
    set r := rise ((t - pt D l j)/l) with hr
    set S := signed rise D l σ t
    have hsr : sg (σ j)*r = r := by
      rcases hc with hc | hc | hc
      · rw [hr, rise_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le), mul_zero]
      · rw [hr, rise_of_ge ((le_div_iff₀ hl).mpr (by linarith)), mul_zero]
      · rw [hc]; exact one_mul _
    rw [hsr] at h2
    have e : cdfErr (tilt b) X t - cdfErr (tilt b) X (pt D l j) - y^3*b*l^2*S =
        (cdfErr (tilt b) X t - cdfErr (tilt b) X (pt D l j) - y^3*b*l^2*r) -
          b*l^2*(y^3*(S - r)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (b*l^2), abs_mul (y^3), abs_of_pos (show 0 < b*l^2 by positivity),
      abs_of_pos (show 0 < y^3 by positivity)]
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ b*l^2 by positivity)
    have h5 : 0 ≤ b*l^2*(y^2*(|t - pt D l j|/l)) := by positivity
    linarith

/-! ### The product laws -/

attribute [local instance] unitVol_isProb

/-- The reference law. -/
abbrev refLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => unitVol

/-- The product density of a member. -/
def weight (A D b l : ℝ) (σ : Fin M → Bool) (X : Fin n → ℝ) : ℝ :=
  NoUniform.dens (fam A D b l σ) X

variable {A : ℝ}

theorem weight_meas (σ : Fin M → Bool) : Measurable (weight (n := n) A D b l σ) :=
  dens_meas (fam_cont σ).measurable

theorem weight_pos (G : Good M A D b l) (σ : Fin M → Bool) (X : Fin n → ℝ) :
    0 < weight A D b l σ X := dens_pos (fun x => by linarith [(G.fam_mem σ x).1]) X

theorem weight_int (G : Good M A D b l) (σ : Fin M → Bool) :
    Integrable (weight A D b l σ) (refLaw n) :=
  dens_int (fam_cont σ).measurable (fun x => by linarith [(G.fam_mem σ x).1])
    fun x => (G.fam_mem σ x).2

theorem law_weight (G : Good M A D b l) (σ : Fin M → Bool) : sampleLaw (fam A D b l σ) n =
    (refLaw n).withDensity fun X => ENNReal.ofReal (weight A D b l σ X) :=
  iid_density (μ := unitVol) (fam_cont σ).measurable
    (fun x => by linarith [(G.fam_mem σ x).1]) fun x => (G.fam_mem σ x).2

theorem ae_law (G : Good M A D b l) (σ : Fin M → Bool) {p : (Fin n → ℝ) → Prop} :
    (∀ᵐ X ∂sampleLaw (fam A D b l σ) n, p X) ↔ ∀ᵐ X ∂refLaw n, p X := by
  rw [law_weight G, ae_withDensity_iff (weight_meas σ).ennreal_ofReal]
  refine eventually_congr (Eventually.of_forall fun X => ?_)
  simp [weight_pos G σ X]

theorem integral_law (G : Good M A D b l) (σ : Fin M → Bool) (g : (Fin n → ℝ) → ℝ) :
    ∫ X, g X ∂sampleLaw (fam A D b l σ) n = ∫ X, weight A D b l σ X * g X ∂refLaw n := by
  rw [law_weight G, integral_withDensity_eq_integral_toReal_smul (weight_meas σ).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_pos G σ _).le, smul_eq_mul]

theorem integrable_law (G : Good M A D b l) (σ : Fin M → Bool) {g : (Fin n → ℝ) → ℝ} :
    Integrable g (sampleLaw (fam A D b l σ) n) ↔
      Integrable (fun X => weight A D b l σ X * g X) (refLaw n) := by
  rw [law_weight G, integrable_withDensity_iff_integrable_smul' (weight_meas σ).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_pos G σ _).le, smul_eq_mul]

/-- The squared distance of two members that differ in one sign. -/
theorem flip_dist (G : Good M A D b l) (σ : Fin M → Bool) (j : Fin M) :
    ∫ x, (fam A D b l σ x - fam A D b l (flip j σ) x)^2 ∂unitVol = 48/5*A^2*(b^2*l^3) := by
  have hl := G.l0
  have h1 (x : ℝ) : (fam A D b l σ x - fam A D b l (flip j σ) x)^2 =
      (fun u => 4*A^2*b^2*l^2*bump u^2) ((x - pt D l j)/l) := by
    have e : signed bump D l σ x - signed bump D l (flip j σ) x =
        2*sg (σ j)*bump ((x - pt D l j)/l) := by
      rw [signed, signed, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · rw [flip_same, sg_flip]; ring
      · intro i _ hi; rw [flip_ne hi, sub_self]
      · simp
    have e2 : sg (σ j)^2 = 1 := by rw [← sq_abs, sg_abs, one_pow]
    have e3 : fam A D b l σ x - fam A D b l (flip j σ) x =
        A*b*l*(signed bump D l σ x - signed bump D l (flip j σ) x) := by unfold fam; ring
    rw [e3, e]
    linear_combination (4*A^2*b^2*l^2*bump ((x - pt D l j)/l)^2)*e2
  simp only [h1]
  rw [← unit_int]
  have h2 := int_scale (fun u => 4*A^2*b^2*l^2*bump u^2) hl (pt D l j) (-(pt D l j)/l)
    ((1 - pt D l j)/l)
  have hx := pt_nonneg G.D0 hl j
  have hx1 := G.pt_le j
  have hx2 := mul_le_mul_of_nonneg_right G.D2 hl.le
  rw [show pt D l j + -(pt D l j)/l*l = 0 by field_simp; ring,
    show pt D l j + (1 - pt D l j)/l*l = 1 by field_simp; ring,
    intervalIntegral.integral_const_mul (a := -(pt D l j)/l), int_bump_out
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)
      ((le_div_iff₀ hl).mpr (by linarith))] at h2
  rw [h2]; ring

/-- Common mass of the two signs on an event that is likely for one of them. -/
theorem likely (G : Good M A D b l) (hn : n*(b^2*l^3) = 1) (σ : Fin M → Bool) (j : Fin M)
    {H : Set (Fin n → ℝ)} (hm : MeasurableSet H)
    (hH : 1/2 ≤ (sampleLaw (fam A D b l σ) n).real H) :
    1/(4*(1+Real.exp (2*(48/5*A^2)))) ≤
      ∫ X in H, min (weight A D b l σ X) (weight A D b l (flip j σ) X) ∂refLaw n := by
  refine overlap (μ := unitVol) (fam_cont _).measurable (fam_cont _).measurable
    (fun x => (G.fam_mem _ x).1) (fun x => (G.fam_mem _ x).2) (fun x => (G.fam_mem _ x).1)
    (fun x => (G.fam_mem _ x).2) (by rw [← unit_int]; exact G.fam_mass _)
    (by rw [← unit_int]; exact G.fam_mass _) ?_ ?_
  · rw [flip_dist G]
    refine le_of_eq ?_
    linear_combination (48/5*A^2)*hn
  · refine hH.trans_eq ?_
    rw [measureReal_def, law_weight G, withDensity_apply _ hm,
      ← ofReal_integral_eq_lintegral_ofReal (weight_int G σ).integrableOn
        (ae_of_all _ fun X => (weight_pos G σ X).le),
      ENNReal.toReal_ofReal (integral_nonneg fun X => (weight_pos G σ X).le)]
    rfl

/-! ### The oracle risk -/

/-- **Upper bound for the oracle risk** by equal bins of width at most l. -/
theorem oracle_width {f g : ℝ → ℝ} (h : H1Density f) (hD : Dens f g) {Γ : ℝ}
    (hΓ : ∫ x in (0:ℝ)..1, g x ^ 2 ≤ Γ) (hl : 0 < l) (hl1 : l ≤ 1) (hn : 1 ≤ n) :
    ∫ X, oracleLoss f X ∂sampleLaw f n ≤ l^2*Γ + 2/(n*l) := by
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 1 ≤ 1/l := (one_le_div hl).mpr hl1
  have hT0 : 0 < 1/l := by linarith
  obtain ⟨N, hN⟩ : ∃ N, ⌈1/l⌉₊ = N+1 := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hT0).ne'
  have hN1 : 1/l ≤ (N+1:ℕ) := by rw [← hN]; exact Nat.le_ceil _
  have hN2 : ((N+1:ℕ):ℝ) ≤ 2*(1/l) := by
    rw [← hN]; linarith [Nat.ceil_lt_add_one hT0.le]
  have hNp : (0:ℝ) < (N+1:ℕ) := by linarith
  let w : ℝ := 1/(N+1:ℕ)
  have hw : 0 < w := by positivity
  have hwl : w ≤ l := by
    simp only [w]; rw [div_le_iff₀ hNp]; rwa [div_le_iff₀ hl, mul_comm] at hN1
  have e : 0+(N+1:ℕ)*w = 1 := by unfold w; field_simp; simp
  have hcell (i : ℕ) (hi : i ∈ Finset.range (N+1)) :
      0 ≤ 0+(i:ℝ)*w ∧ 0+(i:ℝ)*w ≤ 0+(i+1:ℕ)*w ∧ 0+(i+1:ℕ)*w ≤ 1 := by
    have hi1 : ((i+1:ℕ):ℝ) ≤ (N+1:ℕ) := by exact_mod_cast Finset.mem_range.mp hi
    have h3 : 0 ≤ (i:ℝ)*w := by positivity
    refine ⟨by linarith, by push_cast; nlinarith, ?_⟩
    rw [← e]; have := mul_le_mul_of_nonneg_right hi1 hw.le; linarith
  have hv (i : ℕ) (hi : i ∈ Finset.range (N+1)) :=
    hD.mass_var hn (hcell i hi).1 (hcell i hi).2.1 (hcell i hi).2.2
  have hs : Integrable (fun X : Fin n → ℝ => ∑ i ∈ Finset.range (N+1),
      massErr f X (0+i*w) (0+(i+1:ℕ)*w)^2/w) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun i hi => (hv i hi).1.div_const w
  obtain ⟨_, _, ho⟩ := oracle_risk h
  have h1 := integral_mono (ho n hn).1 ((integrable_const (w^2*∫ x in (0:ℝ)..1, g x ^ 2)).add hs)
    fun X => by
      obtain ⟨C, hC, -, hle⟩ := hD.equal_patch X 0 hw N
      rw [e] at hC hle
      have hC' : FreePartition C := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
      refine (oracleLoss_le f X hC').trans ?_
      rw [hC'.histLoss_cont X hD.cont]; exact hle
  simp only [Pi.add_apply] at h1
  rw [integral_add (integrable_const _) hs, integral_const, probReal_univ,
    one_smul, integral_finsetSum _ fun i hi => (hv i hi).1.div_const w] at h1
  refine h1.trans (add_le_add ?_ ?_)
  · have h2 : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
    exact mul_le_mul (pow_le_pow_left₀ hw.le hwl 2) hΓ h2 (sq_nonneg l)
  · have h2 : ∀ i ∈ Finset.range (N+1), (∫ X, massErr f X (0+i*w) (0+(i+1:ℕ)*w)^2/w
        ∂iidLaw (densLaw f) n) ≤ (prim f (0+(i+1:ℕ)*w) - prim f (0+(i:ℕ)*w))/(n*w) := by
      intro i hi
      rw [integral_div, ← div_div]
      exact div_le_div_of_nonneg_right (hv i hi).2 hw.le
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.sum_div, Finset.sum_range_sub (fun i : ℕ => prim f (0+(i:ℕ)*w)), e, hD.prim_one]
    simp only [Nat.cast_zero, zero_mul, add_zero, prim_zero, sub_zero]
    have h3 : 1/(n*w) = (N+1:ℕ)/n := by unfold w; field_simp
    rw [h3, show 2/(n*l) = 2*(1/l)/n by field_simp]
    exact div_le_div_of_nonneg_right hN2 hn'.le

theorem oracle_fam (G : Good M A D b l) (hn : n*(b^2*l^3) = 1) (hn1 : 1 ≤ n)
    (σ : Fin M → Bool) : ∫ X, oracleLoss (fam A D b l σ) X ∂sampleLaw (fam A D b l σ) n ≤
      ((1+24*A)^2 + 2)/(n*l) := by
  have hl := G.l0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  refine (oracle_width (G.fam_h1 σ) (G.dens σ) (G.energy σ) hl G.l1 hn1).trans_eq ?_
  rw [add_div]
  congr 1
  rw [eq_div_iff (by positivity)]
  linear_combination (1+24*A)^2*hn

end OracleCount.NoUniform
