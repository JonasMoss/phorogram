module

public import GridGeneral.KnotCount
public import GridGeneral.Covered

/-! # The share of full knots

Where f is positive the cell at x is nonempty with probability tending to one. So the limits of
Proposition B4 and Lemma B5 also hold for `FullKnot`, and the share of full knots converges in mean
to a constant. This is the concentration step in the proof of Theorem B. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n : ℕ} {G : ℕ → ℕ} {l : ℝ}

/-- The cell at x is empty with probability tending to zero. -/
theorem empty_cell (hD : Dens f g) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {x : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) (hf : 0 < f x) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (iidLaw (densLaw f) n).real {X | ¬ 0 < sampleMass X (gp (G n) ⌊(G n:ℝ)*x⌋₊)
      (gp (G n) (⌊(G n:ℝ)*x⌋₊+1))} < ε := by
  have := hD.prob
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1
    (hD.cont.continuousAt.eventually_const_lt (show f x / 2 < f x by linarith))
  have h2 : Tendsto (fun n : ℕ => (G n:ℝ)/n) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine (hG.div_atTop h3).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_div, ← Real.rpow_add hn']; norm_num
  have h3 := (h2.const_mul (2/f x)).eventually_lt_const (show 2/f x * 0 < ε by simpa using hε)
  filter_upwards [win_ok hl hG hx 0 1, (crit_atTop hl hG).eventually_gt_atTop (1/δ), h3,
    eventually_gt_atTop 0] with n ⟨h4, h5, h6⟩ h7 h8 hn
  have hG' : (0:ℝ) < G n := by exact_mod_cast h4
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [add_zero] at h5
  rw [h5] at h6
  obtain ⟨n1, n2⟩ := site_near h4 hx.1.le
  set i := ⌊(G n:ℝ)*x⌋₊
  have hw : gp (G n) (i+1) = gp (G n) i + 1/G n := by unfold gp; push_cast; ring
  have hlt : gp (G n) i < gp (G n) (i+1) := (gp_lt h4).2 (Nat.lt_succ_self i)
  have h9 : 1/(G n:ℝ) < δ := by
    rw [div_lt_iff₀ hδ] at h7; rw [div_lt_iff₀ hG']; linarith
  set p := prim f (gp (G n) (i+1)) - prim f (gp (G n) i) with hp
  have hpl : f x / 2 / G n ≤ p := by
    have h10 : ∫ _ in gp (G n) i..gp (G n) (i+1), f x / 2 ≤
        ∫ y in gp (G n) i..gp (G n) (i+1), f y :=
      intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const
        (hD.cont.intervalIntegrable _ _) fun y hy => (h1 (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])).le
    rw [intervalIntegral.integral_const, ← prim_sub hD.cont, smul_eq_mul, hw, add_sub_cancel_left]
      at h10
    rw [hp, hw]
    exact le_trans (le_of_eq (by ring)) h10
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hpl
  obtain ⟨hi, hv⟩ := hD.mass_var hn (gp_nonneg _ _) hlt.le ((gp_le_one h4).2 h6)
  have h11 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => sq_nonneg _) hi (p^2)
  have hsub : {X : Fin n → ℝ | ¬ 0 < sampleMass X (gp (G n) i) (gp (G n) (i+1))} ⊆
      {X | p^2 ≤ massErr f X (gp (G n) i) (gp (G n) (i+1)) ^ 2} := by
    intro X hX
    have h12 := le_antisymm (not_lt.1 hX) (sampleMass_mem X _ _).1
    rw [mem_ofPred_eq, massErr, h12]
    exact le_of_eq (by rw [hp]; ring)
  refine (measureReal_mono hsub).trans_lt (lt_of_le_of_lt ?_ h8)
  have h13 := (le_div_iff₀' (by positivity)).2 (h11.trans hv)
  refine h13.trans ?_
  calc p/n/p^2 = 1/n * (1/p) := by field_simp
    _ ≤ 1/n * (1/(f x/2/G n)) := by gcongr
    _ = 2/f x * (G n/n) := by field_simp

/-- Lower bound for the probability of a full knot. -/
theorem full_lower (hD : Dens f g) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {x a : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt f a x) (ha : a ≠ 0) (hf : 0 < f x) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, psi (a^2/(l^3 * f x)) - ε <
      (iidLaw (densLaw f) n).real (FullKnot f n (G n) ⌊(G n:ℝ)*x⌋₊) := by
  have := hD.prob
  filter_upwards [all_lower hD hl hG hx hd ha hf (half_pos hε),
    empty_cell hD hl hG hx hf (half_pos hε)] with n h1 h2
  have h3 : KnotAll f n (G n) x ⊆ FullKnot f n (G n) ⌊(G n:ℝ)*x⌋₊ ∪
      {X | ¬ 0 < sampleMass X (gp (G n) ⌊(G n:ℝ)*x⌋₊) (gp (G n) (⌊(G n:ℝ)*x⌋₊+1))} := by
    intro X hX
    by_cases h : 0 < sampleMass X (gp (G n) ⌊(G n:ℝ)*x⌋₊) (gp (G n) (⌊(G n:ℝ)*x⌋₊+1))
    · exact Or.inl ⟨hX, h⟩
    · exact Or.inr h
  have h4 := (measureReal_mono (μ := iidLaw (densLaw f) n) h3).trans (measureReal_union_le _ _)
  linarith

/-! ### The limit constant -/

/-- Limit probability that the site at x is a knot. -/
def knotProb (f : ℝ → ℝ) (l x : ℝ) : ℝ := psi (deriv f x ^ 2 / (l^3 * f x))

/-- The uniform law on the points with nonzero slope. -/
def slopeVol (f : ℝ → ℝ) : Measure ℝ := unitVol.restrict {x | deriv f x ≠ 0}

instance : IsFiniteMeasure (slopeVol f) := by unfold slopeVol; infer_instance

theorem slopeVol_singleton (f : ℝ → ℝ) (x : ℝ) : slopeVol f {x} = 0 :=
  le_antisymm ((Measure.restrict_le_self _).trans ((Measure.restrict_le_self _).trans
    (Real.volume_singleton (a := x)).le)) zero_le

theorem slope_set (f : ℝ → ℝ) : MeasurableSet {x | deriv f x ≠ 0} :=
  (measurableSet_eq_fun (measurable_deriv f) measurable_const).compl

/-- What holds at almost every point of [0,1]. -/
theorem ae_point (hD : Dens f g) (hz : ∀ᵐ x ∂unitVol, f x ≠ 0) : ∀ᵐ x ∂unitVol,
    x ∈ Ioo (0:ℝ) 1 ∧ HasDerivAt f (deriv f x) x ∧ 0 < f x := by
  filter_upwards [ae_hasDeriv hD, hz, ae_restrict_mem measurableSet_Ioc] with x h1 h2 h3
  exact ⟨⟨h3.1, h1.1.2⟩, h1.2.1.differentiableAt.hasDerivAt, (hD.nonneg x).lt_of_ne' h2⟩

theorem ae_slope (hD : Dens f g) (hz : ∀ᵐ x ∂unitVol, f x ≠ 0) : ∀ᵐ x ∂slopeVol f,
    x ∈ Ioo (0:ℝ) 1 ∧ HasDerivAt f (deriv f x) x ∧ 0 < f x ∧ deriv f x ≠ 0 := by
  filter_upwards [ae_restrict_of_ae (ae_point hD hz), ae_restrict_mem (slope_set f)]
    with x h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩

theorem knotProb_mem (hl : 0 < l) {x : ℝ} (hf : 0 < f x) (ha : deriv f x ≠ 0) :
    knotProb f l x ∈ Ioc (0:ℝ) 1 := psi_mem (by positivity)

theorem site_fun_measurable (F : ℕ → ℝ) (G : ℕ) : Measurable fun x : ℝ => F ⌊(G:ℝ)*x⌋₊ :=
  (measurable_of_countable F).comp (Nat.measurable_floor.comp (by fun_prop))

theorem site_fun_measurable₂ (F : ℕ → ℕ → ℝ) (G : ℕ) :
    Measurable fun p : ℝ × ℝ => F ⌊(G:ℝ)*p.1⌋₊ ⌊(G:ℝ)*p.2⌋₊ :=
  (measurable_of_countable fun q : ℕ × ℕ => F q.1 q.2).comp
    ((Nat.measurable_floor.comp (by fun_prop)).prodMk (Nat.measurable_floor.comp (by fun_prop)))

theorem knotProb_measurable (hD : Dens f g) (hz : ∀ᵐ x ∂unitVol, f x ≠ 0) (hl : 0 < l) :
    AEStronglyMeasurable (knotProb f l) (slopeVol f) := by
  let G (n : ℕ) : ℕ := ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊
  have hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l) :=
    (tendsto_nat_floor_mul_div_atTop hl.le).comp cbrt_tendsto
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n x =>
    (iidLaw (densLaw f) n).real {X | ∃ B, GridFit f X (G n) B ∧ IsKnot B (down (G n) x)})
    (fun n => ?_) ?_
  · exact (site_fun_measurable (fun i => (iidLaw (densLaw f) n).real
      {X | ∃ B, GridFit f X (G n) B ∧ IsKnot B (gp (G n) i)}) (G n)).aestronglyMeasurable
  · filter_upwards [ae_slope hD hz] with x hx
    exact (site_limit hD hl hG hx.1 hx.2.1 hx.2.2.2 hx.2.2.1).2

/-- The limit of (number of bins)/G. -/
def knotShare (f : ℝ → ℝ) (l : ℝ) : ℝ := ∫ x, knotProb f l x ∂slopeVol f

theorem knotProb_integrable (hD : Dens f g) (hz : ∀ᵐ x ∂unitVol, f x ≠ 0) (hl : 0 < l) :
    Integrable (knotProb f l) (slopeVol f) :=
  (integrable_const (1:ℝ)).mono' (knotProb_measurable hD hz hl) <| by
    filter_upwards [ae_slope hD hz] with x hx
    have := knotProb_mem hl hx.2.2.1 hx.2.2.2
    rw [Real.norm_eq_abs, abs_of_pos this.1]; exact this.2

/-! ### Concentration -/

section conc
variable (hD : Dens f g) (hz : ∀ᵐ x ∂unitVol, f x ≠ 0) (hl : 0 < l)
  (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l))
include hD hz hl hG

/-- The mean share of full knots is at least the limit. -/
theorem share_lower {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, knotShare f l - ε <
    ∫ X, share (slopeVol f) (FullKnot f n (G n)) (G n) X ∂iidLaw (densLaw f) n := by
  have := hD.prob
  have hm (n : ℕ) := site_fun_measurable
    (fun i => (iidLaw (densLaw f) n).real (FullKnot f n (G n) i)) (G n)
  have h := upper_mean (ν := slopeVol f) (C := 1) (F := fun n x => knotProb f l x -
      (iidLaw (densLaw f) n).real (FullKnot f n (G n) ⌊(G n:ℝ)*x⌋₊))
    (fun n => (knotProb_measurable hD hz hl).sub (hm n).aestronglyMeasurable) (fun n => ?_) ?_ hε
  · filter_upwards [h] with n h1
    have hi : Integrable (fun x : ℝ => (iidLaw (densLaw f) n).real
        (FullKnot f n (G n) ⌊(G n:ℝ)*x⌋₊)) (slopeVol f) :=
      (integrable_const (1:ℝ)).mono' (hm n).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [integral_sub (knotProb_integrable hD hz hl) hi] at h1
    rw [share_mean (full_measurable hD.cont n (G n)), knotShare]
    linarith
  · filter_upwards [ae_slope hD hz] with x hx
    have h1 := knotProb_mem hl hx.2.2.1 hx.2.2.2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, measureReal_nonneg (μ := iidLaw (densLaw f) n)
      (s := FullKnot f n (G n) ⌊(G n:ℝ)*x⌋₊), measureReal_le_one (μ := iidLaw (densLaw f) n)
      (s := FullKnot f n (G n) ⌊(G n:ℝ)*x⌋₊)]
  · filter_upwards [ae_slope hD hz] with x hx ε hε
    exact (full_lower hD hl hG hx.1 hx.2.1 hx.2.2.2 hx.2.2.1 hε).mono fun n h => by
      simp only [knotProb]; linarith

/-- The second moment of the share of full knots is at most the square of the limit. -/
theorem share_sq_upper {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∫ X, share (slopeVol f) (FullKnot f n (G n)) (G n) X ^ 2 ∂iidLaw (densLaw f) n <
      knotShare f l ^ 2 + ε := by
  have := hD.prob
  let P (n : ℕ) (p : ℝ × ℝ) : ℝ := (iidLaw (densLaw f) n).real
    (FullKnot f n (G n) ⌊(G n:ℝ)*p.1⌋₊ ∩ FullKnot f n (G n) ⌊(G n:ℝ)*p.2⌋₊)
  have hP (n : ℕ) : Measurable (P n) := site_fun_measurable₂ (fun i j =>
    (iidLaw (densLaw f) n).real (FullKnot f n (G n) i ∩ FullKnot f n (G n) j)) (G n)
  have hq := (knotProb_integrable hD hz hl).mul_prod (knotProb_integrable hD hz hl)
  have h1 : ∀ᵐ p ∂(slopeVol f).prod (slopeVol f), p.1 ≠ p.2 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact (Measure.measure_prod_null measurableSet_diagonal).2 (ae_of_all _ fun x => by
      have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      simp [diagonal, this, slopeVol_singleton])
  have h2 := (Measure.quasiMeasurePreserving_fst (μ := slopeVol f) (ν := slopeVol f)).ae
    (ae_slope hD hz)
  have h3 := (Measure.quasiMeasurePreserving_snd (μ := slopeVol f) (ν := slopeVol f)).ae
    (ae_slope hD hz)
  have h := upper_mean (ν := (slopeVol f).prod (slopeVol f)) (C := 1)
    (F := fun n p => P n p - knotProb f l p.1 * knotProb f l p.2)
    (fun n => (hP n).aestronglyMeasurable.sub hq.aestronglyMeasurable) (fun n => ?_) ?_ hε
  · filter_upwards [h] with n h4
    have hi : Integrable (P n) ((slopeVol f).prod (slopeVol f)) :=
      (integrable_const (1:ℝ)).mono' (hP n).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [integral_sub hi hq, integral_prod_mul] at h4
    rw [share_sq_mean (full_measurable hD.cont n (G n)), knotShare, pow_two]
    linarith
  · filter_upwards [h2, h3] with p hx hy
    have a1 := knotProb_mem hl hx.2.2.1 hx.2.2.2
    have a2 := knotProb_mem hl hy.2.2.1 hy.2.2.2
    have a3 := mul_pos a1.1 a2.1
    have a4 := (mul_le_of_le_one_left a2.1.le a1.2).trans a2.2
    have a5 : 0 ≤ P n p := measureReal_nonneg
    have a6 : P n p ≤ 1 := measureReal_le_one
    rw [abs_le]; constructor <;> linarith
  · filter_upwards [h1, h2, h3] with p hne hx hy ε hε
    have h5 := site_two hD hl hG (x := ![p.1, p.2]) (a := ![deriv f p.1, deriv f p.2]) hne
      (Fin.forall_fin_two.2 ⟨hx.1, hy.1⟩) (Fin.forall_fin_two.2 ⟨hx.2.1, hy.2.1⟩)
      (Fin.forall_fin_two.2 ⟨hx.2.2.2, hy.2.2.2⟩) (Fin.forall_fin_two.2 ⟨hx.2.2.1, hy.2.2.1⟩) hε
    refine h5.mono fun n h6 => ?_
    have h7 : P n p ≤ (iidLaw (densLaw f) n).real
        (KnotAll f n (G n) p.1 ∩ KnotAll f n (G n) p.2) :=
      measureReal_mono (inter_subset_inter (inter_subset_left) (inter_subset_left))
    simp only [knotProb]
    exact sub_lt_iff_lt_add'.2 (h7.trans_lt h6)

/-- The share of full knots converges in mean square. -/
theorem share_conc {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∫ X, (share (slopeVol f) (FullKnot f n (G n)) (G n) X - knotShare f l) ^ 2
      ∂iidLaw (densLaw f) n < ε := by
  have := hD.prob
  have hI : 0 ≤ knotShare f l := integral_nonneg_of_ae <| by
    filter_upwards [ae_slope hD hz] with x hx
    exact (knotProb_mem hl hx.2.2.1 hx.2.2.2).1.le
  set I := knotShare f l
  filter_upwards [share_sq_upper hD hz hl hG (half_pos hε), share_lower hD hz hl hG
    (show 0 < ε/(4*(I+1)) by positivity)] with n h1 h2
  have hm := share_measurable (ν := slopeVol f) (μ := iidLaw (densLaw f) n)
    (full_measurable hD.cont n (G n)) (G n)
  set S := share (slopeVol f) (FullKnot f n (G n)) (G n) with hS
  have hb (X) : |S X| ≤ (slopeVol f).real univ := by
    rw [abs_of_nonneg (share_nonneg _ _ _ _)]
    have h3 := integral_mono (site_integrable (ν := slopeVol f) (full_measurable hD.cont n (G n))
      (G n) X) (integrable_const (1:ℝ)) fun x => indicator_le_self' (fun _ _ => zero_le_one) X
    exact h3.trans_eq (by simp)
  have hi : MemLp S 2 (iidLaw (densLaw f) n) := MemLp.of_bound hm _ (ae_of_all _ hb)
  have e (X) : (S X - I)^2 = S X ^ 2 - 2*I*S X + I^2 := by ring
  simp only [e]
  have i1 : Integrable (fun X => 2*I*S X) (iidLaw (densLaw f) n) :=
    (hi.integrable one_le_two).const_mul _
  have i2 : Integrable (fun X => S X ^ 2 - 2*I*S X) (iidLaw (densLaw f) n) :=
    hi.integrable_sq.sub i1
  rw [integral_add i2 (integrable_const _), integral_sub hi.integrable_sq i1,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have h4 : 2*I*(I - ε/(4*(I+1))) ≤ 2*I*∫ X, S X ∂iidLaw (densLaw f) n :=
    mul_le_mul_of_nonneg_left h2.le (by positivity)
  have h5 : 2*I*(ε/(4*(I+1))) ≤ ε/2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith

end conc

end OracleCount.GridGeneral
