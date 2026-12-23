module

public import GridGeneral.FullSites

/-! # The number of bins on a critical grid

Theorem B of the note. The least and the greatest number of occupied bins of a best grid partition,
divided by G, lie between the share of full knots and the share of sites between two short bins,
up to 1/G + 2/M. Both shares have the same limit in mean when M tends to infinity. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n : ℕ} {G : ℕ → ℕ} {l : ℝ}

/-! ### The two bounds -/

theorem full_share_le {G : ℕ} (hD : Dens f g) (hG : 0 < G) (X : Fin n → ℝ) :
    share (slopeVol f) (FullKnot f n G) G X ≤ gridMinOf f G X / G := by
  classical
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  have h1 : share (slopeVol f) (FullKnot f n G) G X ≤ share unitVol (FullKnot f n G) G X :=
    integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
      (site_integrable (full_measurable hD.cont n G) G X)
  refine h1.trans ?_
  rw [share_unit _ hG]
  have h2 := le_gridMin (f := f) hG X
  simp only [indicator, Pi.one_apply]
  gcongr

theorem max_le_share {G M : ℕ} (hG : 0 < G) (hM : 0 < M) (X : Fin n → ℝ) :
    gridMaxOf f G X / G ≤ 1/G + 2/M + share unitVol (ShortAt f n G M) G X := by
  classical
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  rw [share_unit _ hG, div_le_iff₀ hG']
  refine (gridMax_le hG hM X).trans (le_of_eq ?_)
  simp only [indicator, Pi.one_apply]
  field_simp

section limit
variable (hD : Dens f g) (hz : ∀ᵐ x ∂unitVol, f x ≠ 0) (hl : 0 < l)
  (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l))
include hD hz hl hG

/-- The mean share of sites between two short bins is at most the limit. -/
theorem short_upper (M : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∫ X, share unitVol (ShortAt f n (G n) M) (G n) X ∂iidLaw (densLaw f) n <
      knotShare f l + ε := by
  have := hD.prob
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  let s := {x | deriv f x ≠ 0}
  have hs : MeasurableSet s := slope_set f
  have hm (n : ℕ) := site_fun_measurable
    (fun i => (iidLaw (densLaw f) n).real (ShortAt f n (G n) M i)) (G n)
  have hk : Integrable (s.indicator (knotProb f l)) unitVol :=
    (integrable_indicator_iff hs).2 (knotProb_integrable hD hz hl)
  have h := upper_mean (ν := unitVol) (C := 1) (F := fun n x =>
      (iidLaw (densLaw f) n).real (ShortAt f n (G n) M ⌊(G n:ℝ)*x⌋₊) -
        s.indicator (knotProb f l) x)
    (fun n => (hm n).aestronglyMeasurable.sub hk.aestronglyMeasurable) (fun n => ?_) ?_ hε
  · filter_upwards [h] with n h1
    have hi : Integrable (fun x : ℝ => (iidLaw (densLaw f) n).real
        (ShortAt f n (G n) M ⌊(G n:ℝ)*x⌋₊)) unitVol :=
      (integrable_const (1:ℝ)).mono' (hm n).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [integral_sub hi hk, integral_indicator hs] at h1
    rw [share_mean (short_measurable hD.cont n (G n) M)]
    change _ < (∫ x in s, knotProb f l x ∂unitVol) + ε
    linarith
  · filter_upwards [ae_point hD hz] with x hx
    have h1 : s.indicator (knotProb f l) x ∈ Icc (0:ℝ) 1 := by
      by_cases h : x ∈ s
      · rw [indicator_of_mem h]; exact Ioc_subset_Icc_self (knotProb_mem hl hx.2.2 h)
      · rw [indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩
    have a5 : 0 ≤ (iidLaw (densLaw f) n).real (ShortAt f n (G n) M ⌊(G n:ℝ)*x⌋₊) :=
      measureReal_nonneg
    have a6 : (iidLaw (densLaw f) n).real (ShortAt f n (G n) M ⌊(G n:ℝ)*x⌋₊) ≤ 1 :=
      measureReal_le_one
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · filter_upwards [ae_point hD hz] with x hx ε hε
    by_cases h : x ∈ s
    · rw [indicator_of_mem h]
      refine (some_upper hD hl hG hx.1 hx.2.1 h hx.2.2 hε).mono fun n h1 => ?_
      have h2 := measureReal_mono (μ := iidLaw (densLaw f) n) (short_sub_some f n (G n) M x)
      simp only [knotProb]
      linarith
    · rw [indicator_of_notMem h]
      have h0 : deriv f x = 0 := not_not.1 h
      have h1 := hx.2.1
      rw [h0] at h1
      simpa only [sub_zero] using flat_site hD hl hG hx.1 h1 hx.2.2 M hε

/-- Any random variable between the two counts has the limit of the theorem. -/
theorem count_limit (Y : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (hY : ∀ n, Measurable (Y n))
    (h1 : ∀ᶠ n in atTop, ∀ X, gridMinOf f (G n) X ≤ Y n X)
    (h2 : ∀ᶠ n in atTop, ∀ X, Y n X ≤ gridMaxOf f (G n) X) :
    Tendsto (fun n : ℕ => ∫ X, |Y n X / (n:ℝ)^(1/3:ℝ) - l * knotShare f l| ∂iidLaw (densLaw f) n)
      atTop (𝓝 0) := by
  have := hD.prob
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  set I := knotShare f l
  -- the limit after division by G
  have key : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Integrable (fun X => |Y n X / G n - I|) (iidLaw (densLaw f) n) ∧
        ∫ X, |Y n X / G n - I| ∂iidLaw (densLaw f) n < ε := by
    intro ε hε
    obtain ⟨M, hM, hM0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually_lt_const
      (show 0 < ε/6 by positivity)).and (eventually_gt_atTop 0)).exists
    have hinv : Tendsto (fun n : ℕ => 1/(G n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (crit_atTop hl hG)
    filter_upwards [h1, h2, crit_pos hl hG, hinv.eventually_lt_const (show 0 < ε/6 by positivity),
      short_upper hD hz hl hG M (show 0 < ε/6 by positivity),
      share_lower hD hz hl hG (show 0 < ε/6 by positivity),
      share_conc hD hz hl hG (show 0 < (ε/6)^2 by positivity)] with n a1 a2 a3 a4 a5 a6 a7
    have hG' : (0:ℝ) < G n := by exact_mod_cast a3
    set μ := iidLaw (densLaw f) n
    set W := share (slopeVol f) (FullKnot f n (G n)) (G n)
    set V := share unitVol (ShortAt f n (G n) M) (G n)
    have hb (ν : Measure ℝ) [IsFiniteMeasure ν] (A : ℕ → Set (Fin n → ℝ))
        (hA : ∀ i, MeasurableSet (A i)) : MemLp (share ν A (G n)) 2 μ :=
      MemLp.of_bound (share_measurable hA (G n)) (ν.real univ) (ae_of_all _ fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (share_nonneg _ _ _ _)]
        exact (integral_mono (site_integrable hA (G n) X) (integrable_const (1:ℝ))
          fun x => indicator_le_self' (fun _ _ => zero_le_one) X).trans_eq (by simp))
    have iW : MemLp W 2 μ := hb _ _ (full_measurable hD.cont n (G n))
    have iV : Integrable V μ := (hb _ _ (short_measurable hD.cont n (G n) M)).integrable one_le_two
    have iW1 := iW.integrable one_le_two
    have iD : Integrable (fun X => |W X - I|) μ := (iW1.sub (integrable_const I)).abs
    have hWI : ∫ X, |W X - I| ∂μ ≤ ε/6 := by
      have h3 : MemLp (fun X => |W X - I|) 2 μ := (iW.sub (memLp_const I)).abs
      have h4 := variance_nonneg (fun X => |W X - I|) μ
      rw [variance_eq_sub h3] at h4
      simp only [Pi.pow_apply, sq_abs] at h4
      exact le_of_sq_le_sq (by linarith) (by positivity)
    have hpt (X) : |Y n X / G n - I| ≤ 1/G n + 2/M + V X - W X + |W X - I| := by
      have b1 : W X ≤ Y n X / G n := (full_share_le hD a3 X).trans (by gcongr; exact a1 X)
      have b2 : Y n X / G n ≤ 1/G n + 2/M + V X :=
        le_trans (by gcongr; exact a2 X) (max_le_share a3 hM0 X)
      have b3 := abs_sub_le (Y n X / G n) (W X) I
      rw [abs_of_nonneg (sub_nonneg.2 b1)] at b3
      linarith
    have i1 : Integrable (fun X => 1/(G n:ℝ) + 2/M + V X) μ := (integrable_const _).add iV
    have i2 : Integrable (fun X => 1/(G n:ℝ) + 2/M + V X - W X) μ := i1.sub iW1
    have i3 : Integrable (fun X => 1/(G n:ℝ) + 2/M + V X - W X + |W X - I|) μ := i2.add iD
    have i4 : Integrable (fun X => |Y n X / G n - I|) μ :=
      i3.mono' (by have := hY n; fun_prop) (ae_of_all _ fun X => by
        rw [Real.norm_eq_abs, abs_abs]; exact hpt X)
    refine ⟨i4, (integral_mono i4 i3 hpt).trans_lt ?_⟩
    rw [integral_add i2 iD, integral_sub i1 iW1, integral_add (integrable_const _) iV,
      integral_const, probReal_univ, one_smul]
    linarith
  -- from G to n^(1/3)
  have hk : Tendsto (fun n : ℕ => ∫ X, |Y n X / G n - I| ∂iidLaw (densLaw f) n) atTop (𝓝 0) :=
    tendsto_order.2 ⟨fun u hu => Eventually.of_forall fun n =>
      hu.trans_le (integral_nonneg fun _ => abs_nonneg _),
      fun u hu => (key u hu).mono fun n h => h.2⟩
  have hlim := (hG.mul hk).add ((hG.sub_const l).abs.mul_const |I|)
  rw [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) ?_ hlim
  filter_upwards [key 1 one_pos, crit_pos hl hG, eventually_gt_atTop 0] with n ⟨h3, _⟩ h4 hn
  have hG' : (0:ℝ) < G n := by exact_mod_cast h4
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set c := (n:ℝ)^(1/3:ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hn' _
  have hpt (X) : |Y n X / c - l * I| ≤ G n / c * |Y n X / G n - I| + |G n / c - l| * |I| := by
    have e : Y n X / c - l * I = G n / c * (Y n X / G n - I) + (G n / c - l) * I := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < G n / c)]
  have i1 : Integrable (fun X => G n / c * |Y n X / G n - I|) (iidLaw (densLaw f) n) :=
    h3.const_mul _
  have i2 : Integrable (fun X => G n / c * |Y n X / G n - I| + |G n / c - l| * |I|)
    (iidLaw (densLaw f) n) := i1.add (integrable_const _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) i2
    (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_add i1 (integrable_const _), integral_const_mul, integral_const, probReal_univ,
    one_smul]

end limit

/-! ### Theorem B -/

theorem gridFit_ext (f : ℝ → ℝ) (X : Fin n → ℝ) (G : ℕ) (B : Bins) :
    GridFit (ext f) X G B ↔ GridFit f X G B := by simp only [GridFit, histLoss_ext]

open scoped Classical in
theorem gridMin_ext (f : ℝ → ℝ) (G : ℕ) : gridMinOf (n := n) (ext f) G = gridMinOf f G := by
  funext X
  exact iInf_congr fun B => ite_congr (propext (gridFit_ext f X G B)) (fun _ => rfl) fun _ => rfl

open scoped Classical in
theorem gridMax_ext (f : ℝ → ℝ) (G : ℕ) : gridMaxOf (n := n) (ext f) G = gridMaxOf f G := by
  funext X
  exact iSup_congr fun B => ite_congr (propext (gridFit_ext f X G B)) (fun _ => rfl) fun _ => rfl

/-- The limit constant of f and of its extension agree. -/
theorem knotShare_ext (f : ℝ → ℝ) (l : ℝ) : knotShare (ext f) l =
    ∫ x in (0:ℝ)..1, {x | deriv f x ≠ 0}.indicator
      (fun x => psi (deriv f x ^ 2 / (l^3 * f x))) x := by
  rw [knotShare, slopeVol, ← integral_indicator (slope_set _),
    intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  unfold unitVol
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume 1)]
    with x hx hne
  have h1 : ext f =ᶠ[𝓝 x] f := by
    filter_upwards [Ioo_mem_nhds hx.1 (hx.2.lt_of_ne hne)] with y hy
    exact ext_eq (Ioo_subset_Icc_self hy)
  have h2 := h1.deriv_eq
  have h3 := ext_eq (f := f) (Ioc_subset_Icc_self hx)
  by_cases h : deriv f x = 0
  · rw [indicator_of_notMem (by simp [h2, h]), indicator_of_notMem (by simp [h])]
  · rw [indicator_of_mem (by simpa [h2] using h), indicator_of_mem h, knotProb, h2, h3]

/-- **Theorem B.** -/
theorem grid_critical_count (h : H1Density f) (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0)
    {G : ℕ → ℕ} {l : ℝ} (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    let Ψ := l * ∫ x in (0:ℝ)..1, {x | deriv f x ≠ 0}.indicator
      (fun x => psi (deriv f x ^ 2 / (l^3 * f x))) x
    Tendsto (fun n : ℕ => ∫ X, |gridMinOf f (G n) X / (n:ℝ)^(1/3:ℝ) - Ψ| ∂sampleLaw f n) atTop
      (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ X, |gridMaxOf f (G n) X / (n:ℝ)^(1/3:ℝ) - Ψ| ∂sampleLaw f n) atTop
      (𝓝 0) := by
  have hz' : ∀ᵐ x ∂unitVol, ext f x ≠ 0 := by
    unfold unitVol
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hz)] with x hx h1 h2
    have hx' := Ioc_subset_Icc_self hx
    exact h1 ⟨hx', (ext_eq (f := f) hx').symm.trans h2⟩
  have hpos := crit_pos hl hG
  dsimp only
  rw [← knotShare_ext]
  have a1 := count_limit h.dens hz' hl hG (fun n => gridMinOf (ext f) (G n))
    (fun n => gridMin_measurable h.dens.cont n (G n)) (Eventually.of_forall fun n X => le_rfl)
    (hpos.mono fun n h X => gridMin_le_max h X)
  have a2 := count_limit h.dens hz' hl hG (fun n => gridMaxOf (ext f) (G n))
    (fun n => gridMax_measurable h.dens.cont n (G n)) (hpos.mono fun n h X => gridMin_le_max h X)
    (Eventually.of_forall fun n X => le_rfl)
  simp only [gridMin_ext, gridMax_ext, h.law_ext] at a1 a2
  exact ⟨a1, a2⟩

end OracleCount.GridGeneral
