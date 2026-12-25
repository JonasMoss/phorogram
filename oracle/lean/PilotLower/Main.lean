module

public import GridPilot.Main
public import GridPilot.Slope
public import PilotFine.Kernel
public import PilotLower.Core

/-! # A pilot has at least the order of the oracle on fine grids

This is Theorem 2(a) of `oracle/notes/grid-pilots.md`, in the form "for each δ there is a constant c".
Let f be a density in H¹[0,1] with f > 0 and f not uniform. The slope of the error of a pilot is at
most r + a, where r is deterministic and a has one value for each dyadic block of length about
n^(-1/3) and may depend on the sample. If both are small in mean square, every best histogram for
the pilot on a grid with D n^(1/3) ≤ G ≤ E n^(3/4) cells has at least c n^(4/15) G^(1/5) occupied bins,
up to probability δ.

* `pilot_lower_all`: this bound, for all such pilots at once.
* `pilot_lower_probability`: Theorem 2(a) for sets of pilots, with limits zero.
* `condS_lower`: for condition (S), uniformly for all G from n^(1/3) to E n^(3/4).
* `condS_order`, `condS_vs_oracle`: with Theorem 2(b), the counts of the pilot and of f have the same
  order.
* `kernel_order`, `kernel_vs_oracle`: kernel estimates, with a bandwidth from the data.
* `kernel_lower_all`: the lower bound for all bandwidths of a range at once. -/

open MeasureTheory Set Filter Real OracleCount.Dyadic
open scoped Classical ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PilotLower
open GeneralPilot SharpRisk GridGeneral GridH1 PilotFine KernelSlope FrequencyRule
variable {f p r : ℝ → ℝ} {d : ℕ} {a : ℕ → ℝ}

/-- |r| on (0,1], and zero elsewhere. -/
def errOf (r : ℝ → ℝ) : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator fun x => |r x|

theorem errOf_nonneg (r : ℝ → ℝ) (x : ℝ) : 0 ≤ errOf r x :=
  indicator_nonneg (fun _ _ => abs_nonneg _) x

theorem errOf_sq (hr : MemLp r 2 unitVol) :
    SqInt (errOf r) ∧ ∫ x in (0:ℝ)..1, errOf r x ^ 2 = ∫ x in (0:ℝ)..1, r x ^ 2 := by
  have hint (φ : ℝ → ℝ) (hφ : IntegrableOn φ (Ioc 0 1)) (u v : ℝ) :
      IntervalIntegrable ((Ioc (0:ℝ) 1).indicator φ) volume u v :=
    (hφ.integrable_indicator measurableSet_Ioc).intervalIntegrable
  have h1 : IntegrableOn r (Ioc 0 1) := hr.integrable one_le_two
  have h2 : IntegrableOn (fun x => r x ^ 2) (Ioc 0 1) := hr.integrable_sq
  refine ⟨⟨hint _ h1.abs, fun u v => ?_⟩, ?_⟩
  · refine (hint _ h2 u v).congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [errOf, hx]
  · refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    simp only [errOf, indicator_of_mem hx, sq_abs]

/-- The step function may be replaced by its absolute value. -/
theorem _root_.OracleCount.PilotFine.SlopeNear.abs (hp : SlopeNear f p r d a) :
    SlopeNear f p r d fun i => |a i| :=
  ⟨hp.ac, hp.bound.mono fun _ hx => hx.trans (add_le_add le_rfl (le_abs_self _))⟩

/-- The error of the pilot moves by at most the integral of r + a. -/
theorem slopeNear_err (h : H1Density f) (hr : MemLp r 2 unitVol) (hp : SlopeNear f p r d a)
    (ha : ∀ i, 0 ≤ a i) : Err (ext f) (fun x => errOf r x + blockFun d a x) (ext p) := by
  have hs := (errOf_sq hr).1.add (blockFun_sqInt d a)
  have hpc := (hp.slopeBound h hr).1
  refine ⟨hpc, ?_, hs, fun x => add_nonneg (errOf_nonneg r x) (ha _)⟩
  intro x y hx hxy hy
  have hac : AbsolutelyContinuousOnInterval (fun y => p y - f y) 0 1 := hp.ac.fun_sub h.ac
  have hsub : uIcc x y ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy
  have hac' := hac.mono hsub
  simp only [ext_eq (f := p) ⟨hx.trans hxy, hy⟩, ext_eq (f := p) ⟨hx, hxy.trans hy⟩,
    ext_eq (f := f) ⟨hx.trans hxy, hy⟩, ext_eq (f := f) ⟨hx, hxy.trans hy⟩]
  rw [← hac'.integral_deriv_eq_sub]
  refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans ?_
  refine intervalIntegral.integral_mono_ae_restrict hxy
    hac'.intervalIntegrable_deriv.abs (hs.int x y) ?_
  have hb : ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 →
      |deriv (fun y => p y - f y) z| ≤ r z + blockFun d a z :=
    (ae_restrict_iff' measurableSet_Ioc).mp hp.bound
  have h0 : ∀ᵐ z : ℝ, z ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hb,
    ae_restrict_of_ae h0] with z hz h1 h4
  have hz' : z ∈ Icc (0:ℝ) 1 := Icc_subset_Icc hx hy hz
  have hz1 : z ∈ Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne hz'.1 h4.symm, hz'.2⟩
  have h5 := h1 hz1
  simp only [errOf, indicator_of_mem hz1]
  linarith [le_abs_self (r z)]

/-- **The lower bound for all pilots at once.** For a density f > 0 in H¹[0,1] that is not uniform,
and δ > 0, there are c > 0, D and ε > 0 such that for large n and every grid with
D n^(1/3) ≤ G ≤ E n^(3/4) the following holds. Let r be deterministic with ∫r² ≤ ε. Outside of a set
of probability δ, every best histogram on the grid has at least c n^(4/15) G^(1/5) occupied bins, for
all step functions a of mean square at most ε and all pilots p such that the slope of p - f is at
most r + a. The probability is an outer probability. -/
theorem pilot_lower_all (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (E : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c D ε : ℝ, 0 < c ∧ 1 ≤ D ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (n:ℝ)^(1/3:ℝ) ≤ 2^d →
    (2:ℝ)^d ≤ 2*(n:ℝ)^(1/3:ℝ) → ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
    ∀ r, MemLp r 2 unitVol → ∫ x in (0:ℝ)..1, r x ^ 2 ≤ ε →
    (iidLaw (densLaw f) n).real {X | ∃ a : ℕ → ℝ, ∃ p,
      ∑ i ∈ Finset.range (2^d), a i ^ 2 ≤ ε*2^d ∧ SlopeNear f p r d a ∧
      gridMinOf p G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ := by
  have := h.prob
  obtain ⟨lam, hf⟩ := h.posDens h0
  set Γ := ∫ x in (0:ℝ)..1, deriv f x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨x, hx, hx'⟩ := hne
  obtain ⟨c, D, ε, hc, hD, hε, hall⟩ := pilot_coarse hf ⟨x, hx, by rwa [ext_eq hx]⟩
    (le_max_right E 1) (show 0 ≤ 2*Γ+2 by positivity) hδ
  refine ⟨c, D, min ε 1, hc, hD, lt_min hε one_pos, ?_⟩
  filter_upwards [hall] with n hall d hd hd' G hG hGn r hr hrε
  obtain ⟨h1, h2⟩ := errOf_sq hr
  obtain ⟨h3, h4⟩ := slopeOf_sq h hr
  have hr1 := hrε.trans (min_le_right _ _)
  obtain ⟨W, hW, hWX⟩ := hall d hd hd' G hG
    (hGn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (errOf r) (slopeOf f r) h1 (errOf_nonneg r) (h2.le.trans (hrε.trans (min_le_left _ _)))
    h3 (h4.trans (by linarith))
  rw [h.law_ext] at hW
  refine (measureReal_mono ?_).trans hW
  rintro X ⟨a, p, ha, hp, hlt⟩ hXW
  have h5 := hWX X hXW (fun i => |a i|) (fun i => abs_nonneg _) (by
    simp only [sq_abs]
    exact ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))) (ext p)
    (slopeNear_err h hr hp.abs fun i => abs_nonneg _) (hp.abs.slopeBound h hr).2
  rw [(ext_counts p n G).1] at h5
  exact absurd hlt (not_lt.mpr h5)

/-- **Theorem 2(a) for sets of pilots.** `pil n X` is a set of pilots that may depend on the sample.
The slope of the error of each pilot is at most rₙ + aₙ, with rₙ deterministic and ∫rₙ² → 0, and aₙ a
step function on dyadic blocks of length about n^(-1/3) whose mean square tends to zero in
probability. For each δ there are c > 0 and D such that for large n, uniformly for
D n^(1/3) ≤ G ≤ E n^(3/4), all best histograms for all these pilots have at least
c n^(4/15) G^(1/5) occupied bins, up to probability δ. -/
theorem pilot_lower_probability {pil : ∀ n : ℕ, (Fin n → ℝ) → Set (ℝ → ℝ)} {rn : ℕ → ℝ → ℝ}
    {dn : ℕ → ℕ} {an : ∀ n : ℕ, (Fin n → ℝ) → ℕ → ℝ} (h : H1Density f)
    (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (E : ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    (hr : ∀ n, MemLp (rn n) 2 unitVol)
    (hr0 : Tendsto (fun n => ∫ x in (0:ℝ)..1, rn n x ^ 2) atTop (𝓝 0))
    (ha : ∀ η : ℝ, 0 < η → Tendsto (fun n => (iidLaw (densLaw f) n).real
      {X | ¬ (∑ i ∈ Finset.range (2^dn n), an n X i ^ 2 ≤ η*2^dn n ∧
        ∀ p ∈ pil n X, SlopeNear f p (rn n) (dn n) (an n X))}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (iidLaw (densLaw f) n).real
        {X | ∃ p ∈ pil n X, gridMinOf p G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ := by
  have := h.prob
  obtain ⟨c, D, ε, hc, hD, hε, hall⟩ := pilot_lower_all h h0 hne E (half_pos hδ)
  refine ⟨c, D, hc, hD, ?_⟩
  filter_upwards [hall, hd, hr0.eventually_le_const hε,
    (ha ε hε).eventually_le_const (half_pos hδ)] with n hall hd hrε h1 G hG hGn
  have h2 := hall (dn n) hd.1 hd.2 G hG hGn (rn n) (hr n) hrε
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq (by ring)))
  rintro X ⟨p, hp, hlt⟩
  by_contra hn
  obtain ⟨h3, h4⟩ := not_or.mp hn
  obtain ⟨h5, h6⟩ := not_not.mp h3
  exact h4 ⟨an n X, p, h5, h6 p hp, hlt⟩

/-! ### Condition (S) -/

section condS
variable {dn : ℕ → ℕ} {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {rn : ℕ → ℝ → ℝ}
  {ν : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}

/-- Under condition (S) the total variation of the error tends to zero in probability. -/
theorem condS_consistent (h : H1Density f) (hS : CondS f g (fun n => 2^dn n) rn ν) :
    GridPilot.SlopeConsistent f g := by
  refine ⟨fun n X => ?_, fun η hη => ?_⟩
  · have := (hS.ac n X).continuousOn
    rwa [uIcc_of_le zero_le_one] at this
  · have h1 : ∀ᶠ n in atTop, ∫ x in (0:ℝ)..1, rn n x ^ 2 ≤ η^2/4 :=
      hS.r_lim.eventually_le_const (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hS.small (η^2/4) (by positivity)) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [h1, hS.bound] with n hr hb
    refine measure_mono fun X (hX : ENNReal.ofReal η < _) => ?_
    change ENNReal.ofReal (η^2/4) < _
    by_contra! hn
    obtain ⟨h4, h5⟩ := blockSup_spec (by positivity) hn
    have hp : SlopeNear f (g n X) (rn n) (dn n) (blockSup (dn n) (ν n X)) := by
      refine ⟨hS.ac n X, ?_⟩
      filter_upwards [hb X, ae_restrict_mem measurableSet_Ioc] with x h6 h7
      exact h6.trans (add_le_add le_rfl (h5 x h7))
    have hs := errOf_sq (hS.r_l2 n)
    have hψ := hs.1.add (blockFun_sqInt (dn n) (blockSup (dn n) (ν n X)))
    have h8 := sq_add_le hs.1 (blockFun_sqInt (dn n) (blockSup (dn n) (ν n X)))
      (zero_le_one (α := ℝ))
    have h9 := blockFun_mean h4
    have hac : AbsolutelyContinuousOnInterval (fun y => g n X y - f y) 0 1 :=
      (hS.ac n X).fun_sub h.ac
    have h10 : ∫ x in (0:ℝ)..1, |deriv (fun y => g n X y - f y) x| ≤ η := by
      refine (intervalIntegral.integral_mono_ae_restrict zero_le_one
        hac.intervalIntegrable_deriv.abs (hψ.int 0 1) ?_).trans ?_
      · rw [← restrict_Ioc_eq_restrict_Icc]
        filter_upwards [hp.bound, ae_restrict_mem measurableSet_Ioc] with x h6 h7
        refine h6.trans (add_le_add ?_ le_rfl)
        simp only [errOf, indicator_of_mem h7]
        exact le_abs_self _
      · refine le_of_sq_le_sq ?_ hη.le
        refine (integral_cauchy zero_lt_one (hψ.int 0 1) (hψ.sq 0 1)).trans ?_
        rw [hs.2] at h8
        linarith
    exact absurd (hX.trans_le ((GridPilot.variation_le hac).trans (ENNReal.ofReal_le_ofReal h10)))
      (lt_irrefl _)

/-- Theorem 2(a) for condition (S), for G at least a large multiple of n^(1/3). -/
theorem condS_coarse (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (E : ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    (hS : CondS f g (fun n => 2^dn n) rn ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (sampleLaw f n).real
        {X | gridMinOf (g n X) G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ := by
  have := h.prob
  have key := pilot_lower_probability (pil := fun n X => {g n X}) (rn := rn) (dn := dn)
    (an := fun n X => blockSup (dn n) (ν n X)) h h0 hne E hd hS.r_l2 hS.r_lim (fun η hη => ?_) hδ
  · simpa only [mem_singleton_iff, exists_eq_left] using key
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hS.small η hη)
  rw [ENNReal.toReal_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h1
  filter_upwards [hS.bound] with n h1
  refine measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)
  by_contra h3
  obtain ⟨h4, h5⟩ := blockSup_spec hη.le (not_lt.mp h3)
  refine hX ⟨h4, fun p hp => ?_⟩
  rw [mem_singleton_iff.mp hp]
  refine ⟨hS.ac n X, ?_⟩
  filter_upwards [h1 X, ae_restrict_mem measurableSet_Ioc] with x h6 h7
  exact h6.trans (add_le_add le_rfl (h5 x h7))

/-- **Theorem 2(a) for condition (S)**, uniformly for n^(1/3) ≤ G ≤ E n^(3/4). For each δ there is
c > 0 such that for large n every best histogram for the pilot has at least c n^(4/15) G^(1/5)
occupied bins, up to probability δ. For G of order n^(1/3) this is Theorem 1 with the lower bound for
the oracle. -/
theorem condS_lower (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (E : ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    (hS : CondS f g (fun n => 2^dn n) rn ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (sampleLaw f n).real
        {X | gridMinOf (g n X) G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ := by
  have := h.prob
  obtain ⟨c₁, D, hc₁, hD, h1⟩ := condS_coarse h h0 hne E hd hS hδ
  obtain ⟨c₂, hc₂, h2⟩ := grid_lower_probability h h0 hne (half_pos hδ)
  have hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0 := by
    have : {x ∈ Icc (0:ℝ) 1 | f x = 0} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun hx => (h0 x hx).ne'
    rw [this, measure_empty]
  obtain ⟨Λ, hΛ, h3⟩ := GridPilot.pilot_uniform h (condS_consistent h hS) hz hne
  let ε := min (1/2) (δ/2)
  have hε : 0 < ε := lt_min (by norm_num) (half_pos hδ)
  have hT : ∀ᶠ n : ℕ in atTop, D ≤ (n:ℝ)^(5/12:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ⟨min c₁ (c₂/2), lt_min hc₁ (half_pos hc₂), ?_⟩
  filter_upwards [h1, h2, h3 ε hε, hΛ.eventually_ge_atTop D, hT, eventually_ge_atTop 1]
    with n h1 h2 h3 hΛn hT hn G hG hGn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  have hG0 : 0 < G := by exact_mod_cast hT0.trans_le hG
  set Jt := (n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)
  have hJ : 0 ≤ Jt := by positivity
  rcases le_total (D*(n:ℝ)^(1/3:ℝ)) G with hc | hc
  · refine (measureReal_mono fun X hX => ?_).trans (h1 G hc hGn)
    exact lt_of_lt_of_le hX (mul_le_mul_of_nonneg_right (min_le_left _ _) hJ)
  have hG34 : (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) := by
    calc (G:ℝ) ≤ D*(n:ℝ)^(1/3:ℝ) := hc
      _ ≤ (n:ℝ)^(5/12:ℝ)*(n:ℝ)^(1/3:ℝ) := by gcongr
      _ = _ := by rw [← rpow_add hn0]; norm_num
  have h4 := h3 G ((div_le_self hT0.le (hD.trans hΛn)).trans hG)
    (hc.trans (mul_le_mul_of_nonneg_right hΛn hT0.le))
  have h5 := ENNReal.toReal_le_of_le_ofReal hε.le h4
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h5 (h2 G hG hG34)).trans (by
      have : ε ≤ δ/2 := min_le_right _ _
      linarith)))
  intro X hX
  by_contra hno
  obtain ⟨h6, h7⟩ := not_or.mp hno
  have h7 : c₂*Jt ≤ gridMinOf f G X := not_lt.mp h7
  obtain ⟨B, _, hB, _, eB, _⟩ := counts_attained (g n X) X hG0
  obtain ⟨C, _, hC, _, eC, _⟩ := counts_attained f X hG0
  have h8 : |(occupied X B:ℝ) - occupied X C| ≤ ε*occupied X C := by
    by_contra hh
    exact h6 ⟨B, C, hB, hC, fun h => hh h.2⟩
  have hX : gridMinOf (g n X) G X < min c₁ (c₂/2)*Jt := hX
  have h9 := (abs_le.mp h8).1
  have h10 : ε*(occupied X C:ℝ) ≤ 1/2*occupied X C :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  have h11 : min c₁ (c₂/2)*Jt ≤ c₂/2*Jt := mul_le_mul_of_nonneg_right (min_le_right _ _) hJ
  rw [eB] at hX
  rw [eC] at h7
  linarith

/-- **The order of the counts of a pilot.** With probability as close to one as wanted, all best
histograms for the pilot have between c n^(4/15) G^(1/5) and C n^(4/15) G^(1/5) occupied bins. -/
theorem condS_order (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (E : ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    (hS : CondS f g (fun n => 2^dn n) rn ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (sampleLaw f n).real
        {X | ¬ (c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) ≤ gridMinOf (g n X) G X ∧
          gridMaxOf (g n X) G X ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)))} ≤ δ := by
  have := h.prob
  obtain ⟨c, hc, h1⟩ := condS_lower h h0 hne E hd hS (half_pos hδ)
  obtain ⟨C, hC, h2⟩ := condS_upper h h0 E hd hS (half_pos hδ)
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [h1, h2] with n h1 h2 G hG hGn
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (h1 G hG hGn) (h2 G hG hGn)).trans_eq (by ring)))
  intro X hX
  by_contra hno
  obtain ⟨h3, h4⟩ := not_or.mp hno
  exact hX ⟨not_lt.mp h3, not_lt.mp h4⟩

/-- The oracle is a pilot without error. -/
theorem condS_self (h : H1Density f) (J : ℕ → ℕ) :
    CondS f (fun _ _ => f) J (fun _ _ => 0) fun _ _ _ => 0 := by
  refine ⟨fun _ _ => h.ac, fun _ _ => le_rfl, fun _ => MemLp.zero', by simp, fun _ _ _ => le_rfl,
    Eventually.of_forall fun n X => ae_of_all _ fun x => by simp, fun η hη => ?_⟩
  simp [blockSq]

/-- **The pilot and the oracle have counts of the same order.** With probability as close to one as
wanted, the largest and the least count of the best histograms for the pilot and for f are all
within a constant factor of each other, uniformly for n^(1/3) ≤ G ≤ E n^(3/4). -/
theorem condS_vs_oracle (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (E : ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ))
    (hS : CondS f g (fun n => 2^dn n) rn ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (sampleLaw f n).real
        {X | ¬ (gridMaxOf f G X ≤ C*gridMinOf (g n X) G X ∧
          gridMaxOf (g n X) G X ≤ C*gridMinOf f G X)} ≤ δ := by
  have := h.prob
  obtain ⟨c₁, C₁, hc₁, hC₁, h1⟩ := condS_order h h0 hne E hd hS (half_pos hδ)
  obtain ⟨c₂, C₂, hc₂, hC₂, h2⟩ := condS_order h h0 hne E hd (condS_self h _) (half_pos hδ)
  refine ⟨C₂/c₁+C₁/c₂, by positivity, ?_⟩
  filter_upwards [h1, h2] with n h1 h2 G hG hGn
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (h1 G hG hGn) (h2 G hG hGn)).trans_eq (by ring)))
  intro X hX
  by_contra hno
  obtain ⟨h3, h4⟩ := not_or.mp hno
  obtain ⟨a1, a2⟩ := not_not.mp h3
  obtain ⟨b1, b2⟩ := not_not.mp h4
  set Jt := (n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)
  have key {c C C' m M : ℝ} (hc : 0 < c) (hC : 0 < C) (hC' : 0 < C') (hm : 0 ≤ m)
      (h5 : c*Jt ≤ m) (h6 : M ≤ C*Jt) : M ≤ (C/c+C')*m := by
    calc M ≤ C*Jt := h6
      _ = C/c*(c*Jt) := by field_simp
      _ ≤ C/c*m := by gcongr
      _ ≤ _ := by gcongr; linarith
  refine hX ⟨key hc₁ hC₂ (by positivity) (GridH1.counts_range _ G X).1 a1 b2, ?_⟩
  rw [add_comm]
  exact key hc₂ hC₁ (by positivity) (GridH1.counts_range _ G X).1 b1 a2

end condS

/-! ### Kernel pilots -/

section kernel
variable {b₁ b₂ : ℕ → ℝ} {bh : ∀ n : ℕ, (Fin n → ℝ) → ℝ}

theorem depth_seq : ∃ dn : ℕ → ℕ,
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ) ≤ 2^dn n ∧ (2:ℝ)^dn n ≤ 2*(n:ℝ)^(1/3:ℝ) := by
  have hdep (n : ℕ) : ∃ d : ℕ, 0 < n → (n:ℝ)^(1/3:ℝ) ≤ 2^d ∧ (2:ℝ)^d ≤ 2*(n:ℝ)^(1/3:ℝ) := by
    by_cases hn : 0 < n
    · obtain ⟨d, hd⟩ := exists_depth hn
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose dn hdn using hdep
  exact ⟨dn, (eventually_gt_atTop 0).mono fun n hn => hdn n hn⟩

variable (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
  (E : ℝ) (hb : ∀ n, 0 < b₁ n) (hb' : ∀ n, b₁ n ≤ b₂ n) (hb0 : Tendsto b₂ atTop (𝓝 0))
  (hnb : Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop) (hbh : ∀ n X, 0 < bh n X)
  (hr : Tendsto (fun n => sampleLaw f n {X | bh n X ∉ Icc (b₁ n) (b₂ n)}) atTop (𝓝 0))
include h h0 hne hb hb' hb0 hnb hbh hr

/-- **Kernel pilots on fine grids.** The bandwidth is any function of the sample that lies in [b₁,b₂]
with probability tending to one, where b₂ → 0 and n b₁³ → ∞. All best histograms for the kernel
estimate have between c n^(4/15) G^(1/5) and C n^(4/15) G^(1/5) occupied bins, uniformly for
n^(1/3) ≤ G ≤ E n^(3/4), up to probability δ. -/
theorem kernel_order {δ : ℝ} (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (sampleLaw f n).real
        {X | ¬ (c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) ≤ gridMinOf (kernelPilot (bh n X) X) G X ∧
          gridMaxOf (kernelPilot (bh n X) X) G X ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)))} ≤ δ := by
  obtain ⟨dn, hd⟩ := depth_seq
  obtain ⟨r, ν, hS⟩ := kernel_condS_data (J := fun n => 2^dn n) h hb hb' hb0 hnb one_pos
    (hd.mono fun n hn => by rw [one_mul]; push_cast; exact hn.1) hbh hr
  exact condS_order h h0 hne E hd hS hδ

/-- **The kernel pilot against the oracle.** The counts of the best histograms for the kernel
estimate and for f are within a constant factor of each other, up to probability δ. -/
theorem kernel_vs_oracle {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (sampleLaw f n).real
        {X | ¬ (gridMaxOf f G X ≤ C*gridMinOf (kernelPilot (bh n X) X) G X ∧
          gridMaxOf (kernelPilot (bh n X) X) G X ≤ C*gridMinOf f G X)} ≤ δ := by
  obtain ⟨dn, hd⟩ := depth_seq
  obtain ⟨r, ν, hS⟩ := kernel_condS_data (J := fun n => 2^dn n) h hb hb' hb0 hnb one_pos
    (hd.mono fun n hn => by rw [one_mul]; push_cast; exact hn.1) hbh hr
  exact condS_vs_oracle h h0 hne E hd hS hδ

omit hbh hr in
/-- **All bandwidths at once.** For G at least a large multiple of n^(1/3) the lower bound holds for
the kernel estimates with all bandwidths in [b₁,b₂] on one event. -/
theorem kernel_lower_all {δ : ℝ} (hδ : 0 < δ) :
    ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → (sampleLaw f n).real {X | ∃ b ∈ Icc (b₁ n) (b₂ n),
        gridMinOf (kernelPilot b X) G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ := by
  have := h.prob
  obtain ⟨dn, hd⟩ := depth_seq
  have hJ : ∀ᶠ n : ℕ in atTop, 1*(n:ℝ)^(1/3:ℝ) ≤ (2^dn n : ℕ) :=
    hd.mono fun n hn => by rw [one_mul]; push_cast; exact hn.1
  obtain ⟨⟨r, _, r2, r3, r4⟩, -⟩ := kernel_tight (J := fun n => 2^dn n) h hb hb' hb0 one_pos
    (hnb.eventually_ge_atTop 1) one_pos hJ
  have key := pilot_lower_probability
    (pil := fun n X => (fun b => kernelPilot b X) '' Icc (b₁ n) (b₂ n)) (rn := r) (dn := dn)
    (an := fun n X => blockSup (dn n) (noiseSup f (b₁ n) (b₂ n) X)) h h0 hne E hd r2 r3
    (fun η hη => ?_) hδ
  · simpa only [mem_image, exists_exists_and_eq_and] using key
  have h1 : Tendsto (fun n : ℕ => noiseC * (1 + 1 / ((1:ℝ) ^ 2 * 1 ^ 2)) * (1 / (n * b₁ n ^ 3)) / η)
      atTop (𝓝 0) := by
    have h2 := ((hnb.const_div_atTop 1).const_mul
      (noiseC * (1 + 1 / ((1:ℝ) ^ 2 * 1 ^ 2)))).div_const η
    rwa [mul_zero, zero_div] at h2
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h1
  filter_upwards [r4, eventually_gt_atTop 0, hJ, hnb.eventually_ge_atTop 1] with n h1 hn hJn hnn
  have hC := noiseC_pos
  have hq : 0 ≤ noiseC * (1 + 1 / ((1:ℝ) ^ 2 * 1 ^ 2)) * (1 / (n * b₁ n ^ 3)) := by
    have := hb n
    positivity
  obtain ⟨W, w1, w2, w3⟩ := noiseSup_mean h hn (hb n) (hb' n) (J := 2^dn n) (by positivity)
  have h2 : sampleLaw f n {X | ENNReal.ofReal η ≤ W X} ≤
      ENNReal.ofReal (noiseC * (1 + 1 / ((1:ℝ) ^ 2 * 1 ^ 2)) * (1 / (n * b₁ n ^ 3)) / η) := by
    refine (meas_ge_le_lintegral_div w1.aemeasurable (ENNReal.ofReal_pos.2 hη).ne'
      ENNReal.ofReal_ne_top).trans ?_
    rw [ENNReal.ofReal_div_of_pos hη]
    gcongr
    exact w3.trans (ENNReal.ofReal_le_ofReal
      (rate_le hn (hb n) one_pos one_pos le_rfl hnn hJn))
  refine (measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)).trans
    (ENNReal.toReal_le_of_le_ofReal (div_nonneg hq hη.le) h2)
  by_contra h3
  obtain ⟨h4, h5⟩ := blockSup_spec hη.le ((w2 X).trans (not_le.mp h3).le)
  refine hX ⟨h4, ?_⟩
  rintro _ ⟨b, hb1, rfl⟩
  have hb2 := (hb n).trans_le hb1.1
  refine ⟨kernelPilot_ac hb2 X, ?_⟩
  filter_upwards [h1 X, error_deriv h hb2 X, ae_restrict_mem measurableSet_Ioc] with x h6 h7 h8
  rw [h7]
  exact (h6 b hb1).trans (add_le_add le_rfl (h5 x h8))

end kernel

end OracleCount.PilotLower
