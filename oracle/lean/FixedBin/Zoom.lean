module

public import FixedBin.Events
public import FixedBin.Center
public import HistogramAIC.Clock
import FixedBin.Cone
import FixedBin.Comparison
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! # Local process and independent center comparison

See oracle/note/fixed-bin/README.md, “Removing dependence on the selector”.
For one local window we delete the increments inside the window from the
center comparison. All remaining increments are independent of the window.
The sign agrees with the full comparison with probability tending to one. -/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin
open HistogramAIC.Linear (Pair W law W_mean W_meas W_cov kernel gp sameGP)

namespace Zoom

def clip (R u : ℝ) := max (-R) (min u R)
def clock (q r R u : ℝ) := (q + r * clip R u).toNNReal

variable {q r R : ℝ}

private theorem clip_mem (hR : 0 < R) (u : ℝ) : clip R u ∈ Icc (-R) R :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private theorem clock_mem (hr : 0 < r) (hR : 0 < R) (q u : ℝ) :
    clock q r R u ∈ Icc (q-r*R).toNNReal (q+r*R).toNNReal := by
  obtain ⟨h₁,h₂⟩ := clip_mem hR u
  exact ⟨Real.toNNReal_mono (by nlinarith), Real.toNNReal_mono (by nlinarith)⟩

private theorem clock_min (hr : 0 < r) (hq : 0 ≤ q-r*R) {x y : ℝ}
    (hx : -R ≤ x) (hy : -R ≤ y) :
    (↑(min (q + r*x).toNNReal (q + r*y).toNNReal) : ℝ) = q + r*min x y := by
  have hm : Monotone (fun t => q + r*t) :=
    fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left h hr.le)
  rw [NNReal.coe_min, Real.coe_toNNReal _ (by nlinarith : 0 ≤ q + r*x),
    Real.coe_toNNReal _ (by nlinarith : 0 ≤ q + r*y)]
  exact hm.map_min.symm

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

def localPath (B : ℝ≥0 → Ω → ℝ) (q r R : ℝ) (ω : Ω) (u : ℝ) :=
  (√r)⁻¹ * (B (clock q r R u) ω - B q.toNNReal ω)

private theorem local_meas (hm : ∀ t, Measurable (B t)) (q r R : ℝ) :
    Measurable (localPath B q r R) :=
  Measurable.of_eval fun _ => measurable_const.mul ((hm _).sub (hm _))

private theorem local_law (hb : IsPreBrownianReal B μ) (hm : ∀ t, Measurable (B t))
    (hr : 0 < r) (hR : 0 < R) (hq : 0 ≤ q-r*R) :
    μ.map (localPath B q r R) = law.map (fun p u => W p (clip R u)) := by
  refine sameGP (local_meas hm _ _ _) (Measurable.of_eval fun _ => W_meas _)
    ?_ (gp.comp_right (clip R)) ?_ ?_
  · apply hb.isGaussianProcess.of_isGaussianProcess
    intro u
    exact ⟨{clock q r R u, q.toNNReal},
      { toFun x := (√r)⁻¹ * (x ⟨clock q r R u, by simp⟩ - x ⟨q.toNNReal, by simp⟩)
        map_add' := by intros; simp; ring
        map_smul' := by intros; simp; ring }, fun _ => rfl⟩
  · intro t
    unfold localPath
    rw [integral_const_mul, integral_sub (hb.integrable_eval _) (hb.integrable_eval _),
      hb.integral_eval, hb.integral_eval, W_mean]
    ring
  · intro x y
    have := hb.isGaussianProcess.isProbabilityMeasure
    have h (t : ℝ≥0) := (hb.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    unfold localPath
    rw [covariance_const_mul_left, covariance_const_mul_right, W_cov, kernel]
    change (√r)⁻¹ * ((√r)⁻¹ * cov[B (clock q r R x) - B q.toNNReal,
      B (clock q r R y) - B q.toNNReal; μ]) = _
    rw [covariance_sub_sub (h _) (h _) (h _) (h _)]
    simp only [hb.covariance_eval, clock]
    have hzero : -R ≤ 0 := by linarith
    have hxy := clock_min hr hq (clip_mem hR x).1 (clip_mem hR y).1
    have hx := clock_min hr hq (clip_mem hR x).1 hzero
    have hy := clock_min hr hq hzero (clip_mem hR y).1
    simp only [mul_zero, add_zero] at hx hy
    rw [hxy, hx, hy, min_self, Real.coe_toNNReal _ (by nlinarith : 0 ≤ q),
      ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hr.le]
    field_simp
    ring

private def trim (l h t : ℝ≥0) := max l (min t h)

/-- The path is constant over [l, h], and preserves every increment outside. -/
private def deleted (B : ℝ≥0 → Ω → ℝ) (l h : ℝ≥0) (ω : Ω) (t : ℝ≥0) :=
  B t ω - (B (trim l h t) ω - B l ω)

private theorem deleted_meas (hm : ∀ t, Measurable (B t)) (l h : ℝ≥0) :
    Measurable (deleted B l h) :=
  Measurable.of_eval fun _ => (hm _).sub ((hm _).sub (hm _))

private theorem deleted_cov (hb : IsPreBrownianReal B μ) {l h x : ℝ≥0}
    (hx : x ∈ Icc l h) (t : ℝ≥0) :
    cov[fun ω => deleted B l h ω t, B x; μ] = ↑(min t l) := by
  have := hb.isGaussianProcess.isProbabilityMeasure
  have hm (s) := (hb.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  change cov[B t - (B (trim l h t) - B l), B x; μ] = _
  rw [covariance_sub_left (hm _) ((hm _).sub (hm _)) (hm _),
    covariance_sub_left (hm _) (hm _) (hm _), hb.covariance_eval, hb.covariance_eval,
    hb.covariance_eval, min_eq_left hx.1]
  rcases le_total t l with htl|hlt
  · rw [show trim l h t = l by exact max_eq_left ((min_le_left _ _).trans htl),
      min_eq_left hx.1, min_eq_left htl, min_eq_left (htl.trans hx.1)]
    ring
  · rw [trim, max_eq_right (le_min hlt (hx.1.trans hx.2)), min_assoc, min_eq_right hx.2,
      min_eq_right hlt]
    ring

private theorem deleted_indep (hb : IsPreBrownianReal B μ) (hm : ∀ t, Measurable (B t))
    (hr : 0 < r) (hR : 0 < R) (q : ℝ) :
    IndepFun (deleted B (q-r*R).toNNReal (q+r*R).toNNReal) (localPath B q r R) μ := by
  let l := (q-r*R).toNNReal
  let h := (q+r*R).toNNReal
  let X := fun t ω => deleted B l h ω t
  let Y := fun u ω => localPath B q r R ω u
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero (X := X) (Y := Y) ?_
    (fun t => ((measurable_pi_apply t).comp (deleted_meas hm l h)).aemeasurable)
    (fun u => ((measurable_pi_apply u).comp (local_meas hm q r R)).aemeasurable) ?_
  · apply hb.isGaussianProcess.of_isGaussianProcess
    rintro (t | u)
    · exact ⟨{t, trim l h t, l},
        { toFun x := x ⟨t,by simp⟩ - (x ⟨trim l h t,by simp⟩ - x ⟨l,by simp⟩)
          map_add' := by intros; simp; ring
          map_smul' := by intros; simp; ring }, fun _ => rfl⟩
    · exact ⟨{clock q r R u, q.toNNReal},
        { toFun x := (√r)⁻¹ * (x ⟨clock q r R u, by simp⟩ - x ⟨q.toNNReal, by simp⟩)
          map_add' := by intros; simp; ring
          map_smul' := by intros; simp; ring }, fun _ => rfl⟩
  · intro t u
    have := hb.isGaussianProcess.isProbabilityMeasure
    have hq : q.toNNReal ∈ Icc l h :=
      ⟨Real.toNNReal_mono (by nlinarith), Real.toNNReal_mono (by nlinarith)⟩
    have h₂ (t) := (hb.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    have ht : MemLp (X t) 2 μ := (h₂ t).sub ((h₂ (trim l h t)).sub (h₂ l))
    unfold Y localPath
    rw [covariance_const_mul_right, covariance_fun_sub_right ht (h₂ _) (h₂ _)]
    unfold X l h
    rw [deleted_cov hb (clock_mem hr hR q u), deleted_cov hb hq, sub_self, mul_zero]

private lemma center_meas : Measurable centerDiff := by
  unfold centerDiff Penalised.bridgeAt
  fun_prop

private lemma center_error {U V : ℝ≥0 → ℝ} {C : ℝ}
    (h : ∀ t, |U t - V t| ≤ C) : |centerDiff U - centerDiff V| ≤ 8*C := by
  let G := fun (t : ℝ) (X : ℝ≥0 → ℝ) => slope t * Penalised.bridgeAt X (F t)
  have hG (t : ℝ) (ht : t ∈ cuts) : |G t U - G t V| ≤ 2 * (C + C) := by
    have hs : |slope t| ≤ 2 := abs_le.mpr ⟨(slope_bounds ht).1, by linarith [(slope_bounds ht).2]⟩
    unfold G Penalised.bridgeAt
    rw [← mul_sub, abs_mul, sub_sub_sub_comm, ← mul_sub]
    refine mul_le_mul hs ((abs_sub _ _).trans (add_le_add (h _) ?_)) (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_of_nonneg (F_mem ht).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (F_mem ht).2).trans (h _)
  change |G first U - G second U - (G first V - G second V)| ≤ _
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (hG first (center_mem (.inl rfl)))
    (hG second (center_mem (.inr rfl)))).trans_eq (by ring))

omit [MeasurableSpace Ω] in
private lemma deleted_error {L : ℝ} (hL : 0 < L) (hr : 0 < r) (hR : 0 < R)
    (hq : 0 ≤ q-r*R) {ω : Ω}
    (hc : ∀ t : ℝ≥0, |B t ω - B q.toNNReal ω| ≤ √r * (1 + L * (|(t:ℝ) - (q.toNNReal:ℝ)| / r))) :
    |centerDiff (deleted B (q-r*R).toNNReal (q+r*R).toNNReal ω) -
      centerDiff (B · ω)| ≤ 16 * √r * (1 + L*R) := by
  let l := (q-r*R).toNNReal
  let h := (q+r*R).toNNReal
  have hlh : l ≤ h := Real.toNNReal_mono (by nlinarith)
  have hb (x : ℝ≥0) (hx : x ∈ Icc l h) :
      |B x ω - B q.toNNReal ω| ≤ √r * (1 + L*R) := by
    have h₁ := NNReal.coe_le_coe.mpr hx.1
    have h₂ := NNReal.coe_le_coe.mpr hx.2
    unfold l at h₁
    unfold h at h₂
    rw [Real.coe_toNNReal _ hq] at h₁
    rw [Real.coe_toNNReal _ (by nlinarith : 0 ≤ q+r*R)] at h₂
    refine (hc x).trans ?_
    rw [Real.coe_toNNReal _ (by nlinarith : 0 ≤ q)]
    have hdiv : |(x:ℝ) - q| / r ≤ R := by
      rw [div_le_iff₀ hr, abs_le]
      constructor <;> nlinarith
    gcongr
  have hu (t : ℝ≥0) : |deleted B l h ω t - B t ω| ≤ 2 * (√r * (1 + L*R)) := by
    have ht : trim l h t ∈ Icc l h := ⟨le_max_left _ _, max_le hlh (min_le_right _ _)⟩
    unfold deleted
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, two_mul]
    exact (abs_sub_le _ (B q.toNNReal ω) _).trans
      (add_le_add (hb _ ht) (by rw [abs_sub_comm]; exact hb l ⟨le_rfl, hlh⟩))
  exact (center_error (U := deleted B l h ω) (V := (B · ω)) hu).trans_eq (by ring)

private lemma sign_bound [IsProbabilityMeasure μ] {G H : Ω → ℝ}
    (hg : Measurable G) (hh : Measurable H) {ε z : ℝ} (he : 0 < ε) (hz : 0 < z)
    (hp : 1/2 - ε/4 ≤ μ.real {ω | z < G ω})
    (hn : 1/2 - ε/4 ≤ μ.real {ω | G ω < -z})
    (hd : μ.real {ω | z < |H ω - G ω|} ≤ ε/4) :
    |μ.real {ω | 0 < H ω} - 1/2| ≤ ε ∧
    μ.real {ω | ¬(0 < H ω ↔ 0 < G ω)} ≤ ε := by
  let D := {ω | z < |H ω - G ω|}
  let E := {ω | 0 < H ω}
  let A := {ω | z < G ω}
  let C := {ω | G ω < -z}
  have hm : MeasurableSet E := measurableSet_lt measurable_const hh
  have ha : MeasurableSet A := measurableSet_lt measurable_const hg
  have hc : MeasurableSet C := measurableSet_lt hg measurable_const
  have hpos (ω : Ω) (hw : ω ∉ D) (hw' : ω ∈ A) : ω ∈ E := by
    have hd' := abs_le.mp (le_of_not_gt (show ¬ z < |H ω - G ω| from hw))
    change z < G ω at hw'
    change 0 < H ω
    linarith
  have hneg (ω : Ω) (hw : ω ∉ D) (hw' : ω ∈ C) : ω ∈ Eᶜ := by
    have hd' := abs_le.mp (le_of_not_gt (show ¬ z < |H ω - G ω| from hw))
    change G ω < -z at hw'
    change ¬ 0 < H ω
    linarith
  change 1/2 - ε/4 ≤ μ.real A at hp
  change 1/2 - ε/4 ≤ μ.real C at hn
  change μ.real D ≤ ε/4 at hd
  constructor
  · have h₁ : A ⊆ D ∪ E := fun ω hw => or_iff_not_imp_left.mpr (fun h => hpos ω h hw)
    have h₂ : C ⊆ D ∪ Eᶜ := fun ω hw => or_iff_not_imp_left.mpr (fun h => hneg ω h hw)
    have h₃ := (measureReal_mono (μ := μ) h₁).trans (measureReal_union_le _ _)
    have h₄ := (measureReal_mono (μ := μ) h₂).trans (measureReal_union_le _ _)
    rw [measureReal_compl hm, probReal_univ] at h₄
    change |μ.real E - 1/2| ≤ ε
    rw [abs_le]
    constructor <;> linarith
  · have hdis : Disjoint A C := Set.disjoint_left.mpr fun ω h₁ h₂ => by
      change z < G ω at h₁
      change G ω < -z at h₂
      linarith
    have hs : {ω | ¬(0 < H ω ↔ 0 < G ω)} ⊆ D ∪ (A ∪ C)ᶜ := by
      intro ω h
      refine or_iff_not_imp_left.mpr ?_
      intro hw hw'
      apply h
      rcases hw' with h₁|h₂
      · exact iff_of_true (hpos ω hw h₁) (hz.trans h₁)
      · exact iff_of_false (hneg ω hw h₂) (not_lt.mpr (le_trans (show G ω < -z from h₂).le
          (neg_nonpos.mpr hz.le)))
    refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
    rw [measureReal_compl (ha.union hc), measureReal_union hdis hc, probReal_univ]
    linarith

end Zoom

open Zoom

/-- On every fixed rescaled window, the score comparison can be replaced by
a sign event independent of the local Brownian increments, with arbitrarily
small probability of disagreement. The event favors the first cut. -/
theorem zoom {s : ℝ} (hs : s = first ∨ s = second) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}, IsBrownianReal B μ →
      ∃ (Y : Ω → ℝ → ℝ) (E : Set Ω), Measurable Y ∧ MeasurableSet E ∧
        μ.map Y = law.map (fun p u => W p (max (-R) (min u R))) ∧
        IndepFun (E.indicator fun _ => (1:ℝ)) Y μ ∧
        |μ.real E - 1/2| ≤ ε ∧ μ.real {ω | ¬(ω ∈ E ↔ 0 < centerDiff (B · ω))} ≤ ε ∧
        ∀ᵐ ω ∂μ, ∀ u : ℝ, |u| ≤ R →
          Y ω u = (B (F s + radius n s * u).toNNReal ω - B (F s).toNNReal ω) / √(radius n s) := by
  have hp : 0 < ε/4 := by positivity
  obtain ⟨z,hz,hodds⟩ := center_odds hp
  obtain ⟨L,hL,hcone⟩ := cone hp (zero_lt_one : (0:ℝ) < 1)
  have hq : 0 < F s := by
    rcases hs with rfl|rfl
    · exact center_times.1
    · exact center_times.1.trans center_times.2.1
  have h₀ : Tendsto (fun n => radius n s) atTop (𝓝 0) := scale_zero (order_ge s)
  have h₁ : Tendsto (fun n => radius n s * R) atTop (𝓝 0) := by
    simpa using h₀.mul_const R
  have h₂ : Tendsto (fun n => 16 * √(radius n s) * (1 + L*R)) atTop (𝓝 0) := by
    simpa using (h₀.sqrt.const_mul 16).mul_const (1 + L*R)
  filter_upwards [eventually_ge_atTop 1, h₁.eventually_lt_const hq,
    h₂.eventually_lt_const hz] with n hn hqr herr
  intro Ω m μ hμ B hb
  obtain ⟨V,hV,hm,hc,_,heq⟩ := version hb
  have hB : IsBrownianReal V μ := ⟨hV,ae_of_all _ hc⟩
  let q := F s
  let r := radius n s
  let D := deleted V (q-r*R).toNNReal (q+r*R).toNNReal
  let G := fun ω => centerDiff (V · ω)
  let H := centerDiff ∘ D
  let E := {ω | 0 < H ω}
  have hr : 0 < r := scale_pos hn _
  have hqr' : 0 ≤ q-r*R := sub_nonneg.mpr hqr.le
  have hG : Measurable G := center_meas.comp (Measurable.of_eval hm)
  have hH : Measurable H := center_meas.comp (deleted_meas hm _ _)
  have hE : MeasurableSet E := measurableSet_lt measurable_const hH
  have hd : μ.real {ω | z < |H ω - G ω|} ≤ ε/4 := by
    refine (measureReal_mono ?_).trans (hcone hB q.toNNReal r hr)
    intro ω hw
    by_contra hh
    have hcap : ∀ t : ℝ≥0, |V t ω - V q.toNNReal ω| ≤
        √r * (1 + L * (|(t:ℝ) - (q.toNNReal:ℝ)| / r)) :=
      fun t => le_of_not_gt (fun h => hh ⟨t,h⟩)
    exact (show z < |H ω - G ω| from hw).not_ge
      ((deleted_error hL hr hR hqr' hcap).trans herr.le)
  obtain ⟨hchance,hmiss⟩ := sign_bound hG hH hε hz (hodds hB).1 (hodds hB).2 hd
  refine ⟨localPath V q r R, E, local_meas hm _ _ _, hE, local_law hV hm hr hR hqr',
    ?_,hchance,?_,?_⟩
  · have hi := deleted_indep hV hm hr hR q
    have hsign : Measurable ({x | 0 < centerDiff x}.indicator (fun _ => (1:ℝ))) :=
      measurable_const.indicator (measurableSet_lt measurable_const center_meas)
    exact hi.comp hsign measurable_id
  · refine le_trans ?_ hmiss
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [heq] with ω hω
    change ¬(0 < H ω ↔ 0 < centerDiff (B · ω)) → ¬(0 < H ω ↔ 0 < G ω)
    rw [show G ω = centerDiff (B · ω) from congrArg centerDiff (funext hω)]
    exact id
  · filter_upwards [heq] with ω hω u hu
    have he : clip R u = u := by
      rw [clip,min_eq_left (abs_le.mp hu).2,max_eq_right (abs_le.mp hu).1]
    rw [localPath, clock, he, hω, hω, div_eq_inv_mul]

end OracleCount.FixedBin
