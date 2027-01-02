module
public import HistogramAIC.Peak
public import HistogramAIC.Clock
import Mathlib.Tactic

/-! The maximum of two-sided Brownian motion minus a parabola has no positive atom. The path is
split into an independent normal variable times min(|u|,1), and a remainder. Given the remainder,
a positive maximum increases strictly with the normal variable. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised.Local

def ramp (u : ℝ) : ℝ := min |u| 1
def tilt (p : Pair) : ℝ := (W p 1 + W p (-1))/2
def rest (p : Pair) (u : ℝ) : ℝ := W p u - ramp u * tilt p
def split (y : Pair × ℝ) (u : ℚ) : ℝ := rest y.1 u + ramp u/√2 * y.2
def top (v : ℚ → ℝ) : ℝ := ⨆ q : ℚ, v q - v 0 - (q:ℝ)^2/4

theorem ramp_zero : ramp 0 = 0 := by simp [ramp]
theorem ramp_nonneg (u : ℝ) : 0 ≤ ramp u := le_min (abs_nonneg _) zero_le_one
theorem ramp_le (u : ℝ) : ramp u ≤ 1 := min_le_right _ _

theorem kernel_ramp (u : ℝ) : (min (max u 0) (max 1 0) + min (max (-u) 0) (max (-1) 0)) +
    (min (max u 0) (max (-1) 0) + min (max (-u) 0) (max (- -1) 0)) = ramp u := by
  unfold ramp
  rcases le_total u 0 with h | h
  · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    norm_num
    exact h
  · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    norm_num
    exact h

theorem rest_meas (u : ℝ) : Measurable (fun p => rest p u) :=
  (W_meas u).sub (measurable_const.mul (((W_meas 1).add (W_meas (-1))).div_const 2))

theorem split_meas : Measurable split :=
  Measurable.of_eval fun u => ((rest_meas u).comp measurable_fst).add
    (measurable_const.mul measurable_snd)

theorem top_meas : Measurable top :=
  Measurable.iSup fun q => ((measurable_pi_apply q).sub (measurable_pi_apply 0)).sub_const _

theorem W_sq (u : ℝ) : MemLp (fun p => W p u) 2 law := (gp.hasGaussianLaw_eval u).memLp_two

theorem tilt_sq : MemLp tilt 2 law := by
  have h := ((W_sq 1).add (W_sq (-1))).const_mul (1/2)
  exact h.ae_eq (ae_of_all _ fun p => by simp [tilt]; ring)

theorem rest_sq (u : ℝ) : MemLp (fun p => rest p u) 2 law := (W_sq u).sub (tilt_sq.const_mul _)

theorem cov_tilt (u : ℝ) : cov[fun p => W p u, tilt; law] = ramp u/2 := by
  have e : tilt = fun p => (1/2:ℝ) * ((fun p => W p 1) + fun p => W p (-1)) p := by
    ext p; simp [tilt]; ring
  rw [e,covariance_const_mul_right,covariance_add_right (W_sq _) (W_sq _) (W_sq _),W_cov,W_cov,
    kernel_ramp]
  ring

theorem cov_tilt_self : cov[tilt, tilt; law] = 1/2 := by
  have e : tilt = fun p => (1/2:ℝ) * ((fun p => W p 1) + fun p => W p (-1)) p := by
    ext p; simp [tilt]; ring
  nth_rewrite 1 [e]
  rw [covariance_const_mul_left,covariance_add_left (W_sq _) (W_sq _) tilt_sq,cov_tilt,cov_tilt]
  norm_num [ramp]

theorem rest_cov (s t : ℝ) : cov[fun p => rest p s, fun p => rest p t; law] =
    cov[fun p => W p s, fun p => W p t; law] - ramp s * ramp t/2 := by
  have h (u : ℝ) : (fun p => rest p u) = (fun p => W p u) - fun p => ramp u * tilt p := rfl
  have hc (u : ℝ) := tilt_sq.const_mul (ramp u)
  rw [h,h,covariance_sub_left (W_sq _) (hc _) ((W_sq _).sub (hc _)),
    covariance_sub_right (W_sq _) (W_sq _) (hc _),covariance_sub_right (hc _) (W_sq _) (hc _),
    covariance_const_mul_right,covariance_const_mul_left,covariance_const_mul_left,
    covariance_const_mul_right,covariance_comm tilt (fun p => W p t),cov_tilt,cov_tilt,cov_tilt_self]
  ring

abbrev normal := gaussianReal 0 1

theorem split_gp : IsGaussianProcess (fun u y => split y u) (law.prod normal) where
  hasGaussianLaw I := by
    let l := fun p : Pair => I.restrict (fun u : ℚ => rest p u)
    let r := fun z : ℝ => I.restrict (fun u : ℚ => ramp u/√2 * z)
    have hl : Measurable l := Measurable.of_eval fun _ => rest_meas _
    have hr : Measurable r := Measurable.of_eval fun _ => measurable_const.mul measurable_id
    have g : IsGaussianProcess (fun (u : ℚ) p => rest p u) law := by
      apply gp.of_isGaussianProcess
      intro u
      exact ⟨{(u:ℝ),1,-1},
        { toFun y := y ⟨u,by simp⟩ - ramp u * ((y ⟨1,by simp⟩ + y ⟨-1,by simp⟩)/2)
          map_add' := by intros; simp; ring
          map_smul' := by intros; simp; ring }, by simp [rest,tilt]⟩
    have gl : HasGaussianLaw l law := g.hasGaussianLaw I
    have gr : HasGaussianLaw r normal := by
      let L : ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun u =>
        (ramp u/√2) • ContinuousLinearMap.id ℝ ℝ
      have h : HasGaussianLaw (fun z : ℝ => z) normal := ⟨aemeasurable_id,by
        change IsGaussian (normal.map id); rw [Measure.map_id]; infer_instance⟩
      exact h.map L
    have a : HasGaussianLaw (fun y : Pair × ℝ => l y.1) (law.prod normal) := by
      refine ⟨(hl.comp measurable_fst).aemeasurable,?_⟩
      change IsGaussian ((law.prod normal).map (l ∘ Prod.fst))
      rw [← Measure.map_map hl measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
      exact gl.isGaussian_map
    have b : HasGaussianLaw (fun y : Pair × ℝ => r y.2) (law.prod normal) := by
      refine ⟨(hr.comp measurable_snd).aemeasurable,?_⟩
      change IsGaussian ((law.prod normal).map (r ∘ Prod.snd))
      rw [← Measure.map_map hr measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
      exact gr.isGaussian_map
    exact iIndepFun.hasGaussianLaw_fun_add a b (indepFun_prod hl hr)

theorem split_mean (u : ℚ) : (∫ y, split y u ∂law.prod normal) = 0 := by
  have hz : Integrable (fun z : ℝ => z) normal := (memLp_id_gaussianReal 1).integrable le_rfl
  have ht : (∫ p, rest p u ∂law) = 0 := by
    have hi := (tilt_sq.integrable (by norm_num)).const_mul (ramp u)
    unfold rest
    rw [integral_sub ((W_sq _).integrable (by norm_num)) hi,integral_const_mul,W_mean]
    unfold tilt
    rw [integral_div,integral_add ((W_sq _).integrable (by norm_num))
      ((W_sq _).integrable (by norm_num)),W_mean,W_mean]
    simp
  unfold split
  rw [integral_add (((rest_sq u).integrable (by norm_num)).comp_fst _)
    ((hz.const_mul _).comp_snd _),integral_fun_fst (fun p => rest p u),
    integral_fun_snd (fun z : ℝ => ramp u/√2 * z),ht,integral_const_mul,integral_id_gaussianReal]
  simp

theorem split_cov (s t : ℚ) : cov[fun y => split y s, fun y => split y t; law.prod normal] =
    cov[fun p => W p s, fun p => W p t; law] := by
  have hz : MemLp (fun z : ℝ => z) 2 normal := memLp_id_gaussianReal 2
  have h (u : ℚ) : (fun y => split y u) =
    (fun p => rest p u) ∘ Prod.fst + (fun z : ℝ => ramp u/√2 * z) ∘ Prod.snd := rfl
  have i (u : ℚ) : MemLp ((fun p => rest p u) ∘ Prod.fst) 2 (law.prod normal) := (rest_sq u).comp_fst _
  have j (u : ℚ) : MemLp ((fun z : ℝ => ramp u/√2 * z) ∘ Prod.snd) 2 (law.prod normal) :=
    (hz.const_mul _).comp_snd _
  have hc (u v : ℚ) : cov[(fun p => rest p u) ∘ Prod.fst,
      (fun z : ℝ => ramp v/√2 * z) ∘ Prod.snd; law.prod normal] = 0 :=
    covariance_fst_snd_prod (rest_sq u) (hz.const_mul _)
  have h1 : cov[(fun p => rest p s) ∘ Prod.fst,(fun p => rest p t) ∘ Prod.fst; law.prod normal] =
      cov[fun p => rest p s,fun p => rest p t; law] := by
    rw [← covariance_map (rest_meas s).aestronglyMeasurable (rest_meas t).aestronglyMeasurable
      measurable_fst.aemeasurable,Measure.map_fst_prod,measure_univ,one_smul]
  have h2 : cov[(fun z : ℝ => ramp s/√2 * z) ∘ Prod.snd,(fun z : ℝ => ramp t/√2 * z) ∘ Prod.snd;
      law.prod normal] = ramp s * ramp t/2 := by
    rw [← covariance_map (by fun_prop) (by fun_prop)
      measurable_snd.aemeasurable,Measure.map_snd_prod,measure_univ,one_smul,
      covariance_const_mul_left,covariance_const_mul_right,covariance_self (by fun_prop)]
    have : Var[fun z : ℝ => z; normal] = 1 := by simp
    rw [this]
    have h2 := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    rw [mul_one,div_mul_div_comm,h2]
  rw [h,h,covariance_add_left (i _) (j _) ((i _).add (j _)),covariance_add_right (i _) (i _) (j _),
    covariance_add_right (j _) (i _) (j _),hc,covariance_comm (_ ∘ Prod.snd) (_ ∘ Prod.fst),
    hc,h1,h2,rest_cov]
  ring

theorem split_law : law.map (fun p (u : ℚ) => W p u) = (law.prod normal).map split := by
  refine sameGP (Measurable.of_eval fun u => W_meas u) split_meas ?_ split_gp ?_ ?_
  · exact gp.comp_right (fun u : ℚ => (u:ℝ))
  · intro u; rw [W_mean,split_mean]
  · intro s t; exact (split_cov s t).symm

/-- For a controlled path the rational maximum is the maximum. -/
theorem top_path {p : Pair} (h : Controlled p) : top (fun u => W p u) = peak p := by
  have hb := peak_bdd h
  have hb' : BddAbove (range fun q : ℚ => W p q - W p 0 - (q:ℝ)^2/4) :=
    hb.mono (by rintro _ ⟨q,rfl⟩; exact ⟨q,rfl⟩)
  unfold top peak
  simp only [Rat.cast_zero]
  refine le_antisymm (ciSup_le fun q => le_ciSup hb (q:ℝ)) (ciSup_le fun u => ?_)
  refine le_of_forall_lt fun y hy => ?_
  have hc : Continuous fun u => W p u - W p 0 - u^2/4 :=
    ((W_cont p).sub continuous_const).sub (by fun_prop)
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open (hc.isOpen_preimage _ isOpen_Ioi) ⟨u,hy⟩
  exact lt_of_lt_of_le hq (le_ciSup hb' q)

/-- Given the remainder, at most one value of the normal variable gives the maximum a > 0. -/
theorem top_unique {p : Pair} (h : Controlled p) {a : ℝ} (ha : 0 < a) :
    {z : ℝ | top (split (p,z)) = a}.Subsingleton := by
  have key {z z' : ℝ} (hz : top (split (p,z)) = a) (hz' : top (split (p,z')) = a) : ¬ z < z' := by
    intro hlt
    have h2 : (0:ℝ) < √2 := by positivity
    let H := fun z (u : ℝ) => rest p u + ramp u/√2 * z - (rest p 0 + ramp 0/√2 * z) - u^2/4
    have hr : Continuous ramp := by unfold ramp; fun_prop
    have hc : Continuous (H z) := by
      have : Continuous (rest p) := (W_cont p).sub (hr.mul continuous_const)
      unfold H; fun_prop
    have hH (z : ℝ) : top (split (p,z)) = ⨆ q : ℚ, H z q := by simp [top,split,H]
    have hb (z : ℝ) : BddAbove (range fun q : ℚ => H z q) := by
      refine ⟨bound p + |tilt p| + |z|,?_⟩
      rintro _ ⟨q,rfl⟩
      have h1 := (abs_le.mp (h q)).2
      have h3 : |ramp q * tilt p| ≤ |tilt p| := by
        rw [abs_mul,abs_of_nonneg (ramp_nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (ramp_le _)
      have h4 : |ramp q/√2 * z| ≤ |z| := by
        rw [abs_mul,abs_of_nonneg (div_nonneg (ramp_nonneg _) h2.le)]
        refine mul_le_of_le_one_left (abs_nonneg _) ((div_le_one h2).mpr ((ramp_le _).trans ?_))
        exact Real.one_le_sqrt.mpr (by norm_num)
      simp only [H,rest,ramp_zero,zero_div,zero_mul]
      linarith [(abs_le.mp h3).1,(abs_le.mp h4).2,sq_nonneg (q:ℝ)]
    have h0 : H z 0 = 0 := by simp [H]
    obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp
      (hc.continuousAt.eventually_lt_const (show H z 0 < a/2 by rw [h0]; linarith))
    let c := min d 1/√2 * (z'-z)
    have hcp : 0 < c := mul_pos (div_pos (lt_min hd one_pos) h2) (sub_pos.mpr hlt)
    obtain ⟨q,hq⟩ := exists_lt_of_lt_ciSup
      (show max (a/2) (a-c) < ⨆ q : ℚ, H z q by rw [← hH,hz]; exact max_lt (by linarith) (by linarith))
    have hq1 : d ≤ |(q:ℝ)| := by
      by_contra! hn
      exact (hd' (y := (q:ℝ)) (by rw [Real.dist_eq,sub_zero]; exact hn)).not_gt ((le_max_left _ _).trans_lt hq)
    have h5 : H z' q = H z q + ramp q/√2*(z'-z) := by simp only [H,ramp_zero]; ring
    have h6 : c ≤ ramp q/√2*(z'-z) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_min_right _ hq1) h2.le)
        (sub_nonneg.mpr hlt.le)
    have h7 := le_ciSup (hb z') q
    rw [← hH,hz',h5] at h7
    linarith [(le_max_right (a/2) (a-c)).trans_lt hq]
  intro z hz z' hz'
  exact le_antisymm (not_lt.mp (key hz' hz)) (not_lt.mp (key hz hz'))

/-- The Brownian maximum equals any given positive number with probability zero. -/
theorem peak_ne {a : ℝ} (ha : 0 < a) : ∀ᵐ p ∂law, peak p ≠ a := by
  have hs : MeasurableSet {v : ℚ → ℝ | top v = a} := top_meas (measurableSet_singleton a)
  have h0 : (law.prod normal) (split ⁻¹' {v | top v = a}) = 0 := by
    rw [Measure.measure_prod_null (split_meas hs)]
    filter_upwards [W_bound] with p hp
    have : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
    exact (top_unique hp ha).measure_zero _
  have h1 : law ((fun p (u : ℚ) => W p u) ⁻¹' {v | top v = a}) = 0 := by
    have hm : Measurable (fun p (u : ℚ) => W p u) := Measurable.of_eval fun u => W_meas u
    rw [← Measure.map_apply hm hs,split_law,
      Measure.map_apply split_meas hs,h0]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1,W_bound] with p hp hb he
  exact hp ((top_path hb).trans he)

end OracleCount.HistogramAIC.Linear
