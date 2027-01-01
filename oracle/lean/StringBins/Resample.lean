import StringShare.Third
import Mathlib.Tactic

/-! # A new increment for the two-sided Brownian motion

`ramp a b` is 0 before a and rises by b-a on [a,b], up to a constant. The path minus its share of the
ramp does not depend on the increment w(b) - w(a). So one can replace this increment by that of an
independent path without changing the law (`res_law`). If a multiple of the ramp is added to the path,
the new law has a density (`shift_lint`). -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringBins
open StringShare
open OracleCount.Penalised.Local (Path)

variable {a b ε : ℝ} {w : Path}

/-- 0 before a, slope 1 on [a,b], constant after b, and 0 at 0. -/
def ramp (a b : ℝ) : Path := ⟨fun t => (|t-a| - |t-b| + |b| - |a|)/2, by fun_prop⟩

/-- The increment on [a,b]. -/
def inc (a b : ℝ) (w : Path) : ℝ := w b - w a

theorem ramp_apply (a b t : ℝ) : ramp a b t = (|t-a| - |t-b| + |b| - |a|)/2 := rfl

theorem inc_ramp (hab : a < b) : inc a b (ramp a b) = b - a := by
  simp only [inc, ramp_apply, sub_self, abs_zero]
  rw [abs_of_pos (sub_pos.2 hab), abs_of_neg (sub_neg.2 hab)]; ring

theorem inc_meas (a b : ℝ) : Measurable (inc a b) := (ev b).sub (ev a)

theorem inc_gauss (a b : ℝ) : HasGaussianLaw (inc a b) motion := motion_gauss.hasGaussianLaw_fun_sub

theorem inc_L2 (a b : ℝ) : MemLp (inc a b) 2 motion := (inc_gauss a b).memLp_two

theorem inc_mean (a b : ℝ) : ∫ w, inc a b w ∂motion = 0 := by
  unfold inc
  rw [integral_sub ((L2 _).integrable one_le_two) ((L2 _).integrable one_le_two), motion_mean,
    motion_mean, sub_zero]

theorem cov_inc (a b t : ℝ) : cov[fun w : Path => w t, inc a b; motion] = ramp a b t := by
  change cov[fun w : Path => w t, fun w => w b - w a; motion] = _
  rw [covariance_fun_sub_right (L2 _) (L2 _) (L2 _), motion_cov, motion_cov, ramp_apply]
  unfold K; ring

theorem inc_var (hab : a < b) : cov[inc a b, inc a b; motion] = b - a := by
  change cov[fun w : Path => w b - w a, inc a b; motion] = _
  rw [covariance_fun_sub_left (L2 _) (L2 _) (inc_L2 a b), cov_inc, cov_inc]
  exact inc_ramp hab

theorem inc_law (hab : a < b) : motion.map (inc a b) = gaussianReal 0 (b-a).toNNReal := by
  rw [(inc_gauss a b).map_eq_gaussianReal, inc_mean, ← covariance_self (inc_gauss a b).aemeasurable,
    inc_var hab]

/-- The path w with the increment x on [a,b]. -/
def put (a b : ℝ) (w : Path) (x : ℝ) : Path := w + ((x - inc a b w)/(b-a)) • ramp a b

theorem put_apply (w : Path) (x t : ℝ) : put a b w x t = w t + (x - inc a b w)/(b-a) * ramp a b t := rfl

theorem put_inc (hab : a < b) (w : Path) (x : ℝ) : inc a b (put a b w x) = x := by
  have h := inc_ramp hab
  have h1 : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have e : inc a b (put a b w x) = inc a b w + (x - inc a b w)/(b-a) * inc a b (ramp a b) := by
    simp only [inc, put_apply]; ring
  rw [e, h]; field_simp; ring

theorem put_shift (hab : a < b) (w : Path) (x : ℝ) :
    put a b w x + ε • ramp a b = put a b w (x + ε*(b-a)) := by
  have h1 : b - a ≠ 0 := (sub_pos.2 hab).ne'
  ext t
  change w t + (x - inc a b w)/(b-a) * ramp a b t + ε*ramp a b t =
    w t + (x + ε*(b-a) - inc a b w)/(b-a) * ramp a b t
  field_simp; ring

theorem put_meas (a b : ℝ) : Measurable fun p : Path × ℝ => put a b p.1 p.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h1 : Measurable fun p : Path × ℝ => inc a b p.1 := (inc_meas a b).comp measurable_fst
  exact ((ev t).comp measurable_fst).add (((measurable_snd.sub h1).div_const _).mul_const _)

section
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A B : ι → Ω → ℝ}

theorem law_fst {E : Type*} [MeasurableSpace E] {f : Ω → E} (hf : Measurable f) :
    (P.prod P).map (fun p => f p.1) = P.map f ∧ (P.prod P).map (fun p => f p.2) = P.map f := by
  have h1 := Measure.map_map (μ := P.prod P) hf measurable_fst
  have h2 := Measure.map_map (μ := P.prod P) hf measurable_snd
  rw [measurePreserving_fst.map_eq] at h1
  rw [measurePreserving_snd.map_eq] at h2
  exact ⟨h1.symm, h2.symm⟩

theorem indep_two : IndepFun (Prod.fst : Ω × Ω → Ω) Prod.snd (P.prod P) :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- The sum of independent Gaussian processes. -/
theorem add_gauss (hA : IsGaussianProcess A P) (hB : IsGaussianProcess B P) (mA : ∀ t, Measurable (A t))
    (mB : ∀ t, Measurable (B t)) :
    IsGaussianProcess (fun t (p : Ω × Ω) => A t p.1 + B t p.2) (P.prod P) := by
  refine ⟨fun I => ?_⟩
  have m1 : Measurable fun (w : Ω) (i : I) => A i w := measurable_pi_iff.2 fun i => mA i
  have m2 : Measurable fun (w : Ω) (i : I) => B i w := measurable_pi_iff.2 fun i => mB i
  have g1 : HasGaussianLaw (fun p : Ω × Ω => fun i : I => A i p.1) (P.prod P) :=
    ⟨(m1.comp measurable_fst).aemeasurable, by
      rw [(law_fst m1).1]; exact (hA.hasGaussianLaw I).isGaussian_map⟩
  have g2 : HasGaussianLaw (fun p : Ω × Ω => fun i : I => B i p.2) (P.prod P) :=
    ⟨(m2.comp measurable_snd).aemeasurable, by
      rw [(law_fst m2).2]; exact (hB.hasGaussianLaw I).isGaussian_map⟩
  exact iIndepFun.hasGaussianLaw_fun_add g1 g2 (indep_two.comp m1 m2)

theorem add_moments (hA : ∀ t, MemLp (A t) 2 P) (hB : ∀ t, MemLp (B t) 2 P)
    (mA : ∀ t, Measurable (A t)) (mB : ∀ t, Measurable (B t)) (s t : ι) :
    ∫ p, (A t p.1 + B t p.2) ∂P.prod P = ∫ w, A t w ∂P + ∫ w, B t w ∂P ∧
    cov[fun p : Ω × Ω => A s p.1 + B s p.2, fun p => A t p.1 + B t p.2; P.prod P] =
      cov[A s, A t; P] + cov[B s, B t; P] := by
  have p1 : MeasurePreserving (Prod.fst : Ω × Ω → Ω) (P.prod P) P := measurePreserving_fst
  have p2 : MeasurePreserving (Prod.snd : Ω × Ω → Ω) (P.prod P) P := measurePreserving_snd
  have mA' (t) : MemLp (fun p : Ω × Ω => A t p.1) 2 (P.prod P) := (hA t).comp_measurePreserving p1
  have mB' (t) : MemLp (fun p : Ω × Ω => B t p.2) 2 (P.prod P) := (hB t).comp_measurePreserving p2
  have z (s t) : cov[fun p : Ω × Ω => A s p.1, fun p => B t p.2; P.prod P] = 0 :=
    (indep_two.comp (mA s) (mB t)).covariance_eq_zero (mA' s) (mB' t)
  have c1 {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) :
      cov[fun p : Ω × Ω => X p.1, fun p => Y p.1; P.prod P] = cov[X, Y; P] ∧
      cov[fun p : Ω × Ω => X p.2, fun p => Y p.2; P.prod P] = cov[X, Y; P] := by
    have h1 := covariance_map (μ := P.prod P) (Z := Prod.fst) (X := X) (Y := Y)
      (by exact hX.aestronglyMeasurable) (by exact hY.aestronglyMeasurable) measurable_fst.aemeasurable
    have h2 := covariance_map (μ := P.prod P) (Z := Prod.snd) (X := X) (Y := Y)
      (by exact hX.aestronglyMeasurable) (by exact hY.aestronglyMeasurable) measurable_snd.aemeasurable
    rw [p1.map_eq] at h1
    rw [p2.map_eq] at h2
    exact ⟨h1.symm, h2.symm⟩
  constructor
  · rw [integral_add ((mA' t).integrable one_le_two) ((mB' t).integrable one_le_two),
      integral_fun_fst, integral_fun_snd]
    simp
  · refine (covariance_add_left (mA' s) (mB' s) ((mA' t).add (mB' t))).trans ?_
    rw [covariance_add_right (mA' s) (mA' t) (mB' t), covariance_add_right (mB' s) (mA' t) (mB' t),
      z, covariance_comm (fun p : Ω × Ω => B s p.2), z, (c1 (mA s) (mA t)).1, (c1 (mB s) (mB t)).2]
    ring

end

/-- The path without its increment on [a,b]. -/
def bare (a b t : ℝ) (w : Path) : ℝ := w t - inc a b w * (ramp a b t/(b-a))

/-- The share of the increment on [a,b]. -/
def share (a b t : ℝ) (w : Path) : ℝ := inc a b w * (ramp a b t/(b-a))

theorem bare_meas (a b t : ℝ) : Measurable (bare a b t) := (ev t).sub ((inc_meas a b).mul_const _)
theorem share_meas (a b t : ℝ) : Measurable (share a b t) := (inc_meas a b).mul_const _

theorem bare_gauss (a b : ℝ) : IsGaussianProcess (bare a b) motion := by
  classical
  refine motion_gauss.of_isGaussianProcess fun t => ⟨{t, a, b},
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨t, by simp⟩ -
      (ramp a b t/(b-a)) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨b, by simp⟩ -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨a, by simp⟩), fun w => ?_⟩
  simp [bare, inc]; ring

theorem share_gauss (a b : ℝ) : IsGaussianProcess (share a b) motion := by
  classical
  refine motion_gauss.of_isGaussianProcess fun t => ⟨{a, b},
    (ramp a b t/(b-a)) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨b, by simp⟩ -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨a, by simp⟩), fun w => ?_⟩
  simp [share, inc]; ring

theorem bare_L2 (a b t : ℝ) : MemLp (bare a b t) 2 motion :=
  ((bare_gauss a b).hasGaussianLaw_eval t).memLp_two
theorem share_L2 (a b t : ℝ) : MemLp (share a b t) 2 motion :=
  ((share_gauss a b).hasGaussianLaw_eval t).memLp_two

theorem parts_mean (a b t : ℝ) : ∫ w, bare a b t w ∂motion + ∫ w, share a b t w ∂motion = 0 := by
  rw [← integral_add ((bare_L2 a b t).integrable one_le_two) ((share_L2 a b t).integrable one_le_two)]
  simp only [bare, share, sub_add_cancel]
  exact motion_mean t

theorem parts_cov (hab : a < b) (s t : ℝ) :
    cov[bare a b s, bare a b t; motion] + cov[share a b s, share a b t; motion] = K s t := by
  have hL : b - a ≠ 0 := (sub_pos.2 hab).ne'
  unfold bare share
  have m (c : ℝ) : MemLp (fun w => inc a b w * c) 2 motion := (inc_L2 a b).mul_const c
  rw [covariance_fun_sub_fun_sub (L2 _) (m _) (L2 _) (m _)]
  simp only [covariance_mul_const_left, covariance_mul_const_right]
  have e1 : cov[fun w => inc a b w, fun w : Path => w t; motion] = ramp a b t :=
    (covariance_comm _ _).trans (cov_inc a b t)
  have e2 : cov[fun w : Path => w s, fun w => inc a b w; motion] = ramp a b s := cov_inc a b s
  have e3 : cov[fun w => inc a b w, fun w => inc a b w; motion] = b - a := inc_var hab
  rw [e1, e2, e3, motion_cov]
  field_simp; ring

theorem put_parts (a b t : ℝ) (w w' : Path) :
    put a b w (inc a b w') t = bare a b t w + share a b t w' := by
  simp only [put_apply, bare, share]; ring

attribute [local irreducible] motion put

/-- **A new increment does not change the law.** -/
theorem res_law (hab : a < b) : MeasurePreserving (fun p : Path × Path => put a b p.1 (inc a b p.2))
    (motion.prod motion) motion := by
  have hm : Measurable fun p : Path × Path => put a b p.1 (inc a b p.2) :=
    (put_meas a b).comp (measurable_fst.prodMk ((inc_meas a b).comp measurable_snd))
  refine ⟨hm, path_law_ext ?_⟩
  rw [Measure.map_map (measurable_pi_iff.2 ev) hm]
  change (motion.prod motion).map (fun p t => put a b p.1 (inc a b p.2) t) = _
  simp only [put_parts]
  have h (s t) := add_moments (bare_L2 a b) (share_L2 a b) (bare_meas a b) (share_meas a b) s t
  refine gauss_law_eq (X := fun t (p : Path × Path) => bare a b t p.1 + share a b t p.2)
    (add_gauss (bare_gauss a b) (share_gauss a b) (bare_meas a b) (share_meas a b)) motion_gauss
    (fun t => (h t t).1.trans (parts_mean a b t)) motion_mean
    (fun s t => (h s t).2.trans ((parts_cov hab s t).trans (motion_cov s t).symm))
    (fun t => ((bare_meas a b t).comp measurable_fst).add ((share_meas a b t).comp measurable_snd)) ev

/-! ### Adding a multiple of the ramp -/

theorem gauss_shift {v : ℝ} (hv : 0 < v) (ε : ℝ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (x + ε*v) ∂gaussianReal 0 v.toNNReal =
      ∫⁻ x, G x * ENNReal.ofReal (exp (ε*x - ε^2*v/2)) ∂gaussianReal 0 v.toNNReal := by
  have hv' : v.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have e : ∫⁻ x, G (x + ε*v) ∂gaussianReal 0 v.toNNReal = ∫⁻ x, G x ∂gaussianReal (ε*v) v.toNNReal := by
    have h := gaussianReal_map_add_const (μ := 0) (v := v.toNNReal) (ε*v)
    rw [zero_add] at h
    rw [← h, lintegral_map hG (by fun_prop)]
  rw [e,
    gaussianReal_of_var_ne_zero _ hv', gaussianReal_of_var_ne_zero _ hv',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hG,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (g := fun x => G x * ENNReal.ofReal (exp (ε*x - ε^2*v/2))) (hG.mul (by fun_prop))]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  have : gaussianPDFReal (ε*v) v.toNNReal x =
      gaussianPDFReal 0 v.toNNReal x * exp (ε*x - ε^2*v/2) := by
    simp only [gaussianPDFReal, Real.coe_toNNReal _ hv.le]
    rw [mul_assoc _ (exp _), ← exp_add]
    congr 2; field_simp; ring
  rw [this, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]; ring

/-- A mean over the path is a mean over the increment and then over the rest. -/
theorem split_lint (hab : a < b) {H : Path → ℝ≥0∞} (hH : Measurable H) : ∫⁻ w, H w ∂motion =
    ∫⁻ w, ∫⁻ x, H (put a b w x) ∂gaussianReal 0 (b-a).toNNReal ∂motion := by
  have h1 : Measurable fun p : Path × Path => H (put a b p.1 (inc a b p.2)) :=
    hH.comp (res_law hab).measurable
  rw [← (res_law hab).lintegral_comp hH, lintegral_prod _ h1.aemeasurable]
  refine lintegral_congr fun w => ?_
  have h2 : Measurable fun x => H (put a b w x) := hH.comp ((put_meas a b).comp measurable_prodMk_left)
  rw [← inc_law hab, lintegral_map h2 (inc_meas a b)]

theorem add_meas (a b ε : ℝ) : Measurable fun w : Path => w + ε • ramp a b :=
  ContinuousMap.measurable_iff_eval.2 fun t => (ev t).add_const (ε*ramp a b t)

/-- **The law of the path plus ε times the ramp has a density.** -/
theorem shift_lint (hab : a < b) (ε : ℝ) {F : Path → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (w + ε • ramp a b) ∂motion =
      ∫⁻ w, F w * ENNReal.ofReal (exp (ε*inc a b w - ε^2*(b-a)/2)) ∂motion := by
  have m1 : Measurable fun w : Path => F (w + ε • ramp a b) := hF.comp (add_meas a b ε)
  have m2 : Measurable fun w : Path => F w * ENNReal.ofReal (exp (ε*inc a b w - ε^2*(b-a)/2)) :=
    hF.mul (((inc_meas a b).const_mul ε).sub_const _).exp.ennreal_ofReal
  rw [split_lint hab m1, split_lint hab m2]
  refine lintegral_congr fun w => ?_
  have h2 : Measurable fun x => F (put a b w x) := hF.comp ((put_meas a b).comp measurable_prodMk_left)
  simp only [put_shift hab, put_inc hab]
  exact gauss_shift (sub_pos.2 hab) ε h2

end OracleCount.StringBins
