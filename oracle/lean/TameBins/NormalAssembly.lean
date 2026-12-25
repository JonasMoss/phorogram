module

public import TameBins.NormalPieces
public import TameBins.NormalTools
public import TameBins.Measurable
public import TameBins.FlatRayleigh
import Mathlib.Tactic

/-!
# The normal limit from its parts

`sum_lim`: the centred counts of finitely many windows and a statistic of the data outside of them
converge jointly, and the windows add independent normal variables. `count_lim`: with `RestSmall`
the count itself converges. `normalLimit_of_parts` is `NormalLimit` from `WindowNormal`, `FlatLimit`
and `RestSmall`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins
open OracleCount (Batch draw measurable_draw)
open OracleCount.CLT
open _root_.TameBins.Normal

variable {f : ℝ → ℝ} {D : Set ℝ} {S : Set ℝ} {T : ℕ → Batch → ℝ} {v : ℝ≥0}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} {μF : Measure ℝ}

/-! ### Centred counts -/

/-- A count between 0 and n, centred at its mean, is square integrable. -/
theorem centred_facts (hf : Density f) {R : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hm : ∀ n, 0 < n → AEMeasurable (R n) (samples f n))
    (hb : ∀ n, 0 < n → ∀ᵐ X ∂samples f n, |R n X| ≤ n) (n : ℕ) :
    MemLp (fun X => (R n X - ∫ Y, R n Y ∂samples f n)/√n) 2 (samples f n) ∧
      ∫ X, ((R n X - ∫ Y, R n Y ∂samples f n)/√n)^2 ∂samples f n =
        Var[R n; samples f n]/n := by
  have := hf.prob_samples n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : MemLp (R n) 2 (samples f n) :=
    MemLp.of_bound (hm n hn).aestronglyMeasurable n (hb n hn)
  have h2 : MemLp (fun X => (R n X - ∫ Y, R n Y ∂samples f n)/√n) 2 (samples f n) := by
    have h3 := (h1.sub (memLp_const (∫ Y, R n Y ∂samples f n))).const_mul (√(n:ℝ))⁻¹
    refine h3.ae_eq (ae_of_all _ fun X => ?_)
    simp only [Pi.sub_apply]; rw [div_eq_inv_mul]
  refine ⟨h2, ?_⟩
  simp only [div_pow, Real.sq_sqrt n.cast_nonneg]
  rw [integral_div, variance_eq_integral (hm n hn)]

theorem Local.bound (h : Local T S) {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ) :
    |T n (draw n X)| ≤ n := by
  rw [abs_of_nonneg (h.nonneg n hn _)]; exact h.le n hn _

theorem Local.meas_draw (h : Local T S) {n : ℕ} (hn : 0 < n) :
    Measurable fun X : Fin n → ℝ => T n (draw n X) :=
  ((h.meas n hn).mono (countField_le S) le_rfl).comp (measurable_draw n)

theorem cen_facts (hf : Density f) (h : Local T S) (n : ℕ) :
    MemLp (cen f T n) 2 (samples f n) ∧
      ∫ X, cen f T n X ^ 2 ∂samples f n = Var[fun X => T n (draw n X); samples f n]/n :=
  centred_facts (R := fun n X => T n (draw n X)) hf (fun _ hn => (h.meas_draw hn).aemeasurable)
    (fun _ hn => ae_of_all _ fun X => h.bound hn X) n

/-! ### Adding a normal variable to a law -/

/-- The law of the sum of a normal variable of variance r and an independent variable. -/
def plus (r : ℝ≥0) (μ : Measure ℝ) : Measure ℝ := (gaussianReal 0 r).conv μ

instance {r : ℝ≥0} [IsProbabilityMeasure μF] : IsProbabilityMeasure (plus r μF) := by
  unfold plus; infer_instance

theorem gauss_sq (r : ℝ≥0) : Integrable (fun z => z ^ 2) (gaussianReal 0 r) ∧
    ∫ z, z ^ 2 ∂gaussianReal 0 r = r := by
  have h1 : MemLp id 2 (gaussianReal 0 r) := memLp_id_gaussianReal 2
  refine ⟨h1.integrable_sq, ?_⟩
  have h2 := variance_id_gaussianReal (μ := 0) (v := r)
  rw [variance_eq_sub h1] at h2
  simpa using h2

theorem plus_char [IsProbabilityMeasure μF] (r : ℝ≥0) (t : ℝ) :
    charFun (plus r μF) t = Complex.exp (-(r * t^2/2) : ℝ) * charFun μF t := by
  rw [plus, charFun_conv, charFun_gaussianReal]
  congr 2; push_cast; ring

theorem plus_sq [IsProbabilityMeasure μF] (h : Integrable (fun z => z ^ 2) μF) (r : ℝ≥0) :
    Integrable (fun z => z ^ 2) (plus r μF) ∧
      ∫ z, z ^ 2 ∂plus r μF = r + ∫ z, z ^ 2 ∂μF := by
  obtain ⟨g1, g2⟩ := gauss_sq r
  have g3 : MemLp id 2 (gaussianReal 0 r) := memLp_id_gaussianReal 2
  have h3 : MemLp id 2 μF := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr h
  have i1 : Integrable (fun p : ℝ × ℝ => p.1^2) ((gaussianReal 0 r).prod μF) := g1.comp_fst μF
  have i2 : Integrable (fun p : ℝ × ℝ => p.2^2) ((gaussianReal 0 r).prod μF) := h.comp_snd _
  have i3 : Integrable (fun p : ℝ × ℝ => 2*(p.1*p.2)) ((gaussianReal 0 r).prod μF) :=
    ((g3.integrable one_le_two).mul_prod (h3.integrable one_le_two)).const_mul 2
  have e : (fun p : ℝ × ℝ => (p.1+p.2)^2) = fun p => p.1^2 + 2*(p.1*p.2) + p.2^2 := by
    funext p; ring
  have hm : AEMeasurable (fun p : ℝ × ℝ => p.1+p.2) ((gaussianReal 0 r).prod μF) := by fun_prop
  constructor
  · rw [plus, Measure.conv, integrable_map_measure (by fun_prop) hm]
    change Integrable (fun p : ℝ × ℝ => (p.1+p.2)^2) _
    rw [e]; exact (i1.add i3).add i2
  · rw [plus, Measure.conv, integral_map hm (by fun_prop), e, integral_add (i1.fun_add i3) i2,
      integral_add i1 i3, integral_const_mul, integral_prod_mul (fun x : ℝ => x) fun y : ℝ => y,
      integral_fun_fst (fun x : ℝ => x^2), integral_fun_snd fun y : ℝ => y^2, g2]
    simp

/-! ### The windows -/

/-- **The sum over windows** and a statistic of the data in flat intervals outside of them. -/
theorem sum_lim (hf : Density f) (hW : WindowNormal v) (hw : IsWin win) {M K : ℕ}
    {u w : Fin M → ℝ} (h : ∀ i, IsWindow f (u i) (w i))
    (hd : Pairwise (fun i j => Disjoint (Ico (u i) (w i)) (Ico (u j) (w j))))
    {J : Fin K → Set ℝ} (hJ : ∀ k, IsFlat f (J k)) [IsProbabilityMeasure μF]
    (hF2 : Integrable (fun z => z ^ 2) μF)
    (hF : Lim (samples f) (fun n X => ∑ k, cen f (onFlat win f (J k)) n X) μF)
    (s : Finset (Fin M)) :
    Lim (samples f) (fun n X => ∑ i ∈ s, cen f (fun n => win f n (u i) (w i)) n X +
      ∑ k, cen f (onFlat win f (J k)) n X)
      (plus (∑ i ∈ s, v * ((law f).real (Ico (u i) (w i))).toNNReal) μF) := by
  classical
  have hp := hf.prob_samples
  induction s using Finset.induction_on with
  | empty =>
    have e : plus 0 μF = μF := by
      refine Measure.ext_of_charFun (funext fun t => ?_)
      rw [plus_char]; simp
    simpa [e] using hF
  | insert i s hi ih =>
    set r₀ := ∑ i ∈ s, v * ((law f).real (Ico (u i) (w i))).toNNReal
    set q := (law f).real (Ico (u i) (w i)) with hq
    have hq0 : 0 ≤ q := measureReal_nonneg
    obtain ⟨h1, h2⟩ := hW f hf (u i) (w i) (h i) win hw
    have hin := (h i).facts hw
    rw [Finset.sum_insert hi]
    have hν := plus_sq hF2 (v * q.toNNReal + r₀)
    have hν₀ := plus_sq hF2 r₀
    have key := Lim.add (P := samples f) (ν' := plus (v * q.toNNReal + r₀) μF) hν.1
      (r := v*q) ih (S := fun n => cen f (fun n => win f n (u i) (w i)) n)
      (fun n => (cen_facts hf hin n).1)
      (h2.congr fun n => (cen_facts hf hin n).2.symm) (fun a t => ?_) (fun t => ?_) ?_
    · convert key using 3 with n X
      rw [Finset.sum_insert hi]; ring
    · -- the other windows and the flat intervals depend on the data outside
      let Φ (n : ℕ) (b : Batch) : ℂ := Complex.exp (Complex.I * (t *
        (∑ j ∈ s, (win f n (u j) (w j) b -
            ∫ Y, win f n (u j) (w j) (draw n Y) ∂samples f n)/√n +
          ∑ k, (onFlat win f (J k) n b -
            ∫ Y, onFlat win f (J k) n (draw n Y) ∂samples f n)/√n) : ℝ))
      refine h1 a Φ (fun n hn => ?_) fun n b => ?_
      · let _ : MeasurableSpace Batch := countField (Ico (u i) (w i))ᶜ
        have m1 (j) (hj : j ∈ s) : Measurable (win f n (u j) (w j)) :=
          (((h j).facts hw).meas n hn).mono (countField_mono (subset_compl_iff_disjoint_left.mpr
            (hd fun e => hi (e ▸ hj)))) le_rfl
        have m2 (k) : Measurable (onFlat win f (J k) n) :=
          (((hJ k).facts hf hw).meas n hn).mono (countField_mono
            (subset_compl_iff_disjoint_left.mpr ((h i).disjoint_flat hf (hJ k)))) le_rfl
        have m3 : Measurable fun b => (t * (∑ j ∈ s, (win f n (u j) (w j) b -
            ∫ Y, win f n (u j) (w j) (draw n Y) ∂samples f n)/√n +
          ∑ k, (onFlat win f (J k) n b -
            ∫ Y, onFlat win f (J k) n (draw n Y) ∂samples f n)/√n) : ℝ) :=
          ((Finset.measurable_sum _ fun j hj => ((m1 j hj).sub_const _).div_const _).add
            (Finset.measurable_sum _ fun k _ => ((m2 k).sub_const _).div_const _)).const_mul t
        exact Complex.measurable_exp.comp
          ((Complex.measurable_ofReal.comp m3).const_mul Complex.I)
      · simp only [Φ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    · rw [plus_char, plus_char, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast [Real.coe_toNNReal _ hq0]; ring
    · rw [hν.2, hν₀.2]; push_cast [Real.coe_toNNReal _ hq0]; ring

/-! ### The count -/

/-- **The limit of a count**, from the windows, the flat intervals and a small rest. -/
theorem count_lim (hf : Density f) (hW : WindowNormal v) (hw : IsWin win)
    {count : ∀ n : ℕ, (Fin n → ℝ) → ℕ}
    (hm : ∀ n, AEMeasurable (fun X => (count n X : ℝ)) (samples f n))
    (hb : ∀ n, ∀ᵐ X ∂samples f n, (count n X : ℝ) ≤ n) {K : ℕ}
    {J : Fin K → Set ℝ} (hJ : ∀ k, IsFlat f (J k)) [IsProbabilityMeasure μF]
    (hF2 : Integrable (fun z => z ^ 2) μF)
    (hF : Lim (samples f) (fun n X => ∑ k, cen f (onFlat win f (J k)) n X) μF)
    (hR : RestSmallFor count win f J) :
    Lim (samples f) (fun n X => ((count n X : ℝ) - ∫ Y, (count n Y : ℝ) ∂samples f n)/√n)
      (plus (v * (slopeMass f).toNNReal) μF) := by
  have hp := hf.prob_samples
  have hc := centred_facts hf (R := fun n X => (count n X : ℝ)) (fun n _ => hm n)
    (fun n _ => (hb n).mono fun X hX => by rwa [abs_of_nonneg (Nat.cast_nonneg _)])
  have hs0 : 0 ≤ slopeMass f := measureReal_nonneg
  refine Lim.of_approx (fun n => (hc n).1) (D := v) v.2 fun ε hε => ?_
  obtain ⟨M, u, w, h1, h2, h3, h4⟩ := hR ε hε
  have key := sum_lim hf hW hw h1 h2 hJ hF2 hF Finset.univ
  set r := ∑ i, v * ((law f).real (Ico (u i) (w i))).toNNReal with hr
  have hr' : (r:ℝ) = v * ∑ i, (law f).real (Ico (u i) (w i)) := by
    rw [hr]; push_cast [Real.coe_toNNReal _ measureReal_nonneg]; rw [Finset.mul_sum]
  have h5 := windows_mass hf h1 h2
  have h6 : |(r:ℝ) - v * slopeMass f| ≤ v*ε := by
    rw [hr', ← mul_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg v)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) v.2
  have e6 : ((v * (slopeMass f).toNNReal : ℝ≥0) : ℝ) = v * slopeMass f := by
    push_cast [Real.coe_toNNReal _ hs0]; rfl
  refine ⟨_, _, key, ?_, fun t => ?_, ?_⟩
  · filter_upwards [h4, eventually_gt_atTop 0] with n h4 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have m1 (i) := ((h1 i).facts hw)
    have m2 (k) := ((hJ k).facts hf hw)
    have L1 (i) : Integrable (fun X => win f n (u i) (w i) (draw n X)) (samples f n) :=
      (MemLp.of_bound ((m1 i).meas_draw hn).aestronglyMeasurable (p := 1) n
        (ae_of_all _ fun X => (m1 i).bound hn X)).integrable le_rfl
    have L2 (k) : Integrable (fun X => onFlat win f (J k) n (draw n X)) (samples f n) :=
      (MemLp.of_bound ((m2 k).meas_draw hn).aestronglyMeasurable (p := 1) n
        (ae_of_all _ fun X => (m2 k).bound hn X)).integrable le_rfl
    have L0 : Integrable (fun X => (count n X : ℝ)) (samples f n) :=
      (MemLp.of_bound (hm n).aestronglyMeasurable (p := 1) n ((hb n).mono fun X hX => by
        rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)])).integrable le_rfl
    have i1 := integrable_finsetSum Finset.univ fun i _ => L1 i
    have i2 := integrable_finsetSum Finset.univ fun k _ => L2 k
    have hR0 : AEMeasurable (fun X => (count n X : ℝ) - ∑ i, win f n (u i) (w i) (draw n X) -
      ∑ k, onFlat win f (J k) n (draw n X)) (samples f n) :=
      ((L0.sub i1).sub i2).aestronglyMeasurable.aemeasurable
    have h7 : ∫ X, ((count n X : ℝ) - ∑ i, win f n (u i) (w i) (draw n X) -
        ∑ k, onFlat win f (J k) n (draw n X)) ∂samples f n =
        ∫ X, (count n X : ℝ) ∂samples f n - ∑ i, ∫ X, win f n (u i) (w i) (draw n X) ∂samples f n -
          ∑ k, ∫ X, onFlat win f (J k) n (draw n X) ∂samples f n := by
      rw [integral_sub (show Integrable (fun X => (count n X : ℝ) -
          ∑ i, win f n (u i) (w i) (draw n X)) (samples f n) from L0.sub i1) i2, integral_sub L0 i1, integral_finsetSum _ fun i _ => L1 i,
        integral_finsetSum _ fun k _ => L2 k]
    have h8 := variance_eq_integral hR0
    rw [h7] at h8
    refine le_trans (le_of_eq ?_) ((div_le_iff₀ hn').mpr h4)
    rw [h8, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [cen, ← Finset.sum_div, Finset.sum_sub_distrib]
    rw [← add_div, ← sub_div, div_pow, Real.sq_sqrt hn'.le]
    congr 2; ring
  · rw [plus_char, plus_char, ← sub_mul, norm_mul]
    have h7 : ‖charFun μF t‖ ≤ 1 := norm_charFun_le_one t
    refine (mul_le_of_le_one_right (norm_nonneg _) h7).trans ?_
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    refine (gauss_sub (by positivity) (by positivity)).trans ?_
    rw [e6, ← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_two]
    have := mul_le_mul_of_nonneg_right h6 (sq_nonneg t)
    have h9 : 0 ≤ (v:ℝ)*ε*t^2 := by have := v.2; positivity
    linarith
  · rw [(plus_sq hF2 _).2, (plus_sq hF2 _).2, e6, add_sub_add_right_eq_sub]
    exact h6

/-! ### The flat intervals -/

/-- Convergence in the sense of `ConvergesTo` gives convergence in the sense of `Lim`, for every
linear image. -/
theorem ConvergesTo.lim {K : ℕ} {Y : ∀ n : ℕ, (Fin n → ℝ) → Fin K → ℝ} {ν : Measure (Fin K → ℝ)}
    [IsProbabilityMeasure ν] (h : ConvergesTo f Y ν) (hf : Density f)
    (hY : ∀ n, MemLp (fun X => ∑ k, Y n X k) 2 (samples f n)) :
    Lim (samples f) (fun n X => ∑ k, Y n X k) (ν.map fun z => ∑ k, z k) := by
  have hp := hf.prob_samples
  have hs : Continuous fun z : Fin K → ℝ => ∑ k, z k := by fun_prop
  have hb (z : Fin K → ℝ) : |∑ k, z k| ≤ K * ‖z‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ‖z‖ fun k _ => norm_le_pi_norm z k).trans (by simp)
  have hint {φ : (Fin K → ℝ) → ℝ} (hφ : Continuous φ) (h1 : ∀ z, |φ z| ≤ 1) (n : ℕ) :
      Integrable (fun X => φ (Y n X)) (samples f n) :=
    Integrable.of_bound (hφ.measurable.comp_aemeasurable (h.1 n)).aestronglyMeasurable 1
      (ae_of_all _ fun X => h1 _)
  refine ⟨hY, fun t => ?_, ?_⟩
  · have b1 (φ : (Fin K → ℝ) → ℝ) (h1 : ∀ z, |φ z| ≤ 1) : ∃ C, ∀ z, |φ z| ≤ C*(1+‖z‖^2) :=
      ⟨1, fun z => (h1 z).trans (by nlinarith [sq_nonneg ‖z‖])⟩
    have c1 : Continuous fun z : Fin K → ℝ => Real.cos (t * ∑ k, z k) := by fun_prop
    have c2 : Continuous fun z : Fin K → ℝ => Real.sin (t * ∑ k, z k) := by fun_prop
    have b2 (z : Fin K → ℝ) := Real.abs_cos_le_one (t * ∑ k, z k)
    have b3 (z : Fin K → ℝ) := Real.abs_sin_le_one (t * ∑ k, z k)
    have l1 := h.2 _ c1 (b1 _ b2)
    have l2 := h.2 _ c2 (b1 _ b3)
    have e (x : ℝ) : Complex.exp (Complex.I * (x : ℝ)) = (Real.cos x : ℂ) + Real.sin x * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; push_cast; rfl
    have l3 := ((Complex.continuous_ofReal.tendsto _).comp l1).add
      (((Complex.continuous_ofReal.tendsto _).comp l2).mul_const Complex.I)
    have e2 : charFun (ν.map fun z => ∑ k, z k) t =
        ((∫ z, Real.cos (t * ∑ k, z k) ∂ν : ℝ) : ℂ) +
          (∫ z, Real.sin (t * ∑ k, z k) ∂ν : ℝ) * Complex.I := by
      rw [char_map hs.aestronglyMeasurable t]
      simp only [e]
      rw [integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
      · exact (Integrable.of_bound c1.aestronglyMeasurable 1 (ae_of_all _ b2)).ofReal
      · exact (Integrable.of_bound c2.aestronglyMeasurable 1 (ae_of_all _ b3)).ofReal.mul_const _
    rw [e2]
    refine l3.congr fun n => ?_
    simp only [e, Function.comp_apply]
    rw [integral_add (hint c1 b2 n).ofReal ((hint c2 b3 n).ofReal.mul_const _),
      integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  · rw [integral_map hs.aemeasurable (by fun_prop)]
    refine h.2 (fun z => (∑ k, z k)^2) (by fun_prop) ⟨(K:ℝ)^2, fun z => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
    nlinarith [sq_nonneg (K:ℝ)]

/-- The least counts of the flat intervals do not contribute. -/
theorem flat_least (hf : Density f) {K : ℕ} {J : Fin K → Set ℝ} (hJ : ∀ k, IsFlat f (J k)) :
    Lim (samples f) (fun n X => ∑ k, cen f (onFlat winLo f (J k)) n X) (Measure.dirac 0) := by
  have hp := hf.prob_samples
  have hw : IsWin winLo := Or.inl rfl
  have hY (n) : MemLp (fun X => ∑ k, cen f (onFlat winLo f (J k)) n X) 2 (samples f n) :=
    memLp_finsetSum _ fun k _ => (cen_facts hf ((hJ k).facts hf hw) n).1
  have hb (n : ℕ) (hn : 0 < n) (X : Fin n → ℝ) :
      |∑ k, cen f (onFlat winLo f (J k)) n X| ≤ K/√n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (1/√n) fun k _ => ?_).trans (by simp [div_eq_mul_inv]))
    have a1 (Y : Fin n → ℝ) := ((hJ k).facts hf hw).nonneg n hn (draw n Y)
    have a2 (Y : Fin n → ℝ) := (hJ k).least hf hn (draw n Y)
    have a3 : 0 ≤ ∫ Y, onFlat winLo f (J k) n (draw n Y) ∂samples f n := integral_nonneg a1
    have a4 : ∫ Y, onFlat winLo f (J k) n (draw n Y) ∂samples f n ≤ 1 := by
      refine (integral_mono (Integrable.of_bound
        (((hJ k).facts hf hw).meas_draw hn).aestronglyMeasurable 1 (ae_of_all _ fun Y => ?_))
        (integrable_const 1) a2).trans (by simp)
      rw [Real.norm_of_nonneg (a1 Y)]; exact a2 Y
    rw [cen, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
    exact abs_le.mpr ⟨by linarith [a1 X], by linarith [a2 X]⟩
  have l0 : Tendsto (fun n : ℕ => (K:ℝ)/√n) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  refine ⟨hY, fun t => ?_, ?_⟩
  · have e : charFun (Measure.dirac (0:ℝ)) t = 1 := by simp
    rw [e, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      (by simpa using l0.const_mul |t|)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have i1 : Integrable (fun X => Complex.exp (Complex.I *
        (t * ∑ k, cen f (onFlat winLo f (J k)) n X : ℝ))) (samples f n) := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun X => ?_)
      · exact Complex.continuous_exp.comp_aestronglyMeasurable ((Complex.continuous_ofReal
          |>.comp_aestronglyMeasurable ((hY n).aestronglyMeasurable.const_mul t)).const_mul _)
      · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have e1 : (1:ℂ) = ∫ _, (1:ℂ) ∂samples f n := by simp
    rw [e1, ← integral_sub i1 (integrable_const _)]
    refine (norm_integral_le_of_norm_le_const (C := |t| * (K/√n)) (ae_of_all _ fun X => ?_)).trans
      (by simp)
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb n hn X) (abs_nonneg _)
  · have e : ∫ z : ℝ, z^2 ∂Measure.dirac (0:ℝ) = 0 := by simp
    rw [e]
    refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun X => sq_nonneg _) ?_
      (by simpa using l0.pow 2)
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine (integral_mono (hY n).integrable_sq (integrable_const ((K/√n:ℝ)^2)) fun X => ?_).trans
      (by simp)
    exact sq_le_sq' (abs_le.mp (hb n hn X)).1 (abs_le.mp (hb n hn X)).2

/-! ### The normal limit -/

theorem converges_of_lim {Z : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : Lim (samples f) Z ν) (hf : Density f) (hν : Integrable (fun z => z ^ 2) ν) :
    ConvergesTo f Z ν := by
  have hp := hf.prob_samples
  refine ⟨fun n => (h.mem n).aestronglyMeasurable.aemeasurable, fun φ hφ ⟨C, hC⟩ => ?_⟩
  exact h.quad hν hφ fun z => by simpa using hC z

theorem bounded_count (hf : Density f) (hD : IsDomain f D) (n : ℕ) :
    ∀ᵐ X ∂samples f n, (least f D X : ℝ) ≤ n ∧ (greatest f D X : ℝ) ≤ n := by
  filter_upwards [ae_mem hf hD n] with X hX
  obtain ⟨-, -, h1, h2⟩ := counts_attained hf hD hX
  exact ⟨by exact_mod_cast h1.trans h2, by exact_mod_cast h2⟩

/-- The law of the flat intervals: it is a probability measure with second moments, and with the
normal variable it is the limit in `NormalLimit`. -/
theorem ray_sum {K : ℕ} (p : Fin K → ℝ) (c : ℝ) :
    let ν := Measure.pi fun k => rayleigh.map fun z => p k * (z - c)
    IsProbabilityMeasure ν ∧ Integrable (fun z => z^2) (ν.map fun z => ∑ k, z k) ∧
      ∀ r, plus r (ν.map fun z => ∑ k, z k) =
        (limitLaw r K).map fun z => z.1 + ∑ k, p k * (z.2 k - c) := by
  intro ν
  have hg (k) : Measurable fun z : ℝ => p k * (z - c) := by fun_prop
  have h1 (k) : IsProbabilityMeasure (rayleigh.map fun z => p k * (z - c)) :=
    (Measure.isProbabilityMeasure_map_iff (hg k).aemeasurable).mpr inferInstance
  have hs : Measurable fun z : Fin K → ℝ => ∑ k, z k := by fun_prop
  have h2 : MemLp id 2 rayleigh :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr FlatPiece.rayleigh_sq
  have h3 (k) : MemLp id 2 (rayleigh.map fun z => p k * (z - c)) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id (hg k).aemeasurable]
    exact (h2.sub (memLp_const c)).const_mul (p k)
  have h4 (k) : MemLp (fun z : Fin K → ℝ => z k) 2 ν :=
    (h3 k).comp_measurePreserving (measurePreserving_eval _ k)
  refine ⟨inferInstance, ?_, fun r => ?_⟩
  · rw [integrable_map_measure (by fun_prop) hs.aemeasurable]
    exact (memLp_finsetSum Finset.univ fun k _ => h4 k).integrable_sq
  · have h5 : ν = (Measure.pi fun _ : Fin K => rayleigh).map fun z k => p k * (z k - c) :=
      (Measure.pi_map_pi fun k => (hg k).aemeasurable).symm
    have hG : Measurable fun (z : Fin K → ℝ) k => p k * (z k - c) := by fun_prop
    have hS : Measurable fun z : Fin K → ℝ => ∑ k, p k * (z k - c) := by fun_prop
    rw [h5, Measure.map_map hs hG, plus, Measure.conv, limitLaw]
    have h6 := Measure.map_prod_map (gaussianReal 0 r) (Measure.pi fun _ : Fin K => rayleigh)
      measurable_id hS
    rw [Measure.map_id] at h6
    change ((gaussianReal 0 r).prod ((Measure.pi fun _ : Fin K => rayleigh).map
      fun z => ∑ k, p k * (z k - c))).map _ = _
    rw [h6, Measure.map_map (by fun_prop) (measurable_id.prodMap hS)]
    rfl

/-- **The normal limit from its parts.** -/
theorem normalLimit_of_parts (hv : 0 < v) (hW : WindowNormal v) (hF : FlatLimit)
    (hR : RestSmall) : NormalLimit := by
  refine ⟨v, hv, fun f D hs hD K J hJ => ?_⟩
  have hf := hs.density
  obtain ⟨r1, r2⟩ := hR f D hs hD K J hJ
  have hcast : Measurable fun k : ℕ => (k:ℝ) := measurable_of_countable _
  constructor
  · have h1 := count_lim (count := fun _ X => least f D X) hf hW (Or.inl rfl)
      (fun n => hcast.comp_aemeasurable (aemeasurable_least hf hD n))
      (fun n => (bounded_count hf hD n).mono fun X hX => hX.1) hJ.flat
      (by simp [integrable_dirac]) (flat_least hf hJ.flat) r1
    rw [plus, Measure.conv_dirac_zero] at h1
    exact converges_of_lim h1 hf (gauss_sq _).1
  · obtain ⟨p1, p2, p3⟩ := ray_sum (fun k => √((law f).real (J k))) (√(Real.pi / 2))
    have hp := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi fun k => rayleigh.map
      fun z => √((law f).real (J k)) * (z - √(Real.pi / 2)))
      (f := fun z : Fin K → ℝ => ∑ k, z k) (by fun_prop)).mpr p1
    have h0 := (hF f hf K J hJ.flat (flats_disjoint hJ)).lim hf fun n =>
      memLp_finsetSum _ fun k _ => (cen_facts hf ((hJ.flat k).facts hf (Or.inr rfl)) n).1
    have h1 := count_lim (count := fun _ X => greatest f D X) hf hW (Or.inr rfl)
      (fun n => hcast.comp_aemeasurable (aemeasurable_greatest hf hD n))
      (fun n => (bounded_count hf hD n).mono fun X hX => hX.2) hJ.flat p2 h0 r2
    have h2 := converges_of_lim h1 hf (plus_sq p2 _).1
    rwa [p3] at h2

end TameBins
