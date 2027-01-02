module

public import RegularSecond.LineSpline.Interp
public import RegularSecond.LineSpline.Exist
public import RegularSecond.LineSpline.Dq

/-! # The pilot and the projection of the density -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
open OracleCount.RegularSecond.Spline (Bdd rowMean colMean allMean bdd_int mean_abs mean_sq sum_two)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U Ω : Set ℝ} {f v e u g p : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {C T δ h x y : ℝ} {j : ℤ} {n : ℕ}

/-- p is the projection of f onto the splines. -/
structure Proj (U : Set ℝ) (δ : ℝ) (f p : ℝ → ℝ) : Prop where
  spl : Spl U δ p
  orth : ∀ s, Spl U δ s → ∫ x, s x * (f x - p x) = 0

theorem Proj.eq (H : Proj U δ f p) (K : Ker U δ k) (hf : MemLp f 2 volume) (x : ℝ) :
    p x = ∫ y, f y * k x y := by
  by_cases hx : x ∈ U
  · have h1 := H.orth _ (K.spl x)
    have i1 : Integrable fun y => k y x * f y := (H1.sq (K.spl x)).integrable_mul hf
    have i2 : Integrable fun y => k y x * p y := (H1.sq (K.spl x)).integrable_mul (H1.sq H.spl)
    simp only [mul_sub] at h1
    rw [integral_sub i1 i2, K.repr _ H.spl x hx, sub_eq_zero] at h1
    rw [← h1]; congr 1; ext y; rw [K.symm x y, mul_comm]
  · rw [H1.off H.spl x hx]; simp [K.offl hx]

/-- Pythagoras. -/
theorem Proj.best (H : Proj U δ f p) (hf : MemLp f 2 volume) (hg : Spl U δ g) :
    ∫ x, (g x - f x) ^ 2 = (∫ x, (g x - p x) ^ 2) + ∫ x, (p x - f x) ^ 2 := by
  have h1 := H.orth _ (hg.sub H.spl)
  have hs := (H1.sq hg).sub (H1.sq H.spl)
  have hr := (H1.sq H.spl).sub hf
  have hr' := hf.sub (H1.sq H.spl)
  have i1 : Integrable fun x => (g x - p x) ^ 2 := hs.integrable_sq
  have i2 : Integrable fun x => (p x - f x) ^ 2 := hr.integrable_sq
  have i3 : Integrable fun x => (g x - p x) * (f x - p x) := hs.integrable_mul hr'
  have i4 : Integrable fun x => (g x - p x) ^ 2 + (p x - f x) ^ 2 := i1.add i2
  have e : (∫ x, ((g x - p x) ^ 2 + (p x - f x) ^ 2)) = (∫ x, ((g x - p x) ^ 2 + (p x - f x) ^ 2)) -
      2 * ∫ x, (g x - p x) * (f x - p x) := by rw [h1]; ring
  rw [← integral_add i1 i2, e, ← integral_const_mul, ← integral_sub i4 (i3.const_mul 2)]
  congr 1; ext x; ring

/-- The error of a spline, with a slope split into a step function and $v-v_\delta$. -/
structure Err (U : Set ℝ) (δ : ℝ) (f v g : ℝ → ℝ) (d : ℝ → ℝ) : Prop where
  h1 : H1 U (fun x => g x - f x) fun x => d x - dev v δ x
  step : ∃ G : ℤ → ℝ, d = fun x => G (bin δ 0 x)
  sq : MemLp d 2 volume

/-- **The slope error of any spline.** -/
theorem exists_err (D : Dens U f v C) (hδ : 0 < δ) (h1 : δ ≤ 1) (hg : Spl U δ g) :
    ∃ d, Err U δ f v g d ∧
      ∫ x, d x ^ 2 ≤ 24 / δ ^ 2 * ((∫ x, (g x - f x) ^ 2) + 2 * C * δ ^ 3) := by
  obtain ⟨I, i1, i2, i3⟩ := exists_interp D.h1 D.mod D.dom hδ h1
  have hs := hg.sub i1
  refine ⟨_, ⟨?_, ⟨_, rfl⟩, H1.slope hs⟩, ?_⟩
  · have := H1.sub hg D.h1
    have e : (fun x => sl δ (fun x => g x - I x) x - dev v δ x) = fun x => sl δ g x - v x := by
      ext x; simp only [sl_sub, i2, dev]; ring
    exact (e ▸ this : H1 U _ fun x => sl δ (fun x => g x - I x) x - dev v δ x)
  · refine (hs.energy D.dom hδ).trans ?_
    have a1 : MemLp (fun x => g x - f x) 2 volume := (H1.sq hg).sub D.h1.sq
    have a2 : MemLp (fun x => I x - f x) 2 volume := (H1.sq i1).sub D.h1.sq
    have h2 : ∫ x, (g x - I x) ^ 2 ≤ 2 * (∫ x, (g x - f x) ^ 2) + 2 * ∫ x, (I x - f x) ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (a1.integrable_sq.const_mul 2)
        (a2.integrable_sq.const_mul 2)]
      exact integral_mono (H1.sq hs).integrable_sq ((a1.integrable_sq.const_mul 2).add
        (a2.integrable_sq.const_mul 2)) fun x => by
          dsimp only; nlinarith [sq_nonneg ((g x - f x) + (I x - f x))]
    calc _ ≤ 12 / δ ^ 2 * (2 * (∫ x, (g x - f x) ^ 2) + 2 * (2 * C * δ ^ 3)) := by gcongr; linarith
      _ = _ := by ring

theorem Proj.err_sq (H : Proj U δ f p) (D : Dens U f v C) (hδ : 0 < δ) (h1 : δ ≤ 1) :
    ∫ x, (p x - f x) ^ 2 ≤ 2 * C * δ ^ 3 := by
  obtain ⟨I, i1, i2, i3⟩ := exists_interp D.h1 D.mod D.dom hδ h1
  have := H.best D.h1.sq i1
  have h0 : 0 ≤ ∫ x, (I x - p x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  linarith

theorem Err.slope_sq {d : ℝ → ℝ} (E : Err U δ f v g d) (D : Dens U f v C) (hδ : 0 < δ) (h1 : δ ≤ 1) :
    ∫ x, (d x - dev v δ x) ^ 2 ≤ 2 * (∫ x, d x ^ 2) + 4 * C * δ := by
  have hd := dev_memLp hδ D.mod.sq
  have h2 := D.mod.var D.dom hδ h1
  calc _ ≤ ∫ x, (2 * d x ^ 2 + 2 * dev v δ x ^ 2) :=
        integral_mono E.h1.slope.integrable_sq ((E.sq.integrable_sq.const_mul 2).add
          (hd.integrable_sq.const_mul 2)) fun x => by
            dsimp only; nlinarith [sq_nonneg (d x + dev v δ x)]
    _ ≤ _ := by
      rw [integral_add (E.sq.integrable_sq.const_mul 2) (hd.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul]
      linarith

/-- **The slope error of the projection.** -/
theorem Proj.slope (H : Proj U δ f p) (D : Dens U f v C) (hδ : 0 < δ) (h1 : δ ≤ 1) :
    ∃ w, H1 U (fun x => p x - f x) w ∧ ∫ x, w x ^ 2 ≤ 196 * C * δ := by
  obtain ⟨d, E, h2⟩ := exists_err D hδ h1 H.spl
  refine ⟨_, E.h1, (E.slope_sq D hδ h1).trans ?_⟩
  have h3 := H.err_sq D hδ h1
  calc _ ≤ 2 * (24 / δ ^ 2 * (2 * C * δ ^ 3 + 2 * C * δ ^ 3)) + 4 * C * δ := by
        gcongr; exact h2.trans (by gcongr)
    _ = _ := by field_simp; ring

/-! ### The pilot -/

theorem pilot_spl (K : Ker U δ k) (X : Fin n → ℝ) : Spl U δ (linePilot k X) := by
  have e : linePilot k X = fun x => ∑ i, 1 / (n:ℝ) * k x (X i) := by
    ext x; rw [linePilot, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact Spl.sum _ fun i _ => (K.spl (X i)).smul _

/-- **The mean squared error of the pilot.** -/
theorem pilot_risk (D : Dens U f v C) (K : Ker U δ k) (H : Proj U δ f p) (hδ : 0 < δ) (hn : 0 < n) :
    Measurable (fun X : Fin n → ℝ => ENNReal.ofReal (∫ x, (linePilot k X x - p x) ^ 2)) ∧
    ∫⁻ X, ENNReal.ofReal (∫ x, (linePilot k X x - p x) ^ 2) ∂sampleLaw f n ≤
      ENNReal.ofReal (4 / (δ * n)) := by
  have hP := D.prob
  have hPn : IsProbabilityMeasure (sampleLaw f n) := D.weak.isProbability_sample n
  have hm := K.meas D.dom hδ
  have hpm : Measurable p := H1.meas H.spl D.dom
  have hk0 : ∀ x y, |k x y| ≤ 4 / δ := K.sup D.dom hδ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hmi (i : Fin n) : Measurable fun q : (Fin n → ℝ) × ℝ => k q.2 (q.1 i) := by
    have : Measurable fun q : (Fin n → ℝ) × ℝ => (q.2, q.1 i) := by fun_prop
    exact hm.comp this
  have hgm : Measurable fun q : (Fin n → ℝ) × ℝ => linePilot k q.1 q.2 := by
    unfold linePilot
    exact (Finset.measurable_fun_sum _ fun i _ => hmi i).div_const _
  have hF : Measurable fun q : (Fin n → ℝ) × ℝ => ENNReal.ofReal ((linePilot k q.1 q.2 - p q.2) ^ 2) :=
    ((hgm.sub (hpm.comp measurable_snd)).pow_const 2).ennreal_ofReal
  have e1 (X : Fin n → ℝ) : ENNReal.ofReal (∫ x, (linePilot k X x - p x) ^ 2) =
      ∫⁻ x, ENNReal.ofReal ((linePilot k X x - p x) ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal (H1.sq ((pilot_spl K X).sub H.spl)).integrable_sq
      (.of_forall fun _ => sq_nonneg _)
  simp only [e1]
  refine ⟨hF.lintegral_prod_right', ?_⟩
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have key (x : ℝ) : ∫⁻ X, ENNReal.ofReal ((linePilot k X x - p x) ^ 2) ∂sampleLaw f n ≤
      ENNReal.ofReal (1 / n) * ∫⁻ y, ENNReal.ofReal (k x y ^ 2) ∂law f := by
    have mx : Measurable fun y => k x y := K.meas_right D.dom x
    have ep : p x = ∫ y, k x y ∂law f := by rw [H.eq K D.h1.sq, D.int_law]
    have ek : ∀ X : Fin n → ℝ, linePilot k X x - p x = (∑ i, (k x (X i) - p x)) / n := fun X => by
      rw [Finset.sum_sub_distrib, linePilot]; simp; field_simp
    have hb : ∀ y, |k x y - p x| ≤ 4 / δ + 4 / δ := fun y => (abs_sub _ _).trans
      (add_le_add (hk0 x y) (by rw [ep]; exact mean_abs (hk0 x)))
    have hmc : Measurable fun y => k x y - p x := mx.sub_const _
    have h0 : ∫ y, (k x y - p x) ∂law f = 0 := by
      rw [integral_sub (bdd_int mx (hk0 x)) (integrable_const _), ← ep]; simp
    have h2 := sum_two (P := law f) hmc hb h0 n
    have h3 := (mean_sq (P := law f) mx (hk0 x)).2
    rw [← ep] at h3
    have i1 : Integrable (fun X : Fin n → ℝ => (linePilot k X x - p x) ^ 2) (sampleLaw f n) := by
      simp only [ek]
      refine bdd_int (b := (n * (4 / δ + 4 / δ) / n) ^ 2)
        (((Finset.measurable_fun_sum _ fun i _ => hmc.comp (measurable_pi_apply i)).div_const _).pow_const 2)
        fun X => ?_
      rw [abs_pow, abs_div, abs_of_pos hn']
      exact pow_le_pow_left₀ (by positivity) (by gcongr; exact Spline.sum_abs_le hb X) 2
    have i2 : Integrable (fun y => k x y ^ 2) (law f) := bdd_int (b := (4 / δ) ^ 2) (mx.pow_const 2)
      fun y => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hk0 x y) 2
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal i2 (.of_forall fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ek, div_pow]
    rw [integral_div]
    change (∫ X : Fin n → ℝ, _ ∂(Measure.pi fun _ => law f)) / _ ≤ _
    rw [h2]
    calc _ ≤ (n * ∫ y, k x y ^ 2 ∂law f) / (n:ℝ) ^ 2 := by gcongr
      _ = _ := by field_simp
  refine (lintegral_mono key).trans ?_
  have hk2 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (k q.1 q.2 ^ 2) := (hm.pow_const 2).ennreal_ofReal
  rw [lintegral_const_mul _ hk2.lintegral_prod_right', lintegral_lintegral_swap hk2.aemeasurable]
  have h5 (y : ℝ) : ∫⁻ x, ENNReal.ofReal (k x y ^ 2) ≤ ENNReal.ofReal (4 / δ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (H1.sq (K.spl y)).integrable_sq
      (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (K.diag_le D.dom hδ y)
  refine (mul_le_mul_right (lintegral_mono h5) _).trans ?_
  rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))

end OracleCount.RegularSecond.LineSpline
