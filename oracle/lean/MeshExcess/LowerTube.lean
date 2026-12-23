module

public import MeshExcess.LowerHalf
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # A Gaussian walk in a tube and in a cone

Lemmas 5, 6 and 8 of `oracle/notes/wip/mesh-lower.md`, for steps of any widths.

* `stay_cone`: from x the walk satisfies |y - x| ≤ 1 + t at all times t with probability at
  least 1/4.
* `stay_block`: a short block of the walk stays near x and ends in a half-line.
* `stay_tube`: the walk follows a given curve f with slopes at most Λ up to the error ρ, on a time
  interval of length T, with probability at least c. Here c depends on ρ, Λ and T only. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk

/-! ### The cone -/

theorem exp_mean (c : ℝ) : ∫ z, Real.exp (c*z) ∂nor = Real.exp (c^2/2) := by
  have := tilt c fun _ => 1
  simpa using this

theorem cosh_int (u c : ℝ) : Integrable (fun z => Real.cosh (u + c*z)) nor := by
  have h1 : Integrable (fun z : ℝ => Real.exp (c * z)) nor := integrable_exp_mul_gaussianReal _
  have h2 : Integrable (fun z : ℝ => Real.exp (-c * z)) nor := integrable_exp_mul_gaussianReal _
  refine (((h1.const_mul (Real.exp u)).add (h2.const_mul (Real.exp (-u)))).div_const 2).congr
    (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply, Real.cosh_eq, ← Real.exp_add]
  congr 3; ring

theorem cosh_mean (u c : ℝ) :
    ∫ z, Real.cosh (u + c*z) ∂nor = Real.exp (c^2/2) * Real.cosh u := by
  have h1 : Integrable (fun z : ℝ => Real.exp (c * z)) nor := integrable_exp_mul_gaussianReal _
  have h2 : Integrable (fun z : ℝ => Real.exp (-c * z)) nor := integrable_exp_mul_gaussianReal _
  have e (z : ℝ) : Real.cosh (u + c*z) =
      Real.exp u / 2 * Real.exp (c*z) + Real.exp (-u) / 2 * Real.exp (-c*z) := by
    rw [Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add, neg_mul]; ring
  simp only [e]
  rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
    exp_mean, exp_mean, Real.cosh_eq, neg_sq]
  ring

theorem stay_cone (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    1/4 ≤ stay n a (fun k => {y | |y - x| ≤ 1 + clock a k}) x := by
  let C : ℝ := 2 * Real.exp (-1)
  have hC : 0 < C := by positivity
  have hC2 : C ≤ 3/4 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    simp only [C]; nlinarith [Real.exp_pos (-1:ℝ)]
  let v (k : ℕ) (y : ℝ) : ℝ := 1 - C * (Real.exp (-(clock a k)/2) * Real.cosh (y - x))
  have h0 : (1/4:ℝ) ≤ v 0 x := by
    simp only [v, clock_zero, neg_zero, zero_div, Real.exp_zero, sub_self, Real.cosh_zero, mul_one]
    linarith
  refine h0.trans (barrier (v := v) (fun k => ?_) (fun y => ?_) (fun k _ y hy => ?_)
    (fun k _ y => ?_) (fun k _ y _ => le_of_eq ?_) x)
  · exact measurableSet_le (by fun_prop) measurable_const
  · have : 0 ≤ C * (Real.exp (-(clock a n)/2) * Real.cosh (y - x)) := by
      have := Real.cosh_pos (y-x); positivity
    simp only [v]; linarith
  · have ht := clock_nonneg a k
    have hy' : 1 + clock a k < |y - x| := not_le.1 hy
    have h1 : Real.exp (1 + clock a k) / 2 ≤ Real.cosh (y - x) := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      have := Real.exp_le_exp.2 hy'.le
      have := Real.exp_pos (-|y-x|)
      linarith
    have h2 : Real.exp (-1) * (Real.exp (-(clock a k)/2) * Real.exp (1 + clock a k)) =
        Real.exp (clock a k / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 : 1 ≤ Real.exp (clock a k / 2) := Real.one_le_exp (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ C * Real.exp (-(clock a k)/2) by positivity)
    simp only [v]
    have h5 : C * Real.exp (-(clock a k)/2) * (Real.exp (1 + clock a k) / 2) =
        Real.exp (clock a k / 2) := by rw [← h2]; simp only [C]; ring
    linarith
  · have := cosh_int (y - x) (a k)
    refine (integrable_const (1:ℝ)).sub
      ((this.const_mul (Real.exp (-(clock a (k+1))/2))).const_mul C) |>.congr
        (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply]; congr 4; ring
  · have e (z : ℝ) : y + a k * z - x = y - x + a k * z := by ring
    simp only [v, e]
    rw [integral_sub (integrable_const _) (((cosh_int _ _).const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, cosh_mean, ← mul_assoc (Real.exp _), ← Real.exp_add,
      clock_succ]
    simp only [integral_const, probReal_univ, one_smul]
    congr 4; ring

/-! ### A short block -/

theorem sq_int (u c : ℝ) : Integrable (fun z => (u + c*z)^2) nor := by
  have h1 : MemLp (fun z : ℝ => u + c*z) 2 nor :=
    (memLp_const u).add ((memLp_id_gaussianReal 2).const_mul c)
  exact h1.integrable_sq

theorem sq_mean (u c : ℝ) : ∫ z, (u + c*z)^2 ∂nor = u^2 + c^2 := by
  have h1 : Integrable (fun z : ℝ => z) nor := memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  have h2 : Integrable (fun z : ℝ => z^2) nor := (memLp_id_gaussianReal 2).integrable_sq
  have m1 : ∫ z, z ∂nor = 0 := integral_id_gaussianReal
  have m2 : ∫ z, z^2 ∂nor = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa using h
  have e (z : ℝ) : (u + c*z)^2 = u^2 + (2*u*c) * z + c^2 * z^2 := by ring
  have h3 : Integrable (fun z : ℝ => u^2 + (2*u*c) * z) nor :=
    (integrable_const _).add (h1.const_mul _)
  simp only [e]
  rw [integral_add h3 (h2.const_mul _), integral_add (integrable_const _) (h1.const_mul _),
    integral_const_mul, integral_const_mul,
    m1, m2]
  simp

theorem setInd_abs (G : Set ℝ) (y : ℝ) : |G.indicator (fun _ => (1:ℝ)) y| ≤ 1 := by
  have := ind_bounds G y
  rw [abs_of_nonneg this.1]; exact this.2

/-- The walk stays within ρ of x and ends in G. -/
theorem stay_block {n : ℕ} {a : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {G : Set ℝ} (hG : MeasurableSet G)
    (x : ℝ) : heat (G.indicator fun _ => 1) (rest a n 0) x - clock a n / ρ^2 ≤
      stay n a (fun k => if k = n then {y | y ∈ G ∧ |y - x| ≤ ρ} else {y | |y - x| ≤ ρ}) x := by
  have hh : Measurable (G.indicator fun _ : ℝ => (1:ℝ)) := measurable_const.indicator hG
  have hK := setInd_abs G
  let v (k : ℕ) (y : ℝ) : ℝ := heat (G.indicator fun _ => 1) (rest a n k) y -
    ((y - x)^2 + rest a n k)/ρ^2
  have h0 : v 0 x = heat (G.indicator fun _ => 1) (rest a n 0) x - clock a n / ρ^2 := by
    simp only [v]
    rw [rest_coe a (Nat.zero_le n), clock_zero]; ring
  have hm : MeasurableSet {y : ℝ | |y - x| ≤ ρ} := measurableSet_le (by fun_prop) measurable_const
  have hle (k : ℕ) (y : ℝ) : heat (G.indicator fun _ => 1) (rest a n k) y ≤ 1 :=
    (le_abs_self _).trans (heat_abs hK _ _)
  have hout (k : ℕ) (y : ℝ) (hy : ¬ |y - x| ≤ ρ) : v k y ≤ 0 := by
    have h1 : ρ^2 ≤ (y-x)^2 := by
      rw [← sq_abs (y-x)]; exact pow_le_pow_left₀ hρ.le (not_le.1 hy).le 2
    have h2 : 1 ≤ ((y - x)^2 + rest a n k)/ρ^2 := by
      rw [one_le_div (by positivity)]
      have := (rest a n k).coe_nonneg
      linarith
    have := hle k y
    simp only [v]; linarith
  rw [← h0]
  refine barrier (v := v) (fun k => ?_) (fun y => ?_) (fun k _ y hy => ?_)
    (fun k _ y => ?_) (fun k hk y _ => le_of_eq ?_) x
  · split_ifs
    · exact hG.inter hm
    · exact hm
  · have : 0 ≤ ((y - x)^2 + rest a n n)/ρ^2 := by positivity
    have := hle n y
    simp only [v]; linarith
  · split_ifs at hy with h
    · by_cases h2 : |y - x| ≤ ρ
      · have h3 : y ∉ G := fun h3 => hy ⟨h3, h2⟩
        have : 0 ≤ ((y - x)^2 + rest a n k)/ρ^2 := by positivity
        subst h
        simp only [v] at this ⊢
        rw [rest_self, heat_zero, indicator_of_notMem h3] at *
        linarith
      · exact hout k y h2
    · exact hout k y hy
  · have h1 : Integrable (fun z => (y - x + a k*z)^2 + (rest a n (k+1) : ℝ)) nor :=
      (sq_int (y - x) (a k)).add (integrable_const _)
    have h2 : Integrable (fun z => heat (G.indicator fun _ => 1) (rest a n (k+1)) (y + a k*z))
        nor := (integrable_const (1:ℝ)).mono'
      ((heat_meas hh _).comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun z => heat_abs hK _ _)
    refine (h2.sub (h1.div_const (ρ^2))).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply, v]; congr 3; ring
  · have h1 : Integrable (fun z => (y - x + a k*z)^2 + (rest a n (k+1) : ℝ)) nor :=
      (sq_int (y - x) (a k)).add (integrable_const _)
    have h2 : Integrable (fun z => heat (G.indicator fun _ => 1) (rest a n (k+1)) (y + a k*z))
        nor := (integrable_const (1:ℝ)).mono'
      ((heat_meas hh _).comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun z => heat_abs hK _ _)
    have e (z : ℝ) : y + a k * z - x = y - x + a k * z := by ring
    simp only [v, e]
    rw [integral_sub h2 (h1.div_const (ρ^2)), heat_step hh hK, ← rest_step a hk,
      integral_div]
    congr 2
    have h3 : ∫ z, ((y - x + a k*z)^2 + (rest a n (k+1) : ℝ)) ∂nor =
        (y - x)^2 + a k^2 + rest a n (k+1) := by
      rw [integral_add (sq_int _ _) (integrable_const _), sq_mean]; simp
    rw [h3, rest_step a hk, NNReal.coe_add, sqn_coe]; ring

theorem mid_mass (s : ℝ≥0) : (gaussianReal 0 s).real (Ioo (-(√s/10)) (√s/10)) ≤ 1/10 := by
  have hs : 0 ≤ √(s:ℝ) := Real.sqrt_nonneg _
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√s)
  have e : NNReal.mk ((√(s:ℝ))^2) (sq_nonneg _) = s := NNReal.eq (Real.sq_sqrt s.coe_nonneg)
  rw [mul_zero, mul_one, e] at h
  rw [← h, map_measureReal_apply (by fun_prop) measurableSet_Ioo]
  have h1 : (fun z => √(s:ℝ) * z) ⁻¹' Ioo (-(√s/10)) (√s/10) ⊆ Ioo (-(1/10)) (1/10) := by
    intro z hz
    simp only [mem_preimage, mem_Ioo] at hz ⊢
    constructor
    · by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hs
      linarith [hz.1]
    · by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hs
      linarith [hz.2]
  refine (measureReal_mono h1).trans ?_
  have h2 : (gaussianReal 0 1).real (Ioo (-(1/10)) (1/10)) =
      ∫ x in Ioo (-(1/10):ℝ) (1/10), gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Ioo fun x _ => gaussianPDFReal_nonneg _ _ _
  rw [h2]
  have hpi : 2 ≤ √(2 * Real.pi) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith [Real.two_le_pi]
  have h3 (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1/2 := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    have h4 : Real.exp (-(x-0)^2/2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (x-0)])
    have h5 : (√(2 * Real.pi))⁻¹ ≤ 1/2 := by
      rw [one_div]; exact inv_anti₀ two_pos hpi
    calc _ ≤ (1/2:ℝ) * 1 := mul_le_mul h5 h4 (Real.exp_pos _).le (by norm_num)
      _ = _ := mul_one _
  refine (setIntegral_mono (integrable_gaussianPDFReal 0 1).integrableOn
    (integrableOn_const (by simp)) h3).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num)]; norm_num

/-- A normal variable is below minus a tenth of its deviation with probability at least 9/20. -/
theorem heat_side {s : ℝ≥0} {x : ℝ} {G : Set ℝ} (hG : MeasurableSet G)
    (h : (∀ z ≤ -(√s/10), x + z ∈ G) ∨ (∀ z ≥ √s/10, x + z ∈ G)) :
    9/20 ≤ heat (G.indicator fun _ => 1) s x := by
  have h1 : heat (G.indicator fun _ => 1) s x = (gaussianReal 0 s).real ((x + ·) ⁻¹' G) := by
    have hm : MeasurableSet ((x + ·) ⁻¹' G) := (measurable_const_add x) hG
    rw [heat, ← integral_indicator_one hm]; rfl
  have hsym : (gaussianReal 0 s).real (Iic (-(√s/10))) = (gaussianReal 0 s).real (Ici (√s/10)) := by
    have h2 := gaussianReal_map_neg (μ := 0) (v := s)
    rw [neg_zero] at h2
    conv_lhs => rw [← h2]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1; ext z; simp
  have htot : 1 ≤ (gaussianReal 0 s).real (Iic (-(√s/10))) +
      (gaussianReal 0 s).real (Ioo (-(√s/10)) (√s/10)) + (gaussianReal 0 s).real (Ici (√s/10)) := by
    have hu : (univ : Set ℝ) ⊆ Iic (-(√s/10)) ∪ Ioo (-(√s/10)) (√s/10) ∪ Ici (√s/10) := by
      intro z _
      simp only [mem_union, mem_Iic, mem_Ioo, mem_Ici]
      rcases le_or_gt z (-(√s/10)) with h | h
      · exact .inl (.inl h)
      · rcases lt_or_ge z (√s/10) with h' | h'
        · exact .inl (.inr ⟨h, h'⟩)
        · exact .inr h'
    have h3 := measureReal_mono (μ := gaussianReal 0 s) hu
    rw [probReal_univ] at h3
    refine h3.trans ((measureReal_union_le _ _).trans ?_)
    linarith [measureReal_union_le (μ := gaussianReal 0 s) (Iic (-(√s/10)))
      (Ioo (-(√s/10)) (√s/10))]
  have hmid := mid_mass s
  rw [h1]
  rcases h with h | h
  · have := measureReal_mono (μ := gaussianReal 0 s)
      (show Iic (-(√s/10)) ⊆ (x + ·) ⁻¹' G from fun z hz => h z hz)
    linarith
  · have := measureReal_mono (μ := gaussianReal 0 s)
      (show Ici (√s/10) ⊆ (x + ·) ⁻¹' G from fun z hz => h z hz)
    linarith

/-! ### The tube -/

/-- One block: the walk stays within ρ of f and ends within ρ/2. -/
theorem tube_block {n : ℕ} {a f : ℕ → ℝ} {ρ Λ x : ℝ} (hρ : 0 < ρ) (hΛ : 0 ≤ Λ)
    (hf : ∀ k ≤ n, |f k - f 0| ≤ Λ * clock a k) (h1 : clock a n ≤ ρ^2/200)
    (h2 : Λ * √(clock a n) ≤ 1/10) (hx : |x - f 0| ≤ ρ/2) :
    1/4 ≤ stay n a (fun k => if k = n then {y | |y - f n| ≤ ρ/2} else {y | |y - f k| ≤ ρ}) x := by
  set s := clock a n with hs
  have hs0 : 0 ≤ s := clock_nonneg a n
  have hrs : (rest a n 0 : ℝ) = s := by rw [rest_coe a (Nat.zero_le n), clock_zero, sub_zero]
  have hq : √s ≤ ρ/14 := by
    refine Real.sqrt_le_sqrt h1 |>.trans ?_
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg ρ]
  have hfs : Λ * s ≤ √s/10 := by
    have : Λ * s = Λ * √s * √s := by rw [mul_assoc, Real.mul_self_sqrt hs0]
    rw [this]; nlinarith [Real.sqrt_nonneg s]
  have hfk (k : ℕ) (hk : k ≤ n) : |f k - f 0| ≤ √s/10 :=
    (hf k hk).trans ((mul_le_mul_of_nonneg_left (clock_mono a hk) hΛ).trans hfs)
  have key (G : Set ℝ) (hG : MeasurableSet G)
      (h : (∀ z ≤ -(√s/10), x + z ∈ G) ∨ (∀ z ≥ √s/10, x + z ∈ G))
      (hsub : ∀ y ∈ G, |y - x| ≤ ρ/4 → |y - f n| ≤ ρ/2) : 1/4 ≤ stay n a
        (fun k => if k = n then {y | |y - f n| ≤ ρ/2} else {y | |y - f k| ≤ ρ}) x := by
    have hρ4 : 0 < ρ/4 := by positivity
    have b1 := stay_block (n := n) (a := a) hρ4 hG x
    have b2 := heat_side (s := rest a n 0) (x := x) hG (by rwa [hrs])
    have b3 : s / (ρ/4)^2 ≤ 2/25 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have m1 (c r : ℝ) : MeasurableSet {y : ℝ | |y - c| ≤ r} :=
      measurableSet_le (by fun_prop) measurable_const
    have b4 : (1/4:ℝ) ≤ _ := le_trans (by rw [← hs]; linarith) b1
    refine b4.trans (stay_mono (fun k => ?_) (fun k => ?_) (fun k hk y hy => ?_) x)
    · split_ifs; exacts [hG.inter (m1 _ _), m1 _ _]
    · split_ifs; exacts [m1 _ _, m1 _ _]
    · split_ifs at hy ⊢ with h
      · exact hsub y hy.1 hy.2
      · have e1 := hfk k hk
        have hy' : |y - x| ≤ ρ/4 := hy
        rw [abs_le] at *
        change |y - f k| ≤ ρ
        rw [abs_le]; constructor <;> linarith [e1.1, e1.2, hy'.1, hy'.2, hx.1, hx.2]
  have e1 := hfk n le_rfl
  rw [abs_le] at e1 hx
  rcases le_total (f 0) x with h | h
  · refine key (Iic (x - √s/10)) measurableSet_Iic (.inl fun z hz => ?_) fun y hy hyx => ?_
    · change x + z ≤ x - √s/10; linarith
    · have hy' : y ≤ x - √s/10 := hy
      rw [abs_le] at hyx ⊢
      constructor <;> linarith [e1.1, e1.2, hyx.1]
  · refine key (Ici (x + √s/10)) measurableSet_Ici (.inr fun z hz => ?_) fun y hy hyx => ?_
    · change x + √s/10 ≤ x + z; linarith
    · have hy' : x + √s/10 ≤ y := hy
      rw [abs_le] at hyx ⊢
      constructor <;> linarith [e1.1, e1.2, hyx.2]

theorem clock_shift (a : ℕ → ℝ) (m k : ℕ) :
    clock (fun l => a (m+l)) k = clock a (m+k) - clock a m := by
  simp only [clock, Finset.sum_range_add]; ring

/-- Finitely many blocks. -/
theorem tube_blocks {ρ Λ τ : ℝ} (hρ : 0 < ρ) (hΛ : 0 ≤ Λ) (hτ : 0 < τ) (h1 : 2*τ ≤ ρ^2/200)
    (h2 : Λ * √(2*τ) ≤ 1/10) (N : ℕ) : ∀ {n : ℕ} {a f : ℕ → ℝ} {x : ℝ},
    (∀ k < n, a k ^ 2 ≤ τ) → clock a n ≤ N * τ →
    (∀ i j, i ≤ j → j ≤ n → |f j - f i| ≤ Λ * (clock a j - clock a i)) → |x - f 0| ≤ ρ/2 →
    (1/4)^(N+1) ≤ stay n a (fun k => {y | |y - f k| ≤ ρ}) x := by
  have m1 (c r : ℝ) : MeasurableSet {y : ℝ | |y - c| ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  have short {n : ℕ} {a f : ℕ → ℝ} {x : ℝ} (hn : clock a n ≤ 2*τ)
      (hf : ∀ i j, i ≤ j → j ≤ n → |f j - f i| ≤ Λ * (clock a j - clock a i))
      (hx : |x - f 0| ≤ ρ/2) : 1/4 ≤ stay n a
        (fun k => if k = n then {y | |y - f n| ≤ ρ/2} else {y | |y - f k| ≤ ρ}) x := by
    refine tube_block hρ hΛ (fun k hk => ?_) (hn.trans h1) ?_ hx
    · have := hf 0 k (Nat.zero_le k) hk
      rwa [clock_zero, sub_zero] at this
    · exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) hΛ).trans h2
  have last {n : ℕ} {a f : ℕ → ℝ} {x : ℝ} (hn : clock a n ≤ 2*τ)
      (hf : ∀ i j, i ≤ j → j ≤ n → |f j - f i| ≤ Λ * (clock a j - clock a i))
      (hx : |x - f 0| ≤ ρ/2) (N : ℕ) :
      (1/4)^(N+1) ≤ stay n a (fun k => {y | |y - f k| ≤ ρ}) x := by
    have h3 : ((1:ℝ)/4)^(N+1) ≤ 1/4 := by
      calc _ ≤ ((1:ℝ)/4)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = _ := pow_one _
    refine (h3.trans (short hn hf hx)).trans (stay_mono (fun k => ?_) (fun k => m1 _ _)
      (fun k _ y hy => ?_) x)
    · split_ifs; exacts [m1 _ _, m1 _ _]
    · split_ifs at hy with h
      · subst h
        have hy' : |y - f k| ≤ ρ/2 := hy
        change |y - f k| ≤ ρ; linarith
      · exact hy
  induction N with
  | zero =>
    intro n a f x _ hn hf hx
    exact last (hn.trans (by simp; positivity)) hf hx 0
  | succ N ih =>
    intro n a f x ha hn hf hx
    by_cases hs : clock a n ≤ 2*τ
    · exact last hs hf hx _
    -- the first block
    have hex : ∃ m, τ ≤ clock a m := ⟨n, by linarith [not_le.1 hs]⟩
    classical
    let m := Nat.find hex
    have hm : τ ≤ clock a m := Nat.find_spec hex
    have hmn : m ≤ n := Nat.find_min' hex (by linarith [not_le.1 hs])
    have hm0 : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, clock_zero] at hm; linarith
    have hm2 : clock a m ≤ 2*τ := by
      obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
      have h3 : ¬ τ ≤ clock a p := Nat.find_min hex (show p < m by omega)
      have h4 := ha p (by omega)
      rw [hp, Nat.succ_eq_add_one, clock_succ]; linarith [not_le.1 h3]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hmn
    have h3 := short hm2 (fun i j hij hj => hf i j hij (hj.trans hmn)) hx
    have h4 := stay_append (n := r) (m := m) (a := a) (D := fun k => {y | |y - f k| ≤ ρ})
      (fun k => m1 _ _) (E := {y | |y - f m| ≤ ρ/2}) (m1 _ _) (c := (1/4)^(N+1))
      (fun y hy => ?_) x
    · rw [hr, pow_succ]
      refine le_trans ?_ h4
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    · refine ih (a := fun k => a (m+k)) (f := fun k => f (m+k)) (fun k hk => ha _ (by omega)) ?_
        (fun i j hij hj => ?_) hy
      · rw [clock_shift, ← hr]; push_cast at hn; linarith
      · rw [clock_shift, clock_shift]
        have := hf (m+i) (m+j) (by omega) (by omega)
        rwa [sub_sub_sub_cancel_right]

/-- **The tube.** -/
theorem stay_tube {ρ Λ T : ℝ} (hρ : 0 < ρ) (hΛ : 0 ≤ Λ) : ∃ μ > 0, ∃ c > 0,
    ∀ {n : ℕ} {a f : ℕ → ℝ} {x : ℝ}, (∀ k < n, a k ^ 2 ≤ μ) → clock a n ≤ T →
    (∀ i j, i ≤ j → j ≤ n → |f j - f i| ≤ Λ * (clock a j - clock a i)) → |x - f 0| ≤ ρ/2 →
    c ≤ stay n a (fun k => {y | |y - f k| ≤ ρ}) x := by
  let τ : ℝ := min (ρ^2/400) (1/(200*(Λ+1)^2))
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have h1 : 2*τ ≤ ρ^2/200 := by linarith [min_le_left (ρ^2/400) (1/(200*(Λ+1)^2))]
  have h2 : Λ * √(2*τ) ≤ 1/10 := by
    have h3 : √(2*τ) ≤ 1/(10*(Λ+1)) := by
      rw [Real.sqrt_le_left (by positivity)]
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) two_pos.le).trans_eq ?_
      field_simp; norm_num
    refine (mul_le_mul_of_nonneg_left h3 hΛ).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨τ, hτ, (1/4)^(⌈T/τ⌉₊+1), by positivity, fun ha hn hf hx => ?_⟩
  refine tube_blocks hρ hΛ hτ h1 h2 _ ha (hn.trans ?_) hf hx
  rw [← div_le_iff₀ hτ]; exact Nat.le_ceil _

end OracleCount.MeshExcess
