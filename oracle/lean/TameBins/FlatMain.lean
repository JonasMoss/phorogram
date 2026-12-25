module

public import TameBins.FlatLaw
public import TameBins.FlatVector
import Mathlib.Tactic

/-!
# The limit on flat intervals

`flat_limit` is `FlatLimit`: the centred greatest counts of the problems on disjoint flat intervals,
divided by `√n`, converge jointly to independent centred Rayleigh variables with factors `√p_k`,
together with their second moments.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open OracleCount (Batch draw)
open OracleCount.CLT

variable {f : ℝ → ℝ} {K : ℕ} {J : Fin K → Set ℝ}

/-! ### Moments of the Rayleigh law -/

theorem rayleigh_abs : Integrable (fun z => z) rayleigh :=
  ((integrable_const (1:ℝ)).add rayleigh_sq).mono' aestronglyMeasurable_id (ae_of_all _ fun z => by
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]; constructor <;> nlinarith)

theorem rayleigh_mean : ∫ z, z ∂rayleigh = √(Real.pi/2) := by
  have h := rayleigh_layer one_pos (g := fun x : ℝ => x) (g' := fun _ => 1) (C := 1) hasDerivAt_id
    continuous_const fun x hx => by rw [norm_one]; linarith
  simp only [Real.sqrt_one, one_mul, mul_one, smul_eq_mul, zero_add] at h
  have h2 := integral_gaussian_Ioi (1/2)
  rw [h]
  have e : ∀ x : ℝ, Real.exp (-(x^2/2)) = Real.exp (-(1/2)*x^2) := fun x => by congr 1; ring
  simp only [e, h2]
  rw [show Real.pi/(1/2) = 2^2*(Real.pi/2) by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-! ### Smooth functions -/

theorem smooth_one : Smooth fun _ => 1 :=
  ⟨fun _ => 0, 0, fun x => hasDerivAt_const x 1, continuous_const, fun x _ => by simp⟩

theorem smooth_id : Smooth fun x => (x:ℂ) :=
  ⟨fun _ => 1, 1, fun x => Complex.ofRealCLM.hasDerivAt, continuous_const, fun x hx => by
    simp only [norm_one]; linarith⟩

theorem smooth_sq : Smooth fun x => ((x^2 : ℝ) : ℂ) :=
  ⟨fun x => ((2*x:ℝ):ℂ), 2, fun x => by
    have h := (hasDerivAt_pow 2 x).ofReal_comp
    simpa using h, by fun_prop, fun x hx => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith⟩

theorem smooth_exp (t : ℝ) : Smooth fun x => Complex.exp ((x*t : ℝ) * Complex.I) :=
  ⟨fun x => Complex.exp ((x*t : ℝ) * Complex.I) * (t * Complex.I), |t|, fun x => by
    have h1 : HasDerivAt (fun x : ℝ => ((x*t : ℝ) : ℂ) * Complex.I) (t * Complex.I) x := by
      have h := ((hasDerivAt_id x).mul_const t).ofReal_comp.mul_const Complex.I
      simpa using h
    exact h1.cexp, by fun_prop, fun x hx => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg t]⟩

/-! ### Flat intervals of a density -/

theorem flat_ends (hf : Density f) {I : Set ℝ} (h : IsFlat f I) :
    0 < (law f).real I ∧ (law f).real (Ico (sInf I) (sSup I)) = (law f).real I := by
  have := hf.prob
  obtain ⟨c, hc, h1, h2, h3⟩ := h.shape hf
  constructor
  · rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top _ _⟩
    have hm : MeasurableSet I := h.isOpen.measurableSet
    have e : law f I = ∫⁻ x in I, ENNReal.ofReal c := by
      rw [law, withDensity_apply _ hm]
      exact setLIntegral_congr_fun_ae hm (h3.mono fun x hx hxI => by rw [hx hxI])
    rw [e, setLIntegral_const]
    exact ENNReal.mul_pos (by simpa using hc) (by
      rw [h2, Real.volume_Ioo]; simpa using h1)
  · conv_rhs => rw [h2]
    have h4 : (Ico (sInf I) (sSup I) : Set ℝ) =ᵐ[law f] Ioo (sInf I) (sSup I) :=
      (withDensity_absolutelyContinuous _ _).ae_le Ioo_ae_eq_Ico.symm
    exact measureReal_congr h4

theorem ico_disjoint {a b a' b' : ℝ} (h : Disjoint (Ioo a b) (Ioo a' b')) :
    Disjoint (Ico a b) (Ico a' b') := by
  rw [disjoint_left] at h ⊢
  intro x hx hx'
  obtain ⟨y, h1, h2⟩ := exists_between (lt_min hx.2 hx'.2)
  exact h ⟨hx.1.trans_lt h1, h2.trans_le (min_le_left _ _)⟩
    ⟨hx'.1.trans_lt h1, h2.trans_le (min_le_right _ _)⟩

/-- The scaled number of meetings in the flat interval `J k`. -/
def scaled (J : Fin K → Set ℝ) (n : ℕ) (X : Fin n → ℝ) (k : Fin K) : ℝ :=
  (flatNo (sInf (J k)) (sSup (J k)) X : ℝ)/√n

/-- `prod_limit` for the flat intervals of a density. -/
theorem flat_prod (hf : Density f) (hJ : ∀ k, IsFlat f (J k))
    (hd : Pairwise fun i j => Disjoint (J i) (J j)) {G : Fin K → ℝ → ℂ} (hG : ∀ k, Smooth (G k)) :
    Tendsto (fun n : ℕ => ∫ X, ∏ k, G k (scaled J n X k) ∂samples f n) atTop
      (𝓝 (∏ k, ∫ z, G k (√((law f).real (J k)) * z) ∂rayleigh)) := by
  have := hf.prob
  have h := prod_limit (μ := law f) (a := fun k => sInf (J k)) (b := fun k => sSup (J k))
    (fun k => ((hJ k).shape hf).choose_spec.2.1) (fun i j hij => ico_disjoint (by
      obtain ⟨-, -, -, h1, -⟩ := (hJ i).shape hf
      obtain ⟨-, -, -, h2, -⟩ := (hJ j).shape hf
      rw [← h1, ← h2]; exact hd hij)) (fun n k => flat_restricts hf (hJ k) n)
    (fun k => by rw [(flat_ends hf (hJ k)).2]; exact (flat_ends hf (hJ k)).1) hG
  simp only [(flat_ends hf (hJ _)).2] at h
  exact h

/-- The case of one interval and a real function. -/
theorem flat_one (hf : Density f) (hJ : ∀ k, IsFlat f (J k))
    (hd : Pairwise fun i j => Disjoint (J i) (J j)) (k : Fin K) {g : ℝ → ℝ}
    (hg : Smooth fun x => (g x : ℂ)) :
    Tendsto (fun n : ℕ => ∫ X, g (scaled J n X k) ∂samples f n) atTop
      (𝓝 (∫ z, g (√((law f).real (J k)) * z) ∂rayleigh)) := by
  classical
  have h := flat_prod hf hJ hd (G := fun j => if j = k then fun x => (g x : ℂ) else fun _ => 1)
    fun j => by by_cases h : j = k <;> simp only [h, ite_true, ite_false]
                · exact hg
                · exact smooth_one
  have e (v : Fin K → ℝ) :
      ∏ j, (if j = k then fun x => (g x : ℂ) else fun _ => (1:ℂ)) (v j) = (g (v k) : ℂ) := by
    rw [Finset.prod_eq_single k (fun j _ hj => by simp [hj]) (by simp)]; simp
  have e' : ∏ j, ∫ z, (if j = k then fun x => (g x : ℂ) else fun _ => (1:ℂ))
      (√((law f).real (J j)) * z) ∂rayleigh =
      ((∫ z, g (√((law f).real (J k)) * z) ∂rayleigh : ℝ) : ℂ) := by
    rw [Finset.prod_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
    simp only [ite_true]; exact integral_ofReal
  rw [e'] at h
  simp only [e] at h
  refine ((Complex.continuous_re.tendsto _).comp h).congr fun n => ?_
  simp only [Function.comp]
  rw [show ∫ X, ((g (scaled J n X k) : ℝ) : ℂ) ∂samples f n =
    ((∫ X, g (scaled J n X k) ∂samples f n : ℝ) : ℂ) from integral_ofReal, Complex.ofReal_re]

/-- **The joint limit on flat intervals.** -/
theorem flat_limit : FlatLimit := by
  intro f hf K J hJ hd
  have hpr := hf.prob_samples
  set p : Fin K → ℝ := fun k => (law f).real (J k) with hp
  set c : ℝ := √(Real.pi/2) with hc
  let ν : Measure (Fin K → ℝ) := Measure.pi fun k => rayleigh.map fun z => √(p k) * (z - c)
  have hmap (k) : Measurable fun z : ℝ => √(p k) * (z - c) := by fun_prop
  have hν (k) : IsProbabilityMeasure (rayleigh.map fun z => √(p k) * (z - c)) :=
    (Measure.isProbabilityMeasure_map_iff (hmap k).aemeasurable).mpr inferInstance
  -- the centred numbers of meetings
  let m (n : ℕ) (k : Fin K) : ℝ := ∫ X, scaled J n X k ∂samples f n
  let Z (n : ℕ) (X : Fin n → ℝ) (k : Fin K) : ℝ := scaled J n X k - m n k
  have hsm (n k) : Measurable fun X : Fin n → ℝ => scaled J n X k :=
    ((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp (measurable_flatNo _ _)).div_const _
  have hZm (n) : Measurable (Z n) := Measurable.of_eval fun k => (hsm n k).sub_const _
  have hsb (n k) (X : Fin n → ℝ) : |scaled J n X k| ≤ n/√n := by
    rw [abs_of_nonneg (by unfold scaled; positivity)]
    have : (flatNo (sInf (J k)) (sSup (J k)) X : ℝ) ≤ n := by exact_mod_cast flatNo_le _ _ X
    unfold scaled; gcongr
  have hs2 (n k) : MemLp (fun X => scaled J n X k) 2 (samples f n) :=
    .of_bound (hsm n k).aestronglyMeasurable _ (ae_of_all _ (hsb n k))
  have hZ2 (n k) : MemLp (fun X => Z n X k) 2 (samples f n) := (hs2 n k).sub (memLp_const _)
  have m1 (k) : Tendsto (fun n => m n k) atTop (𝓝 (√(p k) * c)) := by
    have h := flat_one hf hJ hd k (g := fun x => x) smooth_id
    rwa [integral_const_mul, rayleigh_mean] at h
  have m2 (k) : Tendsto (fun n => ∫ X, scaled J n X k ^ 2 ∂samples f n) atTop
      (𝓝 (∫ z, (√(p k) * z)^2 ∂rayleigh)) := flat_one hf hJ hd k (g := fun x => x^2) smooth_sq
  have i2 (k) : Integrable (fun z => (√(p k) * z)^2) rayleigh := by
    simp only [mul_pow]; exact rayleigh_sq.const_mul _
  -- the count is the number of meetings
  have hae (n) : (fun X k => cen f (onFlat winHi f (J k)) n X) =ᵐ[samples f n] Z n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ae_of_all _ fun X => funext fun k => ?_
      simp [cen, Z, m, scaled]
    have h1 : ∀ᵐ X ∂samples f n, ∀ k, onFlat winHi f (J k) n (draw n X) =
        flatNo (sInf (J k)) (sSup (J k)) X := ae_all_iff.mpr fun k => flat_hi hf (hJ k) hn
    filter_upwards [h1] with X hX
    funext k
    have h2 : ∫ Y, onFlat winHi f (J k) n (draw n Y) ∂samples f n =
        ∫ Y, (flatNo (sInf (J k)) (sSup (J k)) Y : ℝ) ∂samples f n :=
      integral_congr_ae (h1.mono fun Y hY => hY k)
    simp only [cen, hX k, h2, Z, m, scaled, integral_div, sub_div]
  -- the moments of the limit
  have hev (k) {g : ℝ → ℝ} (hg : Continuous g) :
      ∫ z, g (z k) ∂ν = ∫ z, g (√(p k) * (z - c)) ∂rayleigh := by
    have h1 := (measurePreserving_eval (fun k => rayleigh.map fun z => √(p k) * (z - c)) k)
    have h2 := integral_map (μ := ν) (measurable_pi_apply k).aemeasurable
      (f := g) hg.aestronglyMeasurable
    rw [← h2]
    change ∫ y, g y ∂(ν.map (Function.eval k)) = _
    rw [h1.map_eq, integral_map (hmap k).aemeasurable hg.aestronglyMeasurable]
  have hν2 (k) : Integrable (fun z : Fin K → ℝ => z k ^ 2) ν := by
    have h1 := (measurePreserving_eval (fun k => rayleigh.map fun z => √(p k) * (z - c)) k)
    refine h1.integrable_comp_of_integrable (g := fun y : ℝ => y^2) ?_
    refine (integrable_map_measure (by fun_prop) (hmap k).aemeasurable).mpr ?_
    have h2 := ((rayleigh_sq.sub (rayleigh_abs.const_mul (2*c))).add
      (integrable_const (c^2))).const_mul (√(p k)^2)
    refine h2.congr (ae_of_all _ fun z => ?_)
    simp only [Function.comp, Pi.add_apply, Pi.sub_apply]; ring
  have sec (k) : Tendsto (fun n => ∫ X, Z n X k ^ 2 ∂samples f n) atTop (𝓝 (∫ z, z k ^ 2 ∂ν)) := by
    have e (n) : ∫ X, Z n X k ^ 2 ∂samples f n =
        ∫ X, scaled J n X k ^ 2 ∂samples f n - m n k ^ 2 := by
      have h := variance_eq_sub (hs2 n k)
      rw [variance_eq_integral (hsm n k).aemeasurable] at h
      exact h
    have e' : ∫ z, z k ^ 2 ∂ν = ∫ z, (√(p k) * z)^2 ∂rayleigh - (√(p k) * c)^2 := by
      rw [hev k (g := fun x => x^2) (by fun_prop)]
      have h1 : ∀ z : ℝ, (√(p k) * (z - c))^2 =
          (√(p k) * z)^2 - 2*√(p k)^2*c*z + √(p k)^2*c^2 := fun z => by ring
      have i3 : Integrable (fun z => 2*√(p k)^2*c*z) rayleigh := rayleigh_abs.const_mul _
      have i4 : Integrable (fun z => (√(p k) * z)^2 - 2*√(p k)^2*c*z) rayleigh := (i2 k).sub i3
      simp only [h1]
      rw [integral_add i4 (integrable_const _), integral_sub (i2 k) i3, integral_const_mul,
        rayleigh_mean]
      simp only [integral_const, probReal_univ, one_smul, ← hc]; ring
    simp only [e, e']
    exact (m2 k).sub ((m1 k).pow 2)
  have chr (t : Fin K → ℝ) : Tendsto (fun n => ∫ X, Complex.exp ((∑ k, Z n X k * t k : ℝ) *
      Complex.I) ∂samples f n) atTop
      (𝓝 (∫ z, Complex.exp ((∑ k, z k * t k : ℝ) * Complex.I) ∂ν)) := by
    have h1 := flat_prod hf hJ hd (G := fun k x => Complex.exp ((x * t k : ℝ) * Complex.I))
      fun k => smooth_exp (t k)
    have h2 : Tendsto (fun n => ∏ k, Complex.exp ((-(m n k * t k) : ℝ) * Complex.I)) atTop
        (𝓝 (∏ k, Complex.exp ((-(√(p k) * c * t k) : ℝ) * Complex.I))) := by
      refine tendsto_finsetProd _ fun k _ => ?_
      have hcont : Continuous fun x : ℝ => Complex.exp ((-(x * t k) : ℝ) * Complex.I) := by
        fun_prop
      exact (hcont.tendsto _).comp (m1 k)
    have e (n) (X : Fin n → ℝ) : Complex.exp ((∑ k, Z n X k * t k : ℝ) * Complex.I) =
        (∏ k, Complex.exp ((-(m n k * t k) : ℝ) * Complex.I)) *
          ∏ k, Complex.exp ((scaled J n X k * t k : ℝ) * Complex.I) := by
      rw [← Finset.prod_mul_distrib, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← Complex.exp_add]; congr 1; simp only [Z]; push_cast; ring
    have e' : ∫ z, Complex.exp ((∑ k, z k * t k : ℝ) * Complex.I) ∂ν =
        (∏ k, Complex.exp ((-(√(p k) * c * t k) : ℝ) * Complex.I)) *
          ∏ k, ∫ z, Complex.exp ((√(p k) * z * t k : ℝ) * Complex.I) ∂rayleigh := by
      have h3 : ∀ z : Fin K → ℝ, Complex.exp ((∑ k, z k * t k : ℝ) * Complex.I) =
          ∏ k, Complex.exp ((z k * t k : ℝ) * Complex.I) := fun z => by
        rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      simp only [h3]
      rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
        (fun k (x : ℝ) => Complex.exp ((x * t k : ℝ) * Complex.I)), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [integral_map (hmap k).aemeasurable
        (by fun_prop : Continuous fun x : ℝ => Complex.exp ((x * t k : ℝ) * Complex.I)).aestronglyMeasurable,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e']
    simp only [e, integral_const_mul]
    exact h2.mul h1
  refine ⟨fun n => (hZm n).aemeasurable.congr (hae n).symm, fun φ hφ ⟨C, hC⟩ => ?_⟩
  refine (vec_quad (fun n => (hZm n).aemeasurable) chr (fun n k => (hZ2 n k).integrable_sq) hν2 sec
    hφ hC).congr fun n => ?_
  exact integral_congr_ae ((hae n).mono fun X hX => by simp only [← hX])

end TameBins.FlatPiece
