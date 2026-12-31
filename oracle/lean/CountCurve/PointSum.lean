import CountCurve.PointMean

/-! # A lower bound for the cost of every tiling, with weight -9/10 of the loss

The cost with q = -9/10 is a tenth of the bias, less 1.9 times the noise, plus the cross term and the
price. Every tiling of [0,J] costs at least minus the integral over [0,J] of one function of the point
and the path, and the mean of that function is small. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local BrownianRange

variable {a b t u θ : ℝ} {J : ℕ}

/-- The part from the noise. -/
def noisy (J : ℕ) (t : ℝ) (W : Path) : ℝ := ∑ j ∈ Finset.range J, 1.9/2^j *
  (heavy (climb 1 (1.927/√(2^j)) J t W/√(2^j)) + heavy (climb (-1) (1.927/√(2^j)) J t W/√(2^j)))

/-- The sign that makes the cross term negative. -/
def turn (θ : ℝ) : ℝ := if 0 ≤ θ then -1 else 1

theorem turn_or (θ : ℝ) : turn θ = 1 ∨ turn θ = -1 := by unfold turn; split_ifs <;> simp

theorem turn_mul (θ : ℝ) : |θ| * turn θ = -θ := by
  unfold turn
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (not_le.mp h)]; ring

/-- What a point of a bin pays. -/
def spent (θ : ℝ) (J : ℕ) (t : ℝ) (W : Path) : ℝ :=
  noisy J t W + |θ| * side (turn θ) (1/19) J t W + 30/361

theorem noisy_nonneg (J : ℕ) (t : ℝ) (W : Path) : 0 ≤ noisy J t W :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
    (add_nonneg (heavy_pos _).le (heavy_pos _).le)

theorem spent_nonneg (θ : ℝ) (W : Path) (ht : 0 ≤ t) (hJ : t ≤ J) : 0 ≤ spent θ J t W := by
  have h1 := noisy_nonneg J t W
  have h2 := mul_nonneg (abs_nonneg θ) (side_nonneg W (turn θ) (1/19) ht hJ)
  unfold spent; linarith

theorem heavy_cont : Continuous heavy := by unfold heavy; fun_prop

theorem noisy_cont (J : ℕ) : Continuous fun p : ℝ × Path => noisy J p.1 p.2 := by
  unfold noisy
  refine continuous_finsetSum _ fun j _ => continuous_const.mul (Continuous.add ?_ ?_)
  · exact heavy_cont.comp ((climb_cont _ _ _).div_const _)
  · exact heavy_cont.comp ((climb_cont _ _ _).div_const _)

theorem spent_cont (θ : ℝ) (J : ℕ) : Continuous fun p : ℝ × Path => spent θ J p.1 p.2 := by
  unfold spent
  exact ((noisy_cont J).add (continuous_const.mul (side_cont _ _ _))).add continuous_const

theorem spent_path (θ : ℝ) (J : ℕ) (W : Path) : Continuous fun t => spent θ J t W :=
  (spent_cont θ J).comp (f := fun t : ℝ => (t, W)) (continuous_id.prodMk continuous_const)

/-- The noise of a bin seen from one of its points. -/
theorem noisy_ge (W : Path) (hu : 1.9*4.7^2 ≤ u) (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hb : b ≤ J) (hab : a + 1 ≤ b) : (1.9*noise W (a,b) - u)/(b-a) ≤ noisy J t W := by
  obtain ⟨j, h1, h2⟩ := exists_nat_pow_near (show (1:ℝ) ≤ b-a by linarith) one_lt_two
  have hj : j < J := by
    have h3 : (j:ℝ) < 2^j := by exact_mod_cast Nat.lt_two_pow_self
    have : (j:ℝ) < J := by linarith
    exact_mod_cast this
  refine (noise_point W (h := 2^j) (by positivity) hu ha hat htb hb h1
    (by rw [pow_succ] at h2; linarith)).trans ?_
  exact Finset.single_le_sum (f := fun j : ℕ => 1.9/2^j *
    (heavy (climb 1 (1.927/√(2^j)) J t W/√(2^j)) + heavy (climb (-1) (1.927/√(2^j)) J t W/√(2^j))))
    (fun j _ => mul_nonneg (by positivity) (add_nonneg (heavy_pos _).le (heavy_pos _).le))
    (Finset.mem_range.mpr hj)

theorem cost_bin (W : Path) (θ : ℝ) (hu : 1.9*4.7^2 ≤ u) (ha : 0 ≤ a) (hb : b ≤ J)
    (hab : a + 1 ≤ b) : -cost W θ u (-(9/10)) (a,b) ≤ ∫ t in a..b, spent θ J t W := by
  have hL : 0 < b-a := by linarith
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := a) (b := b)
    (f := fun t => (1.9*noise W (a,b) - u)/(b-a) - |θ| *(1/19)*(b-a) + 30/361 -
      θ*(W a + W b) + 2*θ*W t) (g := fun t => spent θ J t W) (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((spent_path θ J W).intervalIntegrable _ _) fun t ht => by
      have h1 := noisy_ge W hu ha ht.1 ht.2 hb hab
      have h2 := mul_le_mul_of_nonneg_left
        (side_le W (turn θ) (1/19) ha ht.1 ht.2 hb) (abs_nonneg θ)
      have h3 : |θ| *(turn θ*(W a - W t) + turn θ*(W b - W t)) = -θ*((W a - W t) + (W b - W t)) := by
        rw [← turn_mul]; ring
      rw [h3] at h2
      unfold spent; linarith
  refine le_trans ?_ h
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul]
  have e : (b-a)*((1.9*noise W (a,b) - u)/(b-a) - |θ| *(1/19)*(b-a) + 30/361 - θ*(W a + W b)) =
      1.9*noise W (a,b) - u + (b-a)*(30/361 - |θ| *(1/19)*(b-a)) - (b-a)*(θ*(W a + W b)) := by
    field_simp; ring
  rw [e]
  have h4 : 0 ≤ (b-a)*(|θ| *(b-a) - 60/19)^2/120 := by positivity
  have h5 : |θ|^2 = θ^2 := sq_abs θ
  simp only [cost, bias, cross]
  have h6 : (b-a)*(|θ| *(b-a) - 60/19)^2/120 = 1/10*(θ^2*(b-a)^3/12) +
      (b-a)*(30/361 - |θ| *(1/19)*(b-a)) := by rw [← h5]; ring
  rw [h6] at h4
  linarith

/-- **Every tiling** costs at least minus the integral of `spent`. -/
theorem cost_tiles (W : Path) (θ : ℝ) (hu : 1.9*4.7^2 ≤ u) {l : List Bin} (h : Tiles a b l)
    (ha : 0 ≤ a) (hb : b ≤ J) :
    -total (cost W θ u (-(9/10))) l ≤ ∫ t in a..b, spent θ J t W := by
  induction h with
  | nil => simp [total]
  | @cons a c b l hac h ih =>
    have h1 := cost_bin W θ hu ha (h.ordered.trans hb) hac
    have h2 := ih (by linarith) hb
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((spent_path θ J W).intervalIntegrable a c) ((spent_path θ J W).intervalIntegrable c b)]
    simp only [total, List.map_cons, List.sum_cons] at h2 ⊢
    linarith

/-- The mean of `noisy`. -/
theorem noisy_mean (ht : 0 ≤ t) (hJ : t ≤ J) :
    ∫⁻ W, ENNReal.ofReal (noisy J t W) ∂wiener ≤ ENNReal.ofReal 0.0434 := by
  have hm (σ : ℝ) (j : ℕ) : Measurable fun W : Path =>
      heavy (climb σ (1.927/√(2^j)) J t W/√(2^j)) :=
    (heavy_cont.measurable.comp (((climb_cont σ (1.927/√(2^j)) J).comp
      (Continuous.prodMk_right t)).measurable.div_const _))
  have hp : ∀ (j : ℕ) (W : Path), 0 ≤ 1.9/2^j * (heavy (climb 1 (1.927/√(2^j)) J t W/√(2^j)) +
      heavy (climb (-1) (1.927/√(2^j)) J t W/√(2^j))) := fun j W =>
    mul_nonneg (by positivity) (add_nonneg (heavy_pos _).le (heavy_pos _).le)
  simp only [noisy, fun W : Path => ENNReal.ofReal_sum_of_nonneg
    (s := Finset.range J) (fun j _ => hp j W)]
  have hm2 : ∀ j ∈ Finset.range J, Measurable fun W : Path => ENNReal.ofReal (1.9/2^j *
      (heavy (climb 1 (1.927/√(2^j)) J t W/√(2^j)) +
        heavy (climb (-1) (1.927/√(2^j)) J t W/√(2^j)))) :=
    fun j _ => (((hm 1 j).add (hm (-1) j)).const_mul _).ennreal_ofReal
  rw [lintegral_finsetSum _ hm2]
  have h1 : ∀ j ∈ Finset.range J, ∫⁻ W, ENNReal.ofReal (1.9/2^j *
      (heavy (climb 1 (1.927/√(2^j)) J t W/√(2^j)) + heavy (climb (-1) (1.927/√(2^j)) J t W/√(2^j))))
        ∂wiener ≤ ENNReal.ofReal (0.02166*(1/2)^j) := fun j _ => by
    simp only [ENNReal.ofReal_mul (show (0:ℝ) ≤ 1.9/2^j by positivity),
      ENNReal.ofReal_add (heavy_pos _).le (heavy_pos _).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hm 1 j).ennreal_ofReal]
    refine (mul_le_mul_right (add_le_add (heavy_mean (.inl rfl) ht hJ (by positivity))
      (heavy_mean (.inr rfl) ht hJ (by positivity))) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [one_div, inv_pow]; field_simp; norm_num
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ∑ j ∈ Finset.range J, (1/2:ℝ)^j ≤ 2 := by
    refine (Summable.sum_le_tsum _ (fun _ _ => by positivity) summable_geometric_two).trans_eq
      tsum_geometric_two
  linarith

/-- The total that a path can save on [0,J]. -/
def saving (θ : ℝ) (J : ℕ) (W : Path) : ℝ := ∫ t in (0:ℝ)..J, spent θ J t W

/-- **The mean saving** per unit length. -/
theorem saving_mean (θ : ℝ) (J : ℕ) : Integrable (saving θ J) wiener ∧
    ∫ W, saving θ J W ∂wiener ≤ J*(0.1266 + 19*|θ|) := by
  have h0 : ∀ W, 0 ≤ saving θ J W := fun W =>
    intervalIntegral.integral_nonneg (Nat.cast_nonneg J) fun t ht => spent_nonneg θ W ht.1 ht.2
  have hs : StronglyMeasurable (saving θ J) := by
    unfold saving
    simp only [intervalIntegral.integral_of_le (Nat.cast_nonneg J : (0:ℝ) ≤ J)]
    have : StronglyMeasurable (Function.uncurry fun (W : Path) (t : ℝ) => spent θ J t W) :=
      ((spent_cont θ J).measurable.comp measurable_swap).stronglyMeasurable
    exact this.integral_prod_right (ν := volume.restrict (Ioc (0:ℝ) J))
  have key : ∫⁻ W, ENNReal.ofReal (saving θ J W) ∂wiener ≤
      ENNReal.ofReal (J*(0.1266 + 19*|θ|)) := by
    have e : ∀ W, ENNReal.ofReal (saving θ J W) =
        ∫⁻ t in Ioc (0:ℝ) J, ENNReal.ofReal (spent θ J t W) := fun W => by
      unfold saving
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg J)]
      exact ofReal_integral_eq_lintegral_ofReal
        ((spent_path θ J W).intervalIntegrable 0 J).1
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => spent_nonneg θ W ht.1.le ht.2)
    simp only [e]
    rw [lintegral_lintegral_swap
      ((spent_cont θ J).measurable.comp measurable_swap).ennreal_ofReal.aemeasurable]
    have h1 : ∀ t ∈ Ioc (0:ℝ) J, ∫⁻ W, ENNReal.ofReal (spent θ J t W) ∂wiener ≤
        ENNReal.ofReal (0.1266 + 19*|θ|) := fun t ht => by
      have p1 := fun W => noisy_nonneg J t W
      have p2 := fun W => side_nonneg W (turn θ) (1/19) ht.1.le ht.2
      have m2 : Measurable fun W : Path => side (turn θ) (1/19) J t W :=
        ((side_cont (turn θ) (1/19) J).comp (Continuous.prodMk_right t)).measurable
      have e2 : ∀ W, ENNReal.ofReal (spent θ J t W) = ENNReal.ofReal (noisy J t W) +
          ENNReal.ofReal |θ| * ENNReal.ofReal (side (turn θ) (1/19) J t W) +
          ENNReal.ofReal (30/361) := fun W => by
        rw [← ENNReal.ofReal_mul (abs_nonneg θ), ← ENNReal.ofReal_add (p1 W)
          (mul_nonneg (abs_nonneg θ) (p2 W)), ← ENNReal.ofReal_add
          (add_nonneg (p1 W) (mul_nonneg (abs_nonneg θ) (p2 W))) (by norm_num)]
        rfl
      simp only [e2]
      rw [lintegral_add_right _ measurable_const,
        lintegral_add_right _ (m2.ennreal_ofReal.const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
      refine (add_le_add_left (add_le_add (noisy_mean ht.1.le ht.2) (mul_le_mul_right
        (side_mean (turn_or θ) ht.1.le ht.2 (by norm_num)) _)) _).trans ?_
      rw [← ENNReal.ofReal_mul (abs_nonneg θ), ← ENNReal.ofReal_add (by norm_num) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      norm_num; linarith [abs_nonneg θ]
    refine (setLIntegral_mono' measurableSet_Ioc h1).trans (le_of_eq ?_)
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  have hi : Integrable (saving θ J) wiener := by
    refine ⟨hs.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact key.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hs.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) key

/-- The least cost with weight -9/10 is at least minus the saving. -/
theorem value_saving (W : Path) (θ : ℝ) (hu : 1.9*4.7^2 ≤ u) (J : ℕ) :
    -saving θ J W ≤ value θ u (-(9/10)) J W := by
  obtain ⟨l, hl, e⟩ := attained θ u (-(9/10)) J W
  have := cost_tiles (J := J) W θ hu hl le_rfl le_rfl
  rw [e]; unfold saving; linarith

end OracleCount.CountCurve
