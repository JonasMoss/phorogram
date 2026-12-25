module

public import JumpRisk.Tree.Rate
public import JumpRisk.Tree.Height
public import JumpRisk.Tree.Top

/-! # One estimate for all densities of bounded variation

`pilot` uses clipped least squares lines on a dyadic tree. The first half of the sample fits the
lines, the second half chooses the tree, and a histogram with about n^{1/24} bins of the whole
sample gives the bound on the heights. No independence is needed for this bound: it is an integer,
in the end it has one of four values, and the estimate is good for each of them. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot
variable {f g : ℝ → ℝ} {M K n : ℕ}

/-- The number of bins of the coarse histogram. -/
def bins (n : ℕ) : ℕ := ⌊(n:ℝ) ^ (1/24:ℝ)⌋₊

/-- **The estimate.** -/
def pilot (n : ℕ) (X : Fin n → ℝ) : ℝ → ℝ := est (top (bins n) X) n X

theorem pilot_l2 (n : ℕ) : L2Pilot (pilot n) where
  meas := by
    have hF : Measurable fun p : ℕ × (Fin n → ℝ) × ℝ => est p.1 n p.2.1 p.2.2 :=
      measurable_from_prod_countable_right fun m => measurable_est (m:ℝ) n
    have ht := measurable_top (n := n) (bins n)
    have h2 : ∀ F : ℕ × (Fin n → ℝ) × ℝ → ℝ, Measurable F →
        Measurable fun q : (Fin n → ℝ) × ℝ => F (top (bins n) q.1, q) := fun F h => by fun_prop
    exact h2 _ hF
  memLp X := by
    have h := est_cand (n := n) (Nat.cast_nonneg (α := ℝ) (top (bins n) X)) X
    have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
    exact .of_bound h.meas.aestronglyMeasurable _ (ae_of_all _ h.abs_le)

theorem Box.mono (h : Box M g) {m : ℕ} (hm : M ≤ m) : Box m g :=
  ⟨h.meas, h.nonneg, fun x => (h.le x).trans (Nat.cast_le.mpr hm), h.out, h.prob⟩

theorem sqDist_le (h : Box M g) {m : ℝ} {u : ℝ → ℝ} (hu : Cand m u) :
    sqDist u g ≤ (m + M) ^ 2 := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (C := (m + M) ^ 2) (f := fun x => (u x - g x) ^ 2) fun x _ => by
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((abs_sub _ _).trans ?_) 2
      exact add_le_add (hu.abs_le x) (h.cand.abs_le x)
  refine (le_abs_self _).trans (h1.trans_eq ?_)
  norm_num

theorem measurable_loss (hg : Measurable g) {q : (Fin n → ℝ) → ℝ → ℝ}
    (hq : Measurable (Function.uncurry q)) : Measurable fun X => sqDist (q X) g := by
  have h : Measurable fun p : (Fin n → ℝ) × ℝ => (Function.uncurry q p - g p.2) ^ 2 := by fun_prop
  simp only [sqDist_eq]
  exact measurable_int (G := fun X x => (q X x - g x) ^ 2) _ h

theorem loss_le (h : Box M g) (X : Fin n → ℝ) :
    sqDist (est (top K X) n X) g ≤ ((K:ℝ) + 2 + M) ^ 2 := by
  refine (sqDist_le h (est_cand (Nat.cast_nonneg _) X)).trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_left ?_ _) 2)
  exact_mod_cast top_le (K := K) X

/-- Four fixed bounds, or a bad coarse histogram. -/
theorem pilot_split (h : Box M g) (hK : 0 < K)
    (hi : ∃ i < K, (M:ℝ) - 1 ≤ K * ∫ x, bin K i x ∂densLaw g) (X : Fin n → ℝ) :
    sqDist (est (top K X) n X) g ≤ ∑ m ∈ Finset.Icc M (M+3), sqDist (est m n X) g +
      ((K:ℝ) + 2 + M) ^ 2 * off g K X := by
  have h0 : 0 ≤ ∑ m ∈ Finset.Icc M (M+3), sqDist (est m n X) g :=
    Finset.sum_nonneg fun _ _ => sqDist_nonneg _ _
  by_cases hX : Near g K X
  · obtain ⟨i, hiK, hp⟩ := hi
    have h1 := Finset.single_le_sum (f := fun m : ℕ => sqDist (est m n X) g)
      (fun _ _ => sqDist_nonneg _ _)
      (Finset.mem_Icc.mpr ⟨top_lower hK hiK hp hX, top_upper h hK hX⟩)
    have h2 := mul_nonneg (sq_nonneg ((K:ℝ) + 2 + M)) (off_nonneg (g := g) (K := K) X)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (one_le_off hK hX) (sq_nonneg ((K:ℝ) + 2 + M))
    linarith [loss_le (K := K) h X]

/-- The bad coarse histograms do not matter. -/
theorem off_small (M : ℕ) : Tendsto (fun n : ℕ => (n:ℝ) ^ (2/3:ℝ) *
    (((bins n : ℝ) + 2 + M) ^ 2 * ((bins n : ℝ) ^ 3 / n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (3 + (M:ℝ)) ^ 2 * (n:ℝ) ^ (-(1/8):ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp
      tendsto_natCast_atTop_atTop).const_mul ((3 + (M:ℝ)) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := zero_lt_one.trans_le hn1
  set t : ℝ := (n:ℝ) ^ (1/24:ℝ) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hn1 (by norm_num)
  have ht0 : 0 < t := by positivity
  have e1 : (n:ℝ) = t ^ 24 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have e2 : (n:ℝ) ^ (2/3:ℝ) = t ^ 16 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have e3 : (n:ℝ) ^ (-(1/8):ℝ) = 1 / t ^ 3 := by
    rw [Real.rpow_neg hn0.le, one_div (t ^ 3), ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hb : (bins n : ℝ) ≤ t := Nat.floor_le (by positivity)
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have b1 : ((bins n : ℝ) + 2 + M) ^ 2 ≤ ((3 + M) * t) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have b2 : (bins n : ℝ) ^ 3 / n ≤ t ^ 3 / n :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 3) hn0.le
  rw [e2, e3]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul b1 b2 (by positivity) (by positivity))
    (by positivity)).trans ?_
  rw [e1, mul_pow, mul_one_div]
  have e4 : t ^ 16 * ((3 + (M:ℝ)) ^ 2 * t ^ 2 * (t ^ 3 / t ^ 24)) = (3 + (M:ℝ)) ^ 2 / t ^ 3 := by
    field_simp
  exact e4.le

theorem bins_tendsto : Tendsto bins atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)

/-- **One estimate for all densities of bounded variation.** -/
theorem onePilot : OnePilot := by
  refine ⟨pilot, fun f hf => ?_⟩
  obtain ⟨M, g, hM, hg, hfg, hl, x, hx, r, hr, hfr⟩ := exists_box hf
  have hP := hg.prob
  have es : ∀ n, sampleLaw f n = sampleLaw g n := fun n => by rw [sampleLaw, sampleLaw, hl]
  have ed : ∀ u, sqDist u f = sqDist u g := fun u => by
    rw [sqDist_eq, sqDist_eq]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mpr hfg] with y hy
    rw [hy]
  have hi : ∀ (n : ℕ) {q : (Fin n → ℝ) → ℝ → ℝ} {m : ℝ}, Measurable (Function.uncurry q) →
      (∀ X, sqDist (q X) g ≤ m) → Integrable (fun X => sqDist (q X) g) (sampleLaw g n) :=
    fun n q m h1 h2 => .of_bound (measurable_loss hg.meas h1).aestronglyMeasurable m
      (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (sqDist_nonneg _ _)]; exact h2 X)
  refine ⟨pilot_l2, ?_, ?_⟩
  · refine Eventually.of_forall fun n => ?_
    simp only [ed, es]
    exact hi n (pilot_l2 n).meas (loss_le hg)
  simp only [ed, es]
  have ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, ∃ T : Tree,
      (T.leaves : ℝ) ≤ 2 * 2 ^ J ∧ Good g T 0 1 (ε * ((1/2) ^ J) ^ 2) := fun ε hε => by
    filter_upwards [approx hf.bv hfg (lt_min hε one_pos)] with J ⟨T, h1, h2⟩
    refine ⟨T, h1.trans ?_, h2.mono ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith [min_le_right ε 1]) (by positivity)
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have hrate : ∀ m ∈ Finset.Icc M (M+3), Tendsto (fun n : ℕ => (n:ℝ) ^ (2/3:ℝ) *
      ∫ X, sqDist (est m n X) g ∂sampleLaw g n) atTop (𝓝 0) := fun m hm =>
    est_rate (hg.mono (Finset.mem_Icc.mp hm).1)
      (by exact_mod_cast hM.trans (Finset.mem_Icc.mp hm).1) ha
  have hsum := (tendsto_finsetSum _ hrate).add (off_small M)
  simp only [Finset.sum_const_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n => mul_nonneg (by positivity)
      (integral_nonneg fun _ => sqDist_nonneg _ _)) ?_
  filter_upwards [eventually_gt_atTop 0, bins_tendsto.eventually (eventually_gt_atTop 0),
    bins_tendsto.eventually (bin_exists hg hfg hx hr hfr)] with n hn hK hb
  obtain ⟨o1, o2⟩ := off_mean hg hn (bins n)
  have hm : ∀ m ∈ Finset.Icc M (M+3), Integrable (fun X => sqDist (est m n X) g) (sampleLaw g n) :=
    fun m _ => hi n (measurable_est (m:ℝ) n) fun X =>
      sqDist_le hg (est_cand (Nat.cast_nonneg m) X)
  have h1 : ∫ X, sqDist (pilot n X) g ∂sampleLaw g n ≤
      ∑ m ∈ Finset.Icc M (M+3), (∫ X, sqDist (est m n X) g ∂sampleLaw g n) +
        ((bins n : ℝ) + 2 + M) ^ 2 * ((bins n : ℝ) ^ 3 / n) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sqDist_nonneg _ _)
      ((integrable_finsetSum _ hm).add (o1.const_mul _))
      (ae_of_all _ (pilot_split hg hK hb))).trans ?_
    have e := integral_add (integrable_finsetSum _ hm)
      (o1.const_mul (((bins n : ℝ) + 2 + M) ^ 2))
    simp only [Pi.add_apply]
    rw [e, integral_finsetSum _ hm, integral_const_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left o2 (by positivity)) _
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  rw [mul_add, Finset.mul_sum]

end OracleCount.JumpRisk
