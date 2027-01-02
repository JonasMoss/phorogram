import FlatPrice.Moment
import FlatPrice.Shape
import FlatPrice.Event

/-! # One cluster

`noise f n i` is the price: the average height of f on the interval, over n. A tree below J is in the cluster of J if the
noise of each interval that is cut is between half and twice the one of J (`Near`) and its mass is at least
K log n / (2n). `gain_moment`: on the event `Fine` the exponential moment of the noise minus the price of one such tree
with D cuts is at most 2^(D+1) exp(-D lam/640). `top_mean`: so `top`, which is at least the largest noise minus price over
the cluster, has mean at most 1280 times the noise of J. -/

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace OracleCount.PrunedTree.Flat
open GeneralPilot hiding bias
variable {n : ℕ} {K lam : ℝ} {f : ℝ → ℝ} {X : Fin n → ℝ} {i J : ℕ × ℕ}

/-- The price of a cut when f is known: the average height over n. -/
def noise (f : ℝ → ℝ) (n : ℕ) (i : ℕ × ℕ) : ℝ := 2^i.1 * mass f i / n

/-- The squared error of a Haar coefficient. -/
def miss (f : ℝ → ℝ) (X : Fin n → ℝ) (i : ℕ × ℕ) : ℝ := (haar (share X) i - coef f i)^2

/-- The heights at i and J are equal up to a factor 2. -/
def Near (f : ℝ → ℝ) (n : ℕ) (J i : ℕ × ℕ) : Prop := noise f n J ≤ 2 * noise f n i ∧ noise f n i ≤ 2 * noise f n J

/-- The intervals that can be cut on the event `Fine`. -/
def Heavy (K : ℝ) (f : ℝ → ℝ) (n : ℕ) (i : ℕ × ℕ) : Prop := Allowed n i ∧ Big K f n i

/-- The cluster of J. -/
def Mem (K : ℝ) (f : ℝ → ℝ) (n : ℕ) (J i : ℕ × ℕ) : Prop := Heavy K f n i ∧ Near f n J i

theorem miss_eq (X : Fin n → ℝ) (i : ℕ × ℕ) : miss f X i = haar (fun j => share X j - mass f j) i ^ 2 := by
  rw [miss, coef_eq, haar, haar, haar]; ring

theorem Heavy.mass (hn : 2 ≤ n) (hK : 100 ≤ K) (h : Heavy K f n i) : 1 ≤ n * mass f i := by
  have h1 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h2 := Real.log_two_gt_d9
  have h3 : K * Real.log n ≤ 2 * (n * PrunedTree.mass f i) := h.2
  nlinarith

theorem noise_pos (hn : 2 ≤ n) (hK : 100 ≤ K) (h : Heavy K f n i) : 0 < noise f n i := by
  have h1 := h.mass hn hK
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : 0 < mass f i := by
    by_contra hc
    nlinarith
  unfold noise; positivity

theorem share_half {q : ℕ × ℕ} (hi : Inside i) (h : q = low i ∨ q = high i) : share X q ≤ share X i := by
  have h1 := share_adds X i hi
  have h2 := share_nonneg X (low i)
  have h3 := share_nonneg X (high i)
  rcases h with rfl | rfl <;> linarith

theorem measurable_miss (f : ℝ → ℝ) (i : ℕ × ℕ) : Measurable fun X : Fin n → ℝ => miss f X i := by
  have h2 := measurable_share (n := n) (low i)
  have h3 := measurable_share (n := n) (high i)
  exact (((h3.sub h2).const_mul _).sub_const _).pow_const 2

theorem measurable_sum (t : Shape) (i : ℕ × ℕ) (g : (Fin n → ℝ) → ℕ × ℕ → ℝ) (hg : ∀ j, Measurable fun X => g X j) :
    Measurable fun X => t.sum (g X) i := by
  induction t generalizing i with
  | leaf => exact measurable_const
  | node l r hl hr => exact (hg i).add ((hl _).add (hr _))

/-- The squared errors of a tree, in units of the height at J, have an exponential moment. -/
theorem miss_moment (hn : 2 ≤ n) (hK : 100 ≤ K) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (hf : Integrable f unitVol) {t : Shape} (ht : t ≠ .leaf) (hP : t.All (Mem K f n J) J) (hJ : Heavy K f n J) :
    ∫⁻ X in {X : Fin n → ℝ | Fine K f X}, ENNReal.ofReal (Real.exp (t.sum (miss f X) J / (64 * noise f n J)))
      ∂GeneralPilot.sampleLaw f n ≤ 2^(t.size+1) := by
  have hpr := law_prob h0 h1 hf
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hw := noise_pos hn hK hJ
  have hin : Inside J := hJ.1.1
  have hup (q) (hq : q ∈ t.ends J) := Shape.ends_up hP ht hq
  have hins (q) (hq : q ∈ t.ends J) : Inside (up q) := (hup q hq).1.1.1.1
  have hhalf (q) (hq : q ∈ t.ends J) : mass f q ≤ mass f (up q) := by
    have h2 := mass_adds hf _ (hins q hq)
    have h3 := mass_nonneg h0 (hins q hq).low
    have h4 := mass_nonneg h0 (hins q hq).high
    rcases (hup q hq).2 with e | e <;> have := congrArg (mass f) e <;> linarith
  have hge (q) (hq : q ∈ t.ends J) : 1 ≤ n * mass f (up q) := (hup q hq).1.1.mass hn hK
  set σ : ℕ × ℕ → ℝ := fun q => √(n * mass f (up q)) with hσd
  have hσ2 (q) (hq : q ∈ t.ends J) : σ q ^ 2 = n * mass f (up q) := Real.sq_sqrt (by linarith [hge q hq])
  have hσ1 : ∀ q ∈ t.ends J, 1 ≤ σ q := fun q hq => Real.one_le_sqrt.mpr (hge q hq)
  have hν (q) (hq : q ∈ t.ends J) : (densLaw f).real (box q) = mass f q := law_bin h0 hf (Shape.ends_inside hin hq)
  have hdev (q) (hq : q ∈ t.ends J) (X : Fin n → ℝ) : dev (densLaw f) box σ X q = n * (share X q - mass f q) / σ q := by
    rw [dev, hν q hq, show TailCounts.hits X (box q) = n * share X q from hits_share (by omega) X q]; ring
  have key := joint_square (n := n) (ν := densLaw f) (s := t.ends J) (A := box) (fun _ => measurableSet_Ico)
    (Shape.ends_disjoint t J) hσ1 (fun q hq => by
      rw [hν q hq, hσ2 q hq]; exact mul_le_mul_of_nonneg_left (hhalf q hq) hn0.le) (measurableSet_fine (n := n) K f)
    fun X hX q hq => by
      have hs : 0 < σ q := zero_lt_one.trans_le (hσ1 q hq)
      obtain ⟨u0, -, -⟩ := (hup q hq).1.1.1.used
      have a1 := ((hX.2 _ u0).1 (hup q hq).1.1.2).2
      have a2 := share_half (X := X) (hins q hq) (hup q hq).2
      have a3 := share_nonneg X q
      have a4 := mass_nonneg h0 (Shape.ends_inside hin hq)
      have a5 := hhalf q hq
      rw [hdev q hq, abs_div, abs_of_pos hs, div_le_iff₀ hs, mul_assoc, ← pow_two, hσ2 q hq, abs_le]
      constructor <;> nlinarith
  refine (setLIntegral_mono' (measurableSet_fine K f) fun X _ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans
    (key.trans (pow_le_pow_right₀ (by norm_num) (Shape.ends_card t J)))
  have hadd : Adds fun j => share X j - mass f j := fun j hj => by
    simp only; rw [share_adds X j hj, mass_adds hf j hj]; ring
  have h2 : t.sum (miss f X) J ≤ ∑ q ∈ t.ends J, 2^q.1 * (share X q - mass f q)^2 := by
    rw [show miss f X = fun j => haar (fun j => share X j - mass f j) j ^ 2 from funext (miss_eq X),
      ← Shape.orth hadd hin]
    have : 0 ≤ 2^J.1 * (share X J - mass f J)^2 := by positivity
    linarith
  rw [div_le_iff₀ (by positivity), Finset.sum_mul]
  refine h2.trans (Finset.sum_le_sum fun q hq => ?_)
  have hs : 0 < σ q := zero_lt_one.trans_le (hσ1 q hq)
  have hq1 : (2:ℝ)^q.1 = 2 * 2^(up q).1 := by
    rcases (hup q hq).2 with e | e <;> · rw [e]; simp only [up_low, up_high]; exact pow_succ' _ _
  have h3 : noise f n (up q) ≤ 2 * noise f n J := (hup q hq).1.2.2
  have e : 2^q.1 * (share X q - mass f q)^2 = 2 * noise f n (up q) * dev (densLaw f) box σ X q^2 := by
    rw [hdev q hq, div_pow, hσ2 q hq, hq1, noise]
    have : mass f (up q) ≠ 0 := fun h => by have := hge q hq; rw [h] at this; norm_num at this
    field_simp
  rw [e]
  nlinarith [sq_nonneg (dev (densLaw f) box σ X q)]

/-- Noise minus price of one cut. -/
def gain (lam : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (i : ℕ × ℕ) : ℝ := 5 * miss f X i - lam * noise f n i

/-- Mean and integrability from a lower integral. -/
theorem mean_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ} (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ ENNReal.ofReal C) : Integrable h μ ∧ ∫ x, h x ∂μ ≤ C := by
  have hi : Integrable h μ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hb

/-- The exponential of noise minus price of one tree, on the event `Fine`. -/
def bump (K lam : ℝ) (f : ℝ → ℝ) (J : ℕ × ℕ) (t : Shape) : (Fin n → ℝ) → ℝ :=
  {X : Fin n → ℝ | Fine K f X}.indicator fun X => Real.exp (t.sum (gain lam f X) J / (320 * noise f n J))

theorem bump_nonneg (t : Shape) (X : Fin n → ℝ) : 0 ≤ bump K lam f J t X :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

theorem gain_moment (hn : 2 ≤ n) (hK : 100 ≤ K) (hlam : 0 ≤ lam) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hf : Integrable f unitVol) {t : Shape} (hP : t.All (Mem K f n J) J)
    (hJ : Heavy K f n J) : Integrable (bump (n := n) K lam f J t) (GeneralPilot.sampleLaw f n) ∧
      ∫ X, bump K lam f J t X ∂GeneralPilot.sampleLaw f n ≤ t.weight (Real.exp (-(lam/640))) := by
  have hpr := law_prob h0 h1 hf
  have hw := noise_pos hn hK hJ
  have hG := measurableSet_fine (n := n) K f
  have hgm (j) : Measurable fun X : Fin n → ℝ => gain lam f X j := ((measurable_miss f j).const_mul _).sub_const _
  have hm : Measurable fun X : Fin n → ℝ => Real.exp (t.sum (gain lam f X) J / (320 * noise f n J)) :=
    Real.measurable_exp.comp ((measurable_sum t J _ hgm).div_const _)
  refine mean_of_lintegral (hm.indicator hG) (bump_nonneg t)
    (weight_nonneg (Real.exp_pos _).le t) ?_
  have e : (fun X : Fin n → ℝ => ENNReal.ofReal (bump K lam f J t X)) = {X : Fin n → ℝ | Fine K f X}.indicator
      fun X => ENNReal.ofReal (Real.exp (t.sum (gain lam f X) J / (320 * noise f n J))) := by
    funext X; unfold bump; by_cases hX : X ∈ {X : Fin n → ℝ | Fine K f X}
    · simp only [indicator_of_mem hX]
    · simp only [indicator_of_notMem hX, ENNReal.ofReal_zero]
  change ∫⁻ X, ENNReal.ofReal (bump K lam f J t X) ∂_ ≤ _
  rw [e, lintegral_indicator hG]
  by_cases ht : t = .leaf
  · subst ht
    simp only [Shape.sum, zero_div, Real.exp_zero, Shape.weight, Shape.size]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    simp
  have pw (X : Fin n → ℝ) : t.sum (gain lam f X) J / (320 * noise f n J) ≤
      t.size * (-(lam/640)) + t.sum (miss f X) J / (64 * noise f n J) := by
    have a : t.sum (gain lam f X) J ≤ t.sum (fun j => 5 * miss f X j + 1 * (-(lam * noise f n J / 2))) J :=
      Shape.sum_mono hP fun j hj => by
        have := mul_le_mul_of_nonneg_left hj.2.1 hlam
        unfold gain; linarith
    rw [Shape.sum_add, Shape.sum_const] at a
    rw [div_le_iff₀ (by positivity)]
    refine a.trans_eq ?_
    field_simp; ring
  calc _ ≤ ∫⁻ X in {X : Fin n → ℝ | Fine K f X}, ENNReal.ofReal (Real.exp (t.size * (-(lam/640)))) *
        ENNReal.ofReal (Real.exp (t.sum (miss f X) J / (64 * noise f n J))) ∂GeneralPilot.sampleLaw f n := by
        refine lintegral_mono fun X => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (pw X))
    _ ≤ ENNReal.ofReal (Real.exp (t.size * (-(lam/640)))) * 2^(t.size+1) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (miss_moment hn hK h0 h1 hf ht hP hJ) _
    _ = _ := by
        rw [Shape.weight, Real.exp_natCast_mul, mul_comm, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (p := 2) (by norm_num)]
        simp

open Classical in
/-- At least the largest noise minus price over the trees of depth at most d in the cluster of J. -/
def top (K lam : ℝ) (f : ℝ → ℝ) (d : ℕ) (J : ℕ × ℕ) (X : Fin n → ℝ) : ℝ :=
  ∑ t ∈ (shapes d).filter (fun t => t.All (Mem K f n J) J),
    320 * noise f n J * bump K lam f J t X

/-- **The mean of one cluster.** -/
theorem top_mean (hn : 2 ≤ n) (hK : 100 ≤ K) (hlam : 2500 ≤ lam) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hf : Integrable f unitVol) (hJ : Heavy K f n J) (d : ℕ) :
    Integrable (top (n := n) K lam f d J) (GeneralPilot.sampleLaw f n) ∧
      ∫ X, top K lam f d J X ∂GeneralPilot.sampleLaw f n ≤ 1280 * noise f n J := by
  classical
  have hw := noise_pos hn hK hJ
  have h2 (t) (ht : t ∈ (shapes d).filter (fun t => t.All (Mem K f n J) J)) :=
    gain_moment hn hK (show 0 ≤ lam by linarith) h0 h1 hf (Finset.mem_filter.mp ht).2 hJ
  refine ⟨integrable_finsetSum _ fun t ht => (h2 t ht).1.const_mul _, ?_⟩
  simp only [top]
  rw [integral_finsetSum _ fun t ht => (h2 t ht).1.const_mul _]
  have he : Real.exp (-(lam/640)) ≤ 1/8 := by
    have h3 : Real.exp (-(lam/640)) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-3) = Real.exp (-1) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    have h5 : Real.exp (-1) ^ 3 ≤ (1/2)^3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_neg_one_lt_d9]) 3
    rw [h4] at h3; norm_num at h5; linarith
  calc _ ≤ ∑ t ∈ (shapes d).filter (fun t => t.All (Mem K f n J) J), 320 * noise f n J * t.weight (Real.exp (-(lam/640))) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (h2 t ht).2 (by positivity)
    _ ≤ ∑ t ∈ shapes d, 320 * noise f n J * t.weight (Real.exp (-(lam/640))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ =>
          mul_nonneg (by positivity) (weight_nonneg (Real.exp_pos _).le t)
    _ ≤ 320 * noise f n J * 4 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_weights (Real.exp_pos _).le he d) (by positivity)
    _ = _ := by ring

/-- On the event, `top` is at least the noise minus price of each tree in the cluster. -/
theorem le_top (hn : 2 ≤ n) (hK : 100 ≤ K) (hJ : Heavy K f n J) (hX : Fine K f X) {d : ℕ} {t : Shape} (ht : t ∈ shapes d)
    (hP : t.All (Mem K f n J) J) : t.sum (gain lam f X) J ≤ top K lam f d J X := by
  classical
  have hw := noise_pos hn hK hJ
  have h1 : t.sum (gain lam f X) J ≤ 320 * noise f n J * bump K lam f J t X := by
    rw [bump, indicator_of_mem (by exact hX), ← div_le_iff₀' (by positivity)]
    linarith [Real.add_one_le_exp (t.sum (gain lam f X) J / (320 * noise f n J))]
  exact h1.trans (Finset.single_le_sum (f := fun t => 320 * noise f n J * bump K lam f J t X)
    (fun t _ => mul_nonneg (by positivity) (bump_nonneg t X)) (Finset.mem_filter.mpr ⟨ht, hP⟩))

theorem top_nonneg (hn : 2 ≤ n) (hK : 100 ≤ K) (hJ : Heavy K f n J) (d : ℕ) : 0 ≤ top K lam f d J X :=
  Finset.sum_nonneg fun t _ => mul_nonneg (by have := noise_pos hn hK hJ; positivity) (bump_nonneg t X)

end OracleCount.PrunedTree.Flat
