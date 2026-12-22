import Phorograms

/-! Equal-width histogram risk for a one-dimensional Sobolev density.
We use the absolutely continuous representative, specified by its increments. -/
namespace Phorograms.Histogram
open MeasureTheory ProbabilityTheory intervalIntegral
noncomputable section

variable {a b : ℝ} {f d : ℝ → ℝ}

def loss (f : ℝ → ℝ) (a b c : ℝ) := ∫ x in a..b, (f x - c)^2

lemma loss_expand (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a b) (c : ℝ) :
    loss f a b c = (∫ x in a..b, f x ^ 2) - 2*c*(∫ x in a..b, f x) + (b-a)*c^2 := by
  unfold loss
  simp_rw [show ∀ x, (f x - c)^2 = f x^2 - 2*c*f x + c^2 by intro x; ring]
  rw [integral_add (hf2.sub (hf.const_mul (2*c))) intervalIntegrable_const,
    integral_sub hf2 (hf.const_mul (2*c)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]

lemma centered (hab : a < b) (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a b) (c : ℝ) :
    loss f a b (c/(b-a)) = loss f a b ((∫ x in a..b, f x)/(b-a)) +
      (c - ∫ x in a..b, f x)^2 / (b-a) := by
  rw [loss_expand hf hf2, loss_expand hf hf2]
  have := sub_ne_zero.mpr hab.ne'
  field_simp
  ring

lemma int_sq (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a b) :
    (∫ x in a..b, f x)^2 ≤ (b-a)*(∫ x in a..b, f x ^ 2) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have hpos : 0 < b-a := sub_pos.mpr h
  have hh : 0 ≤ loss f a b ((∫ x in a..b, f x)/(b-a)) :=
    integral_nonneg h.le fun _ _ => sq_nonneg _
  rw [loss_expand hf hf2] at hh
  field_simp at hh
  nlinarith

lemma subint (hf : IntervalIntegrable f volume a b)
    {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    IntervalIntegrable f volume u v := by
  apply hf.mono_set
  rw [Set.uIcc_of_le huv, Set.uIcc_of_le (hu.trans (huv.trans hv))]
  exact Set.Icc_subset_Icc hu hv

lemma cell_bias (hab : a < b) (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a b)
    (hd : IntervalIntegrable d volume a b)
    (hd2 : IntervalIntegrable (fun x => d x ^ 2) volume a b)
    (inc : ∀ x ∈ Set.Icc a b, f x - f a = ∫ t in a..x, d t) :
    loss f a b ((∫ x in a..b, f x)/(b-a)) ≤ (b-a)^2*(∫ x in a..b, d x ^ 2) := by
  have hi : IntervalIntegrable (fun x => (f x - f a)^2) volume a b := by
    simp_rw [show ∀ x, (f x - f a)^2 = f x^2 - 2*f a*f x + (f a)^2 by intro x; ring]
    exact (hf2.sub (hf.const_mul _)).add intervalIntegrable_const
  have hh := centered hab hf hf2 (f a * (b-a))
  rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne')] at hh
  have hp : 0 < b-a := sub_pos.mpr hab
  apply le_trans (b := loss f a b (f a))
  · rw [hh]
    exact le_add_of_nonneg_right (by positivity)
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc a b) :
      (f x - f a)^2 ≤ (b-a)*(∫ t in a..b, d t ^ 2) := by
    rw [inc x hx]
    apply (int_sq hx.1 (subint hd le_rfl hx.1 hx.2)
      (subint hd2 le_rfl hx.1 hx.2)).trans
    exact mul_le_mul (by linarith [hx.2])
      (integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hd2)
      (integral_nonneg hx.1 fun _ _ => sq_nonneg _) hp.le
  have hh' := integral_mono_on hab.le hi intervalIntegrable_const hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc, ← sq] at hh'
  exact hh'


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ} {X : Fin n → Ω → ℝ}

def hit (a b x : ℝ) : ℝ := (Set.Ioc a b).indicator (fun _ => (1:ℝ)) x
def freq (X : Fin n → Ω → ℝ) (a b : ℝ) :=
  avg (fun i => hit a b ∘ X i)

lemma freq_error_exact (hn : 0 < n) (hx : ∀ i, Measurable (X i))
    (hi : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {p : ℝ} (mass : ∀ i, (∫ ω, hit a b (X i ω) ∂μ) = p) :
    Integrable (fun ω => (freq X a b ω - p)^2) μ ∧
    (∫ ω, (freq X a b ω - p)^2 ∂μ) = (p - p^2) / n := by
  have hm : Measurable (hit a b) := measurable_const.indicator measurableSet_Ioc
  let Y := fun i => hit a b ∘ X i
  have hY (i : Fin n) : MemLp (Y i) 2 μ := by
    apply MemLp.of_bound (hm.comp (hx i)).aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro ω
    simp [hit, Set.indicator]
    split <;> simp
  have hy (i : Fin n) : Var[Y i; μ] = p - p^2 := by
    rw [variance_eq_sub (hY i), show μ[Y i] = p from mass i]
    congr 1
    refine Eq.trans ?_ (mass i)
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro ω
    simp [Y, hit, Set.indicator]

  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hav : μ[avg Y] = p := by
    unfold avg
    rw [MeasureTheory.integral_mul_const, integral_finsetSum _ (fun i _ => (hY i).integrable (by norm_num))]
    have he (i : Fin n) : μ[Y i] = p := mass i
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨((avg_L2 hY).sub (memLp_const p)).integrable_sq, ?_⟩
  have hv := avg_variance hY (fun _ _ hij => (hi hij).comp hm hm)
  rw [variance_eq_integral (avg_L2 hY).aemeasurable, hav] at hv
  change (∫ ω, (avg Y ω - p)^2 ∂μ) = _
  rw [hv]
  simp only [hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma freq_error (hn : 0 < n) (hx : ∀ i, Measurable (X i))
    (hi : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {p : ℝ} (mass : ∀ i, (∫ ω, hit a b (X i ω) ∂μ) = p) :
    Integrable (fun ω => (freq X a b ω - p)^2) μ ∧
    (∫ ω, (freq X a b ω - p)^2 ∂μ) ≤ p / n := by
  obtain ⟨h,e⟩ := freq_error_exact hn hx hi mass
  exact ⟨h, e.le.trans (div_le_div_of_nonneg_right
    (sub_le_self _ (sq_nonneg _)) (by positivity))⟩

def cellLoss (X : Fin n → Ω → ℝ) (f : ℝ → ℝ) (a b : ℝ) (ω : Ω) :=
  loss f a b (freq X a b ω / (b-a))

lemma cell_risk (hn : 0 < n) (hx : ∀ i, Measurable (X i))
    (hi : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (mass : ∀ i, (∫ ω, hit a b (X i ω) ∂μ) = ∫ x in a..b, f x)
    (hab : a < b) (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a b)
    (hd : IntervalIntegrable d volume a b)
    (hd2 : IntervalIntegrable (fun x => d x ^ 2) volume a b)
    (inc : ∀ x ∈ Set.Icc a b, f x - f a = ∫ t in a..x, d t) :
    Integrable (cellLoss X f a b) μ ∧
    μ[cellLoss X f a b] ≤ (b-a)^2 * (∫ x in a..b, d x ^ 2) +
      (∫ x in a..b, f x) / n / (b-a) := by
  obtain ⟨hint,hvar⟩ := freq_error hn hx hi mass
  have eq : cellLoss X f a b = fun ω =>
      loss f a b ((∫ x in a..b, f x)/(b-a)) +
      (freq X a b ω - ∫ x in a..b, f x)^2 / (b-a) :=
    funext fun ω => centered hab hf hf2 _
  rw [eq]
  refine ⟨(integrable_const _).add (hint.div_const _), ?_⟩
  rw [MeasureTheory.integral_add (integrable_const _) (hint.div_const _),
    MeasureTheory.integral_div, MeasureTheory.integral_const, probReal_univ, one_smul]
  exact add_le_add (cell_bias hab hf hf2 hd hd2 inc)
    (div_le_div_of_nonneg_right hvar (sub_nonneg.mpr hab.le))


/-- The integral form of a one-dimensional H¹ density. -/
structure Density (f d : ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x
  mass : (∫ x in (0:ℝ)..1, f x) = 1
  hf : IntervalIntegrable f volume 0 1
  hf2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1
  hd : IntervalIntegrable d volume 0 1
  hd2 : IntervalIntegrable (fun x => d x ^ 2) volume 0 1
  inc : ∀ a x : ℝ, 0 ≤ a → a ≤ x → x ≤ 1 → f x - f a = ∫ t in a..x, d t

/-- Observation law on all half-open subintervals. -/
structure Sample (μ : Measure Ω) (X : Fin n → Ω → ℝ) (f : ℝ → ℝ) : Prop where
  measurable : ∀ i, Measurable (X i)
  indep : Pairwise fun i j => IndepFun (X i) (X j) μ
  law : ∀ i, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    (∫ ω, hit a b (X i ω) ∂μ) = ∫ x in a..b, f x

def knot (m j : ℕ) : ℝ := j / (m : ℝ)

/-- Integrated squared loss as the sum of the losses on (j/m,(j+1)/m]. -/
def ise (X : Fin n → Ω → ℝ) (f : ℝ → ℝ) (m : ℕ) (ω : Ω) :=
  ∑ j ∈ Finset.range m, cellLoss X f (knot m j) (knot m (j+1)) ω

theorem mise (hn : 0 < n) (D : Density f d) (S : Sample μ X f)
    (m : ℕ) (hm : 0 < m) :
    Integrable (ise X f m) μ ∧
    μ[ise X f m] ≤ (∫ x in (0:ℝ)..1, d x ^ 2) / (m : ℝ)^2 + m / (n : ℝ) := by
  have mp : 0 < (m : ℝ) := by positivity
  have ends (j : ℕ) (hj : j < m) :
      0 ≤ knot m j ∧ knot m j < knot m (j+1) ∧ knot m (j+1) ≤ 1 := by
    unfold knot
    refine ⟨by positivity, (div_lt_div_iff_of_pos_right mp).mpr (by norm_cast; omega),
      (div_le_one mp).mpr (by exact_mod_cast hj)⟩
  have loc (j : ℕ) (hj : j < m) := by
    obtain ⟨ha,hab,hb⟩ := ends j hj
    exact cell_risk hn S.measurable S.indep (fun i => S.law i _ _ ha hab hb)
      hab (subint D.hf ha hab.le hb) (subint D.hf2 ha hab.le hb)
      (subint D.hd ha hab.le hb) (subint D.hd2 ha hab.le hb)
      (fun x hx => D.inc _ x ha hx.1 (hx.2.trans hb))
  have sum (g : ℝ → ℝ) (hg : IntervalIntegrable g volume 0 1) :
      (∑ j ∈ Finset.range m, ∫ x in knot m j..knot m (j+1), g x) =
      ∫ x in (0:ℝ)..1, g x := by
    rw [sum_integral_adjacent_intervals (a := knot m) (f := g)
      (fun j hj => subint hg (ends j hj).1 (ends j hj).2.1.le (ends j hj).2.2)]
    simp [knot, mp.ne']
  have width (j : ℕ) : knot m (j+1) - knot m j = 1/(m:ℝ) := by
    simp [knot, add_div]
  unfold ise
  refine ⟨integrable_finsetSum _ (fun j hj => (loc j (Finset.mem_range.mp hj)).1), ?_⟩
  rw [integral_finsetSum _ (fun j hj => (loc j (Finset.mem_range.mp hj)).1)]
  apply (Finset.sum_le_sum (fun j hj => (loc j (Finset.mem_range.mp hj)).2)).trans
  simp_rw [width]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div,
    sum _ D.hd2, sum _ D.hf, D.mass]
  apply le_of_eq
  have np : 0 < (n : ℝ) := by positivity
  field_simp

/-- No unspecified constants. The number of cells is ceil(n^(1/3)). -/
theorem histogram_rate (hn : 0 < n) (D : Density f d) (S : Sample μ X f) :
    μ[ise X f (cells n 2)] ≤ ((∫ x in (0:ℝ)..1, d x ^ 2) + 2) *
      (n : ℝ) ^ ((-2:ℝ)/3) := by
  have ha : 0 ≤ ∫ x in (0:ℝ)..1, d x ^ 2 :=
    integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hb : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hg := grid_rate ha (show (0:ℝ) ≤ 1 by norm_num) hb (show (0:ℝ) < 2 by norm_num)
    (fun m => μ[ise X f m]) (by
      intro m hm
      have he := (mise hn D S m hm).2
      unfold envelope
      rw [Real.rpow_neg (by positivity), Real.rpow_two, one_mul, ← div_eq_mul_inv]
      exact he)
  norm_num at hg ⊢
  exact hg

/-- The empirical bin height minimizes the bin's least squares criterion. -/
theorem bin_minimizer (hab : a < b) (p c : ℝ) :
    (b-a)*(p/(b-a))^2 - 2*p*(p/(b-a)) ≤ (b-a)*c^2 - 2*p*c := by
  have h : 0 < b-a := sub_pos.mpr hab
  have eq : (b-a)*c^2 - 2*p*c - ((b-a)*(p/(b-a))^2 - 2*p*(p/(b-a))) =
      (b-a)*(c - p/(b-a))^2 := by field_simp; ring
  exact sub_nonneg.mp (eq.symm ▸ (mul_nonneg h.le (sq_nonneg _)) :
    0 ≤ (b-a)*c^2 - 2*p*c - ((b-a)*(p/(b-a))^2 - 2*p*(p/(b-a))))

def height (X : Fin n → Ω → ℝ) (m j : ℕ) (ω : Ω) :=
  freq X (knot m j) (knot m (j+1)) ω / (knot m (j+1) - knot m j)

lemma hit_sum (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    ∑ j ∈ Finset.range m, hit (knot m j) (knot m (j+1)) x = 1 := by
  let F := fun j => if x ≤ knot m j then (1:ℝ) else 0
  have eq (j : ℕ) : hit (knot m j) (knot m (j+1)) x = F (j+1) - F j := by
    have le : knot m j ≤ knot m (j+1) := by
      unfold knot
      gcongr
      omega
    simp only [hit, Set.indicator, Set.mem_Ioc, F]
    split_ifs <;> first | norm_num; done | grind
  simp_rw [eq]
  rw [Finset.sum_range_sub]
  have mp : (m : ℝ) ≠ 0 := by positivity
  simp [F, knot, mp, hx.2, not_le.mpr hx.1]

omit [MeasurableSpace Ω] in
theorem density (hn : 0 < n) (m : ℕ) (hm : 0 < m) (ω : Ω)
    (support : ∀ i, X i ω ∈ Set.Ioc (0:ℝ) 1) :
    (∀ j, 0 ≤ height X m j ω) ∧
    (∑ j ∈ Finset.range m, (knot m (j+1) - knot m j) * height X m j ω) = 1 := by
  have pos (j : ℕ) : 0 < knot m (j+1) - knot m j := by
    unfold knot
    apply sub_pos.mpr
    exact (div_lt_div_iff_of_pos_right (by positivity : 0 < (m:ℝ))).mpr (by norm_cast; omega)
  constructor
  · intro j
    apply div_nonneg _ (pos j).le
    unfold freq avg
    apply mul_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun i _ => by simp [hit, Set.indicator]; split <;> simp
  · unfold height
    simp_rw [show ∀ j, (knot m (j+1) - knot m j) *
        (freq X (knot m j) (knot m (j+1)) ω / (knot m (j+1) - knot m j)) =
        freq X (knot m j) (knot m (j+1)) ω from fun j => mul_div_cancel₀ _ (pos j).ne']
    unfold freq avg
    rw [← Finset.sum_mul, Finset.sum_comm]
    simp only [Function.comp_apply, hit_sum m hm (support _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0)

theorem density_ae (hn : 0 < n) (D : Density f d) (S : Sample μ X f)
    (m : ℕ) (hm : 0 < m) :
    ∀ᵐ ω ∂μ, (∀ j, 0 ≤ height X m j ω) ∧
      (∑ j ∈ Finset.range m, (knot m (j+1) - knot m j) * height X m j ω) = 1 := by
  have hs (i : Fin n) : ∀ᵐ ω ∂μ, X i ω ∈ Set.Ioc (0:ℝ) 1 := by
    have hme : Measurable (hit 0 1) := measurable_const.indicator measurableSet_Ioc
    have hi : Integrable (fun ω => hit 0 1 (X i ω)) μ := by
      apply Integrable.of_bound (hme.comp (S.measurable i)).aestronglyMeasurable 1
      exact Filter.Eventually.of_forall fun ω => by simp [hit, Set.indicator]; split <;> simp
    have hzero : (fun ω => 1 - hit 0 1 (X i ω)) =ᵐ[μ] 0 := by
      apply (MeasureTheory.integral_eq_zero_iff_of_nonneg _
        ((integrable_const (1:ℝ)).sub hi)).mp
      · simp only [Pi.sub_apply]
        rw [MeasureTheory.integral_sub (integrable_const _) hi,
          S.law i 0 1 le_rfl zero_lt_one le_rfl, D.mass]
        simp
      · intro ω
        simp [hit, Set.indicator]
        split <;> simp
    filter_upwards [hzero] with ω hw
    by_contra hh
    simp [hit, Set.indicator_of_notMem hh] at hw
  filter_upwards [ae_all_iff.mpr hs] with ω hw
  exact density hn m hm ω hw

def objective (X : Fin n → Ω → ℝ) (m : ℕ) (ω : Ω) (c : ℕ → ℝ) :=
  ∑ j ∈ Finset.range m, ((knot m (j+1) - knot m j) * (c j)^2 -
    2 * freq X (knot m j) (knot m (j+1)) ω * c j)

omit [MeasurableSpace Ω] in
theorem least_squares (m : ℕ) (hm : 0 < m) (ω : Ω) (c : ℕ → ℝ) :
    objective X m ω (fun j => height X m j ω) ≤ objective X m ω c := by
  apply Finset.sum_le_sum
  intro j _
  exact bin_minimizer (a := knot m j) (b := knot m (j+1))
    ((div_lt_div_iff_of_pos_right (by positivity : 0 < (m:ℝ))).mpr (by norm_cast; omega))
    _ _
end
end Phorograms.Histogram
