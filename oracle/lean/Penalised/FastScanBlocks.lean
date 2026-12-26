module
public import Penalised.FastRareRate
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! Compact-window rare scans. Pairwise independent separated blocks suffice.
The compact Gaussian extreme-value input, the geometric block cover and the
scan estimates on its gaps are hypotheses. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanBlocks
open Filter Topology Real MeasureTheory ProbabilityTheory Set

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A quadratic error relative to the sum of individual tail probabilities,
with no assumption of identical marginal probabilities. -/
theorem union_lower {E : ι → Set Ω} (s : Finset ι) (hm : ∀ i, MeasurableSet (E i))
    (hi : Pairwise fun i j => IndepSet (E i) (E j) μ) :
    (∑ i ∈ s, μ.real (E i)) - (∑ i ∈ s, μ.real (E i))^2 / 2 ≤
      μ.real (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have h : μ.real (E i ∩ ⋃ j ∈ s, E j) ≤ μ.real (E i) * ∑ j ∈ s, μ.real (E j) := by
      rw [show (E i ∩ ⋃ j ∈ s, E j) = ⋃ j ∈ s, (E i ∩ E j) by
        ext ω; simp, Finset.mul_sum]
      refine (measureReal_biUnion_finset_le s (fun j => E i ∩ E j)).trans_eq ?_
      refine Finset.sum_congr rfl fun j hj => ?_
      have hn : i ≠ j := by rintro rfl; contradiction
      simp only [measureReal_def, (hi hn).measure_inter_eq_mul, ENNReal.toReal_mul]
    rw [Finset.sum_insert his, Finset.set_biUnion_insert]
    have he := measureReal_union_add_inter' (μ := μ) (t := ⋃ j ∈ s, E j) (hm i) (measure_ne_top μ _) (measure_ne_top μ _)
    nlinarith [sq_nonneg (μ.real (E i))]

/-- Separated rare blocks have the same first-order intensity as their
sum, uniformly in how fast the number of blocks grows. -/
theorem union_limit {K : ℕ → ℕ} {ρ : ℕ → ℝ} {B : ℝ}
    (E : (n : ℕ) → Fin (K n) → Set Ω)
    (hm : ∀ n i, MeasurableSet (E n i))
    (hi : ∀ n, Pairwise fun i j => IndepSet (E n i) (E n j) μ)
    (hr : ∀ᶠ n in atTop, 0 < ρ n) (hz : Tendsto ρ atTop (𝓝 0))
    (ht : Tendsto (fun n => (∑ i, μ.real (E n i)) / ρ n) atTop (𝓝 B)) :
    Tendsto (fun n => μ.real (⋃ i, E n i) / ρ n) atTop (𝓝 B) := by
  have hb := ht.sub ((((ht.pow 2).mul hz).div_const 2))
  simp only [mul_zero, zero_div, sub_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb ht ?_ ?_
  · filter_upwards [hr] with n hn
    have h := div_le_div_of_nonneg_right (union_lower Finset.univ (hm n) (hi n)) hn.le
    simp only [Finset.mem_univ, iUnion_true] at h
    refine le_trans (le_of_eq ?_) h
    field_simp
  · filter_upwards [hr] with n hn
    exact div_le_div_of_nonneg_right (measureReal_iUnion_fintype_le (E n)) hn.le

def width (L : ℝ) := exp (-L/2 - log L/3)
def rare (x : ℝ) := exp (-x/2)
def threshold (L x y : ℝ) := L + 5/3 * log L + x + y
def kernel (v : ℝ) := (√v)^3 * exp (-v/2)

theorem normalization {L : ℝ} (hL : 0 < L) (x y : ℝ) :
    kernel (threshold L x y) / (L * width L * rare x) =
      rare y * (√(threshold L x y / L))^3 := by
  have hl : √L = exp (log L / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hL]
    congr 1
    ring
  have he : exp (-threshold L x y / 2) * (√L)^3 =
      L * width L * rare x * rare y := by
    rw [hl, ← exp_natCast_mul, ← exp_add]
    unfold width rare
    conv_rhs => lhs; lhs; lhs; rw [← exp_log hL]
    rw [← exp_add, ← exp_add, ← exp_add]
    unfold threshold
    congr 1
    ring
  rw [Real.sqrt_div' _ hL.le, div_pow, kernel]
  rw [← mul_div_assoc, div_eq_div_iff (by unfold width rare; positivity) (by positivity)]
  linear_combination (√(threshold L x y))^3 * he

variable {L x : ℕ → ℝ}

theorem threshold_ratio (hL : Tendsto L atTop atTop)
    (hx : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun n => threshold (L n) (x n) y / L n) atTop (𝓝 1) := by
  have hl : Tendsto (fun n => log (L n) / L n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have ht := (((hl.const_mul (5/3 : ℝ)).const_add 1).add hx).add
    ((tendsto_const_nhds (x := y)).div_atTop hL)
  simp only [mul_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  unfold threshold
  field_simp

theorem kernel_limit (hL : Tendsto L atTop atTop)
    (hx : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun n => kernel (threshold (L n) (x n) y) /
      (L n * width (L n) * rare (x n))) atTop (𝓝 (rare y)) := by
  have ht := ((threshold_ratio hL hx y).sqrt.pow 3).const_mul (rare y)
  simp only [sqrt_one, one_pow, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  exact (normalization hn _ _).symm

theorem rare_limit (hx : Tendsto x atTop atTop) :
    Tendsto (fun n => rare (x n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => -(x n / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (hx.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  simpa [Function.comp_def, rare, neg_div] using tendsto_exp_atBot.comp ht

/-- A fixed compact start block, scaled to duration floor one.
J denotes the start window length in the L-rescaled coordinates,
P the block length and M its separating gap in units of the width floor. -/
theorem block_limit {K : ℕ → ℕ} {y J P M c : ℝ}
    (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (E : (n : ℕ) → Fin (K n) → Set Ω)
    (hm : ∀ n i, MeasurableSet (E n i))
    (hi : ∀ n, Pairwise fun i j => IndepSet (E n i) (E n j) μ)
    (hK : Tendsto (fun n => (K n : ℝ) * (L n * width (L n))) atTop (𝓝 (J/(P+M))))
    {prob : ℕ → ℝ} (hp : ∀ n i, μ.real (E n i) = prob n)
    (hcomp : Tendsto (fun n => prob n / kernel (threshold (L n) (x n) y)) atTop
      (𝓝 (c * (1-1/M) * P))) :
    Tendsto (fun n => μ.real (⋃ i, E n i) / rare (x n)) atTop
      (𝓝 (c * J * rare y * (1-1/M) * (P/(P+M)))) := by
  refine union_limit E hm hi (.of_forall fun n => exp_pos _) (rare_limit hx) ?_
  have h := (hK.mul hcomp).mul (kernel_limit hL hs y)
  rw [show J/(P+M)*(c*(1-1/M)*P)*rare y =
    c * J * rare y * (1-1/M) * (P/(P+M)) by ring] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0),
    (threshold_ratio hL hs y).eventually (lt_mem_nhds zero_lt_one)] with n hl ht
  have hv : 0 < threshold (L n) (x n) y := (div_pos_iff_of_pos_right hl).mp ht
  have hk : 0 < kernel (threshold (L n) (x n) y) := by unfold kernel; positivity
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hw : 0 < width (L n) := exp_pos _
  have hr : 0 < rare (x n) := exp_pos _
  field_simp

/-- Two-sided Kabluchko coefficient in dimension one. -/
def cStar : ℝ := 1 / (2 * √(2*π))

/-- P=M², durations in [1,M]. The cover may use a different partition
for each M. Only the *omitted* events need a coarse union bound. -/
structure Pack (μ : Measure Ω) (L x : ℕ → ℝ) (S : ℕ → Set Ω) (J y C M : ℝ) where
  K : ℕ → ℕ
  E : (n : ℕ) → Fin (K n) → Set Ω
  measurable : ∀ n i, MeasurableSet (E n i)
  indep : ∀ n, Pairwise fun i j => IndepSet (E n i) (E n j) μ
  count : Tendsto (fun n => (K n : ℝ) * (L n * width (L n))) atTop (𝓝 (J/(M^2+M)))
  prob : ℕ → ℝ
  equal : ∀ n i, μ.real (E n i) = prob n
  compact : Tendsto (fun n => prob n / kernel (threshold (L n) (x n) y)) atTop
      (𝓝 (cStar * (1-1/M) * M^2))
  sub : ∀ᶠ n in atTop, (⋃ i, E n i) ⊆ S n
  gap : ∀ᶠ n in atTop, μ.real (S n \ ⋃ i, E n i) ≤ (C/M) * rare (x n)

theorem Pack.limit {S : ℕ → Set Ω} {J y C M : ℝ}
    (b : Pack μ L x S J y C M) (hL : Tendsto L atTop atTop)
    (hx : Tendsto x atTop atTop) (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hM : 1 < M) :
    Tendsto (fun n => μ.real (⋃ i, b.E n i) / rare (x n)) atTop
      (𝓝 (cStar * J * rare y * (1 - 2/(M+1)))) := by
  have h := block_limit hL hx hs b.E b.measurable b.indep b.count b.equal b.compact
  have h0 : 0 < M := by linarith
  rw [show cStar * J * rare y * (1 - 1 / M) * (M^2 / (M^2+M)) =
    cStar * J * rare y * (1 - 2/(M+1)) by field_simp; ring] at h
  exact h

/-- Transfer from compact scan tails to the rare full-window asymptotic
for a constant threshold offset. No rate of convergence in the compact
scan theorem is used. -/
theorem scan_limit {S : ℕ → Set Ω} {J y C : ℝ}
    (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hp : ∀ᶠ M in atTop, Nonempty (Pack μ L x S J y C M)) :
    Tendsto (fun n => μ.real (S n) / rare (x n)) atTop (𝓝 (cStar * J * rare y)) := by
  let B := cStar * J * rare y
  have ht : Tendsto (fun M : ℝ => B * (1 - 2/(M+1))) atTop (𝓝 B) := by
    simpa using (((tendsto_const_nhds (x := (2:ℝ))).div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_id)).const_sub 1).const_mul B
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨M,⟨⟨b⟩,hm⟩,ht'⟩ := ((hp.and (eventually_gt_atTop 1)).and
      (ht.eventually (lt_mem_nhds ha))).exists
    filter_upwards [b.sub, (b.limit hL hx hs hm).eventually (lt_mem_nhds ht')] with n hn hn'
    exact lt_of_lt_of_le hn' (div_le_div_of_nonneg_right (measureReal_mono hn)
      (exp_pos _).le)
  · have hu := ht.add ((tendsto_const_nhds (x := C)).div_atTop (tendsto_id (α := ℝ)))
    rw [add_zero] at hu
    obtain ⟨M,⟨⟨b⟩,hm⟩,hu'⟩ := ((hp.and (eventually_gt_atTop 1)).and
      (hu.eventually (gt_mem_nhds ha))).exists
    filter_upwards [b.gap, ((b.limit hL hx hs hm).add_const (C/M)).eventually
      (gt_mem_nhds hu')] with n hn hn'
    have hr : 0 < rare (x n) := exp_pos _
    apply lt_of_le_of_lt _ hn'
    have hsub : S n ⊆ (⋃ i, b.E n i) ∪ (S n \ ⋃ i, b.E n i) := by tauto_set
    have h := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
    exact h.trans (add_le_add le_rfl hn)

theorem width_limit (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => L n * width (L n)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => log (L n) / L n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hL.atTop_div_const (by norm_num : (0 : ℝ) < 4)))) ?_ ?_
  · filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_nonneg hn.le (exp_pos _).le
  filter_upwards [hL.eventually (eventually_gt_atTop 0),
    hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))] with n hn ht
  have hu := (div_lt_iff₀ hn).mp ht
  conv_lhs => lhs; rw [← exp_log hn]
  unfold width
  simp only [Function.comp_apply, ← exp_add, exp_le_exp]
  linarith

/-- Number of complete periods in a rescaled interval, including its last gap. -/
theorem count_limit (hL : Tendsto L atTop atTop) {J P M : ℝ}
    (hJ : 0 ≤ J) (hPM : 0 < P + M) :
    Tendsto (fun n => (⌊J / (P+M) / (L n * width (L n))⌋₊ : ℝ) *
      (L n * width (L n))) atTop (𝓝 (J/(P+M))) := by
  have hb := (width_limit hL).const_sub (J/(P+M))
  rw [sub_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds ?_ ?_
  · filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    have hv : 0 < L n * width (L n) := mul_pos hn (exp_pos _)
    have ht := (div_lt_iff₀ hv).mp (Nat.lt_floor_add_one (J / (P+M) / (L n * width (L n))))
    linarith
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  have hv : 0 < L n * width (L n) := mul_pos hn (exp_pos _)
  exact (le_div_iff₀ hv).mp (Nat.floor_le (div_nonneg (div_nonneg hJ hPM.le) hv.le))

theorem interior_coeff {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (har : a^2*r^3 = 6) :
    16*cStar / (2*a*r)^2 = r / (3 * √(2*π)) := by
  unfold cStar
  field_simp
  nlinarith

end OracleCount.Penalised.Extreme.Fast.ScanBlocks
