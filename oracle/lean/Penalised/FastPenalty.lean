module
public import Penalised.FastRate
public import Penalised.Comparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! Uniform replacement of the empirical power penalty by the weighted bin count. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real Filter Topology MeasureTheory Set

variable {n : ℕ} {w : ℕ → ℝ} {f g : ℝ → ℝ} {a A γ : ℝ}

def penalty (γ : ℝ) (X : Fin n → ℝ) (D : Bins) :=
  ∑ e ∈ D, sampleHeight X e.1 e.2 ^ γ * (1 - sampleMass X e.1 e.2)

def relativeRate (w : ℕ → ℝ) (n : ℕ) := √(log n/(n*w n))

def Relative (f : ℝ → ℝ) (X : Fin n → ℝ) (w ε : ℝ) :=
  ∀ l r : ℝ, 0 ≤ l → r ≤ 1 → w ≤ r-l →
    |sampleMass X l r / (prim f r - prim f l) - 1| ≤ ε

theorem Dense.relative_zero (h : Dense w) : Tendsto (relativeRate w) atTop (𝓝 0) := by
  unfold relativeRate
  simpa [Pi.inv_apply] using h.dense.inv_tendsto_atTop.sqrt

theorem penalty_one (X : Fin n → ℝ) (D : Bins) : penalty 1 X D = weight X D := by
  simp [penalty,weight]

theorem penalty_zero {D : Bins} (hd : FreePartition D) (X : Fin n → ℝ) :
    penalty 0 X D = D.card - sampleMass X 0 1 := by
  have hu := (unit_partition (G := 1) (by decide)).free
  have hs := (refines_unit hd).sum_sampleMass hu hd (b := (0,1)) (by simp) X
  rw [children_unit hd] at hs
  simp [penalty,Finset.sum_sub_distrib,hs]

theorem penalty_zero_ae (hf : Dens f g) (hn : 0 < n) :
    ∀ᵐ X ∂law (densLaw f) n, ∀ D, FreePartition D → penalty 0 X D = D.card - 1 := by
  filter_upwards [hf.reg n] with X hX D hd
  rw [penalty_zero hd,sampleMass_unit X hn hX.mem]

theorem relative_sq (hf : Dens f g) (hn : 2 ≤ n) (ha : 0 < a) (hs : Slopes f a A)
    (X : Fin n → ℝ) {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) :
    (sampleMass X l r/(prim f r-prim f l)-1)^2 * mean (densLaw f) n (Ico l r) =
      score (densLaw f) (Ico l r) X ^ 2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp : 0 < prim f r-prim f l :=
    (mul_pos ha (sub_pos.mpr hlr)).trans_le (hs l r hl hlr.le hr).1
  rw [score,div_pow,← count_Ico,mass_eq hf hn hl hlr.le hr,sq_sqrt (by positivity)]
  field_simp

/-- Uniform over all real intervals, whether or not their endpoints
are chosen from the sample. -/
theorem Dense.relative_poly (k : ℕ) (h : Dense w) (hf : Dens f g) (hs : Slopes f a A)
    (ha : 0 < a) (hA : 0 < A) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ᶠ n in atTop,
      (law (densLaw f) n).real {X | ¬ Relative f X (w n) (C*relativeRate w n)} ≤ B/n^(k+2) := by
  have := hf.prob
  obtain ⟨B,hB,hb⟩ := long_bins
  let T := 2*((k:ℝ)+3)
  have ht : 6 ≤ T := by unfold T; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht' : 0 < T := by linarith
  let P := 64*T*(4*A/a+2)+1
  have hp : 0 < P := by unfold P; positivity
  have hb' : 0 < B := by linarith
  refine ⟨√(P/a),192*B*(4*A/a+1),by positivity,by positivity,?_⟩
  filter_upwards [h.positive,h.dense.eventually (eventually_ge_atTop (2*T/a+1)),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1),eventually_ge_atTop 2] with n hw hd hl hn
  change 1 ≤ log (n:ℝ) at hl
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hl' : 0 < log (n:ℝ) := by linarith
  have hsize := (le_div_iff₀ hl').mp hd
  have h0 : 0 < 2*T/a * log n := by positivity
  have hmass : 1 ≤ n*w n := by linarith
  have hx : T*log n ≤ n*a*w n/2 := by
    have he := mul_le_mul_of_nonneg_left hsize ha.le
    field_simp at he
    linarith [mul_pos ha hl']
  obtain ⟨R,hr,hi,he,hall⟩ := hb hf hn hs ha hA hw (by nlinarith : 1 ≤ T*log n) hx
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (show 0 ≤ᵐ[law (densLaw f) n] R from Eventually.of_forall hr) hi 1
  rw [one_mul] at hmark
  refine le_trans ?_ (hmark.trans (he.trans ?_))
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hall] with X hX hbad
    by_contra hnot
    have hR : R X < 1 := lt_of_not_ge hnot
    apply hbad
    intro l r hl0 hr1 hw'
    have hlr : l < r := sub_pos.mp (hw.trans_le hw')
    have hs' := hX {(l,r)} (by simpa using And.intro hl0 (And.intro hr1 hw')) (by simp)
    rw [Finset.sum_singleton] at hs'
    change max (score (densLaw f) (Ico l r) X ^ 2 -
      (√(longPrice a A (T*log n)))^2) 0 ≤ R X at hs'
    rw [sq_sqrt (by unfold longPrice; positivity)] at hs'
    have hu : score (densLaw f) (Ico l r) X ^ 2 ≤ P*log n := by
      unfold P
      have ht := (le_max_left _ _).trans hs'
      unfold longPrice at ht
      linarith
    have hv : n*a*w n ≤ mean (densLaw f) n (Ico l r) := by
      rw [mass_eq hf hn hl0 hlr.le hr1,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hw' ha.le).trans
        (hs _ _ hl0 hlr.le hr1).1) hn'.le
    unfold relativeRate
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < n*a*w n by positivity)
    refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_
    rw [relative_sq hf hn ha hs X hl0 hr1 hlr]
    exact hu.trans_eq (by field_simp)
  · rw [show -(T*log (n:ℝ))/2 = -((↑(k+3):ℝ)*log (n:ℝ)) by unfold T; push_cast; ring,
      exp_neg,exp_natCast_mul,exp_log hn']
    have h1 : 192/w n ≤ 192*(n:ℝ) := (div_le_iff₀ hw).mpr (by linarith)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [show k+3 = k+2+1 by omega,pow_succ]
    field_simp

theorem Dense.relative (h : Dense w) (hf : Dens f g) (hs : Slopes f a A)
    (ha : 0 < a) (hA : 0 < A) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ᶠ n in atTop,
      (law (densLaw f) n).real {X | ¬ Relative f X (w n) (C*relativeRate w n)} ≤ B/n^2 := by
  simpa using h.relative_poly 0 hf hs ha hA

theorem power_modulus (γ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t-1| ≤ 1/2 → |t^γ-1| ≤ K*|t-1| := by
  have hc : ContDiffOn ℝ 1 (fun t : ℝ => t^γ) (Icc (1/2:ℝ) (3/2)) := by
    intro t ht
    exact (Real.contDiffAt_rpow_const_of_ne (by linarith [ht.1] : t ≠ 0)).contDiffWithinAt
  obtain ⟨K,hk⟩ := hc.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  refine ⟨K,K.coe_nonneg,fun t ht => ?_⟩
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  simpa [Real.dist_eq] using hk.dist_le_mul t ⟨by linarith,by linarith⟩ 1 (by norm_num)

private theorem weight_change {X : Fin n → ℝ} {ε l r K : ℝ}
    (ha : 0 < a) (hs : Slopes f a A) (hg : 0 ≤ γ) (hk : 0 ≤ K)
    (hpow : ∀ t : ℝ, |t-1| ≤ 1/2 → |t^γ-1| ≤ K*|t-1|)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r)
    (hε : ε ≤ 1/2) (h : |sampleMass X l r/(prim f r-prim f l)-1| ≤ ε) :
    |sampleHeight X l r ^ γ * (1-sampleMass X l r) - powerWeight f γ (l,r)| ≤
      K*ε * powerWeight f γ (l,r) + A^γ * sampleMass X l r := by
  let p := prim f r - prim f l
  let t := sampleMass X l r/p
  let y := p/(r-l)
  have hw := sub_pos.mpr hlr
  have hp : 0 < p := (mul_pos ha hw).trans_le (hs l r hl hlr.le hr).1
  have hy : 0 ≤ y := div_nonneg hp.le hw.le
  have hy' : y ≤ A := (div_le_iff₀ hw).mpr (hs l r hl hlr.le hr).2
  have hm := mass_bounds X l r
  have ht : 0 ≤ t := div_nonneg hm.1 hp.le
  have he : sampleHeight X l r = t*y := by
    change sampleMass X l r / (r-l) = sampleMass X l r / p * (p / (r-l))
    field_simp
  have hu : |t^γ-1| ≤ K*ε := (hpow t (h.trans hε)).trans (mul_le_mul_of_nonneg_left h hk)
  rw [he,mul_rpow ht hy]
  change |t^γ*y^γ*(1-sampleMass X l r)-y^γ| ≤ K*ε*y^γ+A^γ*sampleMass X l r
  rw [show t^γ*y^γ*(1-sampleMass X l r)-y^γ =
    (t^γ-1)*y^γ*(1-sampleMass X l r) - y^γ*sampleMass X l r by ring]
  have hyy := rpow_nonneg hy γ
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hyy,abs_of_nonneg (sub_nonneg.mpr hm.2),
    abs_of_nonneg hm.1]
  exact add_le_add ((mul_le_of_le_one_right (by positivity) (sub_le_self _ hm.1)).trans
    (mul_le_mul_of_nonneg_right hu hyy)) (mul_le_mul_of_nonneg_right (rpow_le_rpow hy hy' hg) hm.1)

/-- A common event for all nonnegative powers and all feasible partitions.
The additive correction accounts for the subtracted sample masses. -/
def PenaltyOK (f : ℝ → ℝ) (X : Fin n → ℝ) (w A r : ℝ) (C : ℝ → ℝ) :=
  ∀ γ : ℝ, 0 ≤ γ → ∀ D : Bins, Valid w D →
    |penalty γ X D - total D (powerWeight f γ)| ≤
      C γ*r * total D (powerWeight f γ) + A^γ

theorem Dense.penalty_bound (h : Dense w) (hf : Dens f g) (hs : Slopes f a A)
    (ha : 0 < a) (hA : 0 < A) :
    ∃ (C : ℝ → ℝ) (B : ℝ), (∀ γ, 0 ≤ C γ) ∧ 0 < B ∧ ∀ᶠ n in atTop,
      (law (densLaw f) n).real
        {X | ¬ PenaltyOK f X (w n) A (relativeRate w n) C} ≤ B/n^2 := by
  have := hf.prob
  obtain ⟨D,B,hD,hB,hh⟩ := h.relative hf hs ha hA
  choose K hk hk' using power_modulus
  refine ⟨fun γ => K γ*D,B,fun γ => mul_nonneg (hk γ) hD.le,hB,?_⟩
  have hz : Tendsto (fun n => D*relativeRate w n) atTop (𝓝 0) := by
    simpa using h.relative_zero.const_mul D
  filter_upwards [hh,hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hz'
  refine (measureReal_mono ?_).trans hn
  intro X hbad hgood
  apply hbad
  intro γ hg S hS
  have hu := (unit_partition (G := 1) (by decide)).free
  have he := (refines_unit hS.1).sum_sampleMass hu hS.1 (b := (0,1)) (by simp) X
  rw [children_unit hS.1] at he
  unfold penalty total
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbin (e : ℝ × ℝ) (he : e ∈ S) := weight_change ha hs hg (hk γ) (hk' γ)
    (hS.1.proper e he).1 (hS.1.proper e he).2.2 (hS.1.proper e he).2.1 hz'.le
    (hgood _ _ (hS.1.proper e he).1 (hS.1.proper e he).2.2 (hS.2 _ he))
  refine (Finset.sum_le_sum hbin).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,he,← mul_assoc]
  exact add_le_add le_rfl (mul_le_of_le_one_right (rpow_nonneg hA.le _) (mass_bounds X _ _).2)

/-- The two weighted counts in the draft are sums over complementary
subsets of the same partition. -/
theorem PenaltyOK.scaled {X : Fin n → ℝ} {w r d : ℝ} {C : ℝ → ℝ} {D : Bins}
    (h : PenaltyOK f X w A r C) (hg : 0 ≤ γ) (hd : 0 < d) (hD : Valid w D) (u : ℝ) :
    let S := total (shorts D u) (powerWeight f γ)/d
    let U := total (longs D u) (powerWeight f γ)/d
    |penalty γ X D / d - (S+U)| ≤ C γ*r*(S+U) + A^γ/d := by
  intro S U
  have he : S+U = total D (powerWeight f γ)/d := by
    unfold S U
    rw [← add_div,split_total]
  rw [he,← sub_div,abs_div,abs_of_pos hd,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (h γ hg D hD) hd.le

/-- Only the row laws matter. In particular, independence between
samples of different sizes is unnecessary. -/
theorem Dense.penalty_ae (h : Dense w) (hf : Dens f g) (hs : Slopes f a A)
    (ha : 0 < a) (hA : 0 < A) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ∀ n, Ω → Fin n → ℝ) (hX : ∀ n, MeasurePreserving (X n) μ (law (densLaw f) n)) :
    ∃ C : ℝ → ℝ, (∀ γ, 0 ≤ C γ) ∧
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, PenaltyOK f (X n ω) (w n) A (relativeRate w n) C := by
  have := hf.prob
  obtain ⟨C,B,hC,hB,hbound⟩ := h.penalty_bound hf hs ha hA
  refine ⟨C,hC,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound
  let E := fun n => {Y : Fin n → ℝ | ¬ PenaltyOK f Y (w n) A (relativeRate w n) C}
  let F : ℕ → Set Ω := fun n => if N ≤ n then X n ⁻¹' E n else ∅
  have hF (n : ℕ) : μ (F n) ≤ ENNReal.ofReal (B/(n:ℝ)^2) := by
    by_cases hn : N ≤ n
    · simp only [F,ite_eq_left hn]
      refine ((hX n).measure_preimage_le _).trans ?_
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hN n hn)
    simp [F,hn]
  have hsum : Summable fun n : ℕ => B/(n:ℝ)^2 := by
    simpa [div_eq_mul_inv] using ((Real.summable_nat_pow_inv (p := 2)).mpr one_lt_two).mul_left B
  have hfin : ∑' n, μ (F n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hF)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω,eventually_ge_atTop N] with n hn hn'
  simpa [F,E,hn'] using hn

/-- On one probability-one set, every fixed power and every sequence of
feasible partitions satisfy the normalized replacement. The sequence can
be chosen separately on each sample path. -/
theorem Dense.penalty_limit (h : Dense w) (hf : Dens f g) (hs : Slopes f a A)
    (ha : 0 < a) (hA : 0 < A) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ∀ n, Ω → Fin n → ℝ) (hX : ∀ n, MeasurePreserving (X n) μ (law (densLaw f) n)) :
    ∀ᵐ ω ∂μ, ∀ γ : ℝ, 0 ≤ γ → ∀ D : ℕ → Bins, (∀ᶠ n in atTop, Valid (w n) (D n)) →
      Tendsto (fun n => |penalty γ (X n ω) (D n) - total (D n) (powerWeight f γ)| /
        (countScale (gap w) n + total (D n) (powerWeight f γ))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hgood⟩ := h.penalty_ae hf hs ha hA X hX
  filter_upwards [hgood] with ω hω γ hg D hD
  have hd := h.scales.count_top
  have hz : Tendsto (fun n => C γ*relativeRate w n + A^γ/countScale (gap w) n)
      atTop (𝓝 0) := by
    simpa using (h.relative_zero.const_mul (C γ)).add ((tendsto_const_nhds (x := A^γ)).div_atTop hd)
  refine squeeze_zero' ?_ ?_ hz
  all_goals
    filter_upwards [hω,hD,hd.eventually (eventually_gt_atTop 0)] with n hn hvalid hd'
    have hpos : 0 ≤ total (D n) (powerWeight f γ) := by
      refine Finset.sum_nonneg fun e he => rpow_nonneg ?_ _
      have hlt := (hvalid.1.proper e he).2.1
      exact div_nonneg (sub_nonneg.mpr (hf.mono hlt.le)) (sub_nonneg.mpr hlt.le)
  · positivity
  rw [div_le_iff₀ (by positivity : 0 < countScale (gap w) n + total (D n) (powerWeight f γ))]
  refine (hn γ hg _ hvalid).trans ?_
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd'.le)
    (mul_nonneg (hC γ) (sqrt_nonneg _))) ?_
  rw [mul_add,div_mul_cancel₀ _ hd'.ne']
  exact le_add_of_nonneg_right (by positivity)

end OracleCount.Penalised.Extreme.Fast
