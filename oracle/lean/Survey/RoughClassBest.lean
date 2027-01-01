import Survey.RoughClassLower
import Survey.Oracle
import PrunedTree.RoughPower
import TameRisk.Main

/-! # The best bins on a class of rough densities

Cut from left to right as soon as the squared bias of the bin is M/n. Each full bin adds (M/n)^(1/3) to the roughness of
order 2/3, so there are about n^(1/3) bins, and each costs at most 2M/n. So for p ≥ 2/3 the best bins, chosen before or
after the data, have the rate n^(-2/3) on the whole class. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
open OracleCount OracleCount.RoughRisk OracleCount.JumpRisk

variable {p M v : ℝ} {f : ℝ → ℝ} {n : ℕ}

/-- **Cutting at equal bias**, before the data. S is the family of the bins with the full bias M/n. -/
theorem cut_before (h : BDens f M) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ S C : Bins, (∀ I ∈ S, a ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ 1 ∧ M/n ≤ SharpRisk.bias f I.1 I.2) ∧
      (S : Set (ℝ × ℝ)).PairwiseDisjoint (fun I => Ioc I.1 I.2) ∧ Patch (fun _ => True) a 1 C ∧
      (∀ I ∈ C, SharpRisk.bias f I.1 I.2 ≤ M/n) ∧ C.card ≤ S.card + 1 := by
  have hM := bound_pos h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set c := 1/(M*n)
  have hc : 0 < c := by positivity
  have hcb : M^2*c = M/n := by simp only [c]; field_simp
  obtain ⟨m, hm⟩ := exists_nat_ge ((1-a)/c)
  rw [div_le_iff₀ hc] at hm
  have stop {a : ℝ} (ha1 : a ≤ 1) (hb : a < 1 → SharpRisk.bias f a 1 ≤ M/n) :
      ∃ S C : Bins, (∀ I ∈ S, a ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ 1 ∧ M/n ≤ SharpRisk.bias f I.1 I.2) ∧
      (S : Set (ℝ × ℝ)).PairwiseDisjoint (fun I => Ioc I.1 I.2) ∧ Patch (fun _ => True) a 1 C ∧
      (∀ I ∈ C, SharpRisk.bias f I.1 I.2 ≤ M/n) ∧ C.card ≤ S.card + 1 := by
    rcases ha1.eq_or_lt with rfl | hlt
    · exact ⟨∅, ∅, by simp, by simp, SharpRisk.patch_empty _, by simp, by simp⟩
    · exact ⟨∅, {(a,1)}, by simp, by simp, Patch.singleton hlt trivial trivial, by simpa using hb hlt, by simp⟩
  induction m generalizing a with
  | zero =>
    have : a = 1 := le_antisymm ha1 (by simpa using hm)
    exact stop ha1 fun hlt => absurd this hlt.ne
  | succ m ih =>
    rcases le_or_gt 1 (a+c) with h1 | h1
    · refine stop ha1 fun hlt => (bias_short h hlt).trans ?_
      rw [← hcb]; gcongr; linarith
    rcases le_or_gt (SharpRisk.bias f a 1) (M/n) with h2 | h2
    · exact stop ha1 fun _ => h2
    have h3 : SharpRisk.bias f a (a+c) ≤ M/n := by
      refine (bias_short h (by linarith)).trans_eq ?_
      rw [add_sub_cancel_left, hcb]
    obtain ⟨t, ht, hb⟩ := intermediate_value_Icc h1.le (bias_cont h (r := 1)
      (by linarith : a < a+c)) ⟨h3, h2.le⟩
    simp only at hb
    have hat : a < t := by linarith [ht.1]
    obtain ⟨S, C, s1, s2, s3, s4, s5⟩ := ih (ha.trans hat.le) ht.2 (by push_cast at hm; linarith [ht.1])
    have hnot : (a,t) ∉ S := fun hS => (s1 _ hS).1.not_gt hat
    refine ⟨insert (a,t) S, {(a,t)} ∪ C, ?_, ?_, (Patch.singleton hat trivial trivial).append s3 hat.le ht.2, ?_, ?_⟩
    · intro I hI
      rcases Finset.mem_insert.mp hI with rfl | hI
      · exact ⟨le_rfl, hat, ht.2, hb.ge⟩
      · obtain ⟨b1, b2⟩ := s1 I hI
        exact ⟨hat.le.trans b1, b2⟩
    · rw [Finset.coe_insert]
      refine s2.insert fun I hI _ => ?_
      exact disjoint_left.mpr fun x hx hy => (hx.2.trans (s1 I hI).1).not_gt hy.1
    · intro I hI
      rcases Finset.mem_union.mp hI with hI | hI
      · rw [Finset.mem_singleton.mp hI]; exact hb.le
      · exact s4 I hI
    · rw [Finset.card_insert_of_notMem hnot]
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_singleton]; omega

/-- The mean loss of a fixed partition with bias at most M/n in each bin. -/
theorem fixed_le (h : BDens f M) (hn : 0 < n) {B : Bins} (hB : FreePartition B)
    (hb : ∀ I ∈ B, SharpRisk.bias f I.1 I.2 ≤ M/n) :
    ∫ X, histLoss f X B ∂GeneralPilot.sampleLaw f n ≤ B.card * (2*M/n) := by
  have := h.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi (I) (hI : I ∈ B) := h.mass_var hn (hB.proper I hI).1 (hB.proper I hI).2.1.le (hB.proper I hI).2.2
  simp only [h.histLoss_eq hB, lossOf]
  have e (X : Fin n → ℝ) : ∑ I ∈ B, binLossOf f X I.1 I.2 =
      ∑ I ∈ B, (SharpRisk.bias f I.1 I.2 + massErr f X I.1 I.2 ^ 2 / (I.2 - I.1)) :=
    Finset.sum_congr rfl fun I hI => h.binLoss X (hB.proper I hI).2.1
  simp only [e]
  change ∫ X, _ ∂iidLaw (densLaw f) n ≤ _
  have hi2 (I) (hI : I ∈ B) : Integrable (fun X : Fin n → ℝ => SharpRisk.bias f I.1 I.2 +
      massErr f X I.1 I.2 ^ 2 / (I.2 - I.1)) (iidLaw (densLaw f) n) := (integrable_const _).add ((hi I hI).1.div_const _)
  rw [integral_finsetSum _ hi2, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun I hI => ?_
  have hl := sub_pos.mpr (hB.proper I hI).2.1
  rw [integral_add (integrable_const _) ((hi I hI).1.div_const _), integral_const, probReal_univ, one_smul, integral_div]
  have h2 := (hi I hI).2.trans (div_le_div_of_nonneg_right (h.mass_le (hB.proper I hI).2.1.le) hn'.le)
  calc _ ≤ M/n + M*(I.2-I.1)/n/(I.2-I.1) := by gcongr; exact hb I hI
    _ = _ := by field_simp; ring

/-- **Bins fixed before the data.** They have the rate n^(-2/3) on the class, for every p ≥ 2/3 and n ≥ 1. -/
theorem fixed_class (hp : 2/3 ≤ p) (hM : 0 < M) (hv : 0 < v) : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → ∀ f, RoughClass p M v f →
    fixedRisk f n ≤ A * (n:ℝ)^(-(2/3:ℝ)) := by
  have hp0 : 0 < p := by linarith
  set W := v^(2/(3*p)) with hW
  have hW0 : 0 < W := by positivity
  refine ⟨2*M*(W*M^(-(1/3:ℝ)) + 1), by positivity, fun n hn f hf => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨S, C, s1, s2, s3, s4, s5⟩ := cut_before hf.bdens hn le_rfl zero_le_one
  have hC : FreePartition C := ⟨s3.proper, s3.knots, s3.sep, s3.covers⟩
  have hS : Family S := ⟨fun I hI => ⟨(s1 I hI).1, (s1 I hI).2.1, (s1 I hI).2.2.1⟩, s2⟩
  have hr : RoughRisk.rough f S ≤ W := by
    rcases hp.eq_or_lt with rfl | hp
    · have := hf.roughLE S hS
      have e : ∑ I ∈ S, (SharpRisk.bias f I.1 I.2 / (I.2-I.1))^((2/3:ℝ)/2) * (I.2-I.1)^(1-(2/3:ℝ)) = RoughRisk.rough f S := by
        refine Finset.sum_congr rfl fun I hI => ?_
        have h1 := sub_pos.mpr (hS.sub I hI).2.1
        have h2 : (I.2 - I.1)^(1/3:ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
        rw [show (2/3:ℝ)/2 = 1/3 by norm_num, show (1:ℝ) - 2/3 = 1/3 by norm_num,
          Real.div_rpow (SharpRisk.bias_nonneg (hS.sub I hI).2.1.le) h1.le, div_mul_cancel₀ _ h2]
      rw [e] at this
      rw [hW]; norm_num; exact this
    · exact PrunedTree.Good.rough_power hp hf.roughLE S hS
  have h1 : (S.card:ℝ) * (M/n)^(1/3:ℝ) ≤ W := by
    refine le_trans ?_ hr
    rw [← nsmul_eq_mul, RoughRisk.rough]
    exact Finset.card_nsmul_le_sum _ _ _ fun I hI => Real.rpow_le_rpow (by positivity) (s1 I hI).2.2.2 (by norm_num)
  have h2 : (S.card:ℝ) ≤ W * M^(-(1/3:ℝ)) * (n:ℝ)^(1/3:ℝ) := by
    rw [← le_div_iff₀ (by positivity), Real.div_rpow hM.le hn0.le] at h1
    refine h1.trans_eq ?_
    rw [Real.rpow_neg hM.le]; field_simp
  have h3 : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have h4 : (n:ℝ)^(1/3:ℝ)/n = (n:ℝ)^(-(2/3:ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn0]; norm_num
  rw [fixedRisk_eq]
  refine (Information.fixedRisk_le hC).trans ((fixed_le hf.bdens hn hC s4).trans ?_)
  have h5 : (C.card:ℝ) ≤ S.card + 1 := by exact_mod_cast s5
  calc _ ≤ (W * M^(-(1/3:ℝ)) * (n:ℝ)^(1/3:ℝ) + (n:ℝ)^(1/3:ℝ)) * (2*M/n) := by gcongr; linarith
    _ = 2*M*(W*M^(-(1/3:ℝ)) + 1) * ((n:ℝ)^(1/3:ℝ)/n) := by ring
    _ = _ := by rw [h4]

/-- The best bins after the data are at least as good as the best ones before the data. -/
theorem after_le_before (h : BDens f M) (n : ℕ) : ∫ X, oracle f X ∂samples f n ≤ fixedRisk f n := by
  simp only [oracle_eq, samples_eq, fixedRisk_eq]
  exact TameRisk.Shape.oracle_le_fixed ⟨h.meas, h.nonneg, h.memLp, h.mass⟩ n

/-- The line with slope L on [0,1], constant outside. -/
def slant (L x : ℝ) : ℝ := 1 + L * (max 0 (min 1 x) - 1/2)

theorem slant_class (hp : 0 < p) (hM : 1 < M) (hv : 0 < v) : ∃ L, 0 < L ∧ RoughClass p M v (slant L) ∧
    Density (slant L) ∧ NotUniform (slant L) := by
  set L := min (min 1 (M-1)) (v^(1/p)) with hL
  have L0 : 0 < L := lt_min (lt_min one_pos (by linarith)) (by positivity)
  have L1 : L ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have L2 : L ≤ M-1 := (min_le_left _ _).trans (min_le_right _ _)
  have L3 : L^p ≤ v := by
    calc _ ≤ (v^(1/p))^p := by gcongr; exact min_le_right _ _
      _ = _ := by rw [← Real.rpow_mul hv.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hc : Continuous (slant L) := by unfold slant; fun_prop
  have hr (x : ℝ) : 0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have he : EqOn (slant L) (fun x => 1 + L*(x-1/2)) (Icc 0 1) := fun x hx => by
    simp only [slant]; rw [min_eq_right hx.2, max_eq_right hx.1]
  have hm : ∫ x in (0:ℝ)..1, slant L x = 1 := by
    rw [intervalIntegral.integral_congr (g := fun x => (1 - L/2) + L*x) fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx; beta_reduce; rw [he hx]; ring]
    rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_id]
    simp; ring
  have h0 (x) : 0 ≤ slant L x := by unfold slant; nlinarith [(hr x).1, (hr x).2]
  have hB : BDens (slant L) M := ⟨hc.measurable, h0, fun x => by unfold slant; nlinarith [(hr x).1, (hr x).2], hm⟩
  have hl (x y : ℝ) (hxy : x ≤ y) : |slant L y - slant L x| ≤ L*(y-x) := by
    have h1 : max 0 (min 1 x) ≤ max 0 (min 1 y) := by gcongr
    have h2 : max 0 (min 1 y) - max 0 (min 1 x) ≤ y - x := by
      rcases le_total 1 x with a | a <;> rcases le_total 1 y with b | b <;> rcases le_total 0 x with c | c <;>
        rcases le_total 0 y with d | d <;> simp [*] <;> linarith
    rw [show slant L y - slant L x = L*(max 0 (min 1 y) - max 0 (min 1 x)) by unfold slant; ring,
      abs_of_nonneg (mul_nonneg L0.le (by linarith))]
    gcongr
  have hd (x) (hx : x ∈ Ioo (0:ℝ) 1) : deriv (slant L) x = L := by
    have h1 : slant L =ᶠ[𝓝 x] fun x => 1 + L*(x-1/2) := (he.mono Ioo_subset_Icc_self).eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)
    rw [h1.deriv_eq]
    have := ((((hasDerivAt_id x).sub_const (1/2)).const_mul L).const_add 1).deriv
    simp
  refine ⟨L, L0, .of hB fun F hF => (roughLE_of_lip hB L0.le hp (fun x y _ hxy => hl x y hxy) F hF).trans L3,
    ⟨fun x _ => h0 x, hm, ?_, ?_⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · have : LipschitzWith ⟨L, L0.le⟩ (slant L) := .of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq]
      change _ ≤ L * _
      rcases le_total x y with h | h
      · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]; exact hl x y h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hl y x h
    exact (this.lipschitzOnWith (s := uIcc (0:ℝ) 1)).absolutelyContinuousOnInterval
  · refine (intervalIntegrable_const (c := L^2)).congr_ae ?_
    rw [uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => by beta_reduce; rw [hd x hx]
  · rw [he ⟨zero_le_one, le_rfl⟩]
    intro h; norm_num at h; linarith

/-- **The best bins.** Let p ≥ 2/3, M > 1 and v > 0. On the class the worst mean loss of the best bins is of order n^(-2/3),
before the data and after the data. One density f of the class, the same for all n, has this order. -/
theorem best_class (hp : 2/3 ≤ p) (hM : 1 < M) (hv : 0 < v) : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
    (∀ n : ℕ, 1 ≤ n → ∀ f, RoughClass p M v f →
      ∫ X, oracle f X ∂samples f n ≤ fixedRisk f n ∧ fixedRisk f n ≤ A * (n:ℝ)^(-(2/3:ℝ))) ∧
    ∃ f, RoughClass p M v f ∧ ∀ᶠ n : ℕ in atTop, c * (n:ℝ)^(-(2/3:ℝ)) ≤ ∫ X, oracle f X ∂samples f n := by
  obtain ⟨A, hA, up⟩ := fixed_class hp (by linarith : 0 < M) hv
  obtain ⟨L, -, hf, hd, hu⟩ := slant_class (by linarith : 0 < p) hM hv
  have hJ : 0 < C * J (slant L) := mul_pos (by linarith [(constant.{0}).2.1]) (Information.J_pos hd.h1 hu)
  refine ⟨C * J (slant L) / 2, A, half_pos hJ, hA, fun n hn f hf => ⟨after_le_before hf.bdens n, up n hn f hf⟩, _, hf, ?_⟩
  filter_upwards [(oracle_loss hd).1.2.eventually (lt_mem_nhds (half_lt_self hJ)), eventually_ge_atTop 1] with n h hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm (∫ X, _ ∂_)]
  exact h.le

end Survey
