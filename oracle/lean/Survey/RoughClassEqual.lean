import Survey.RoughClass
import RuleFails.Rough

/-! # Equal bins on a class of rough densities, from below

For m bins of width 1/m take a density that is 1 + a on the left half and 1 - a on the right half of about m^(1-p)
neighbouring bins, and 1 elsewhere. Its roughness of order p is at most 9 a^p, whatever m is. -/

open MeasureTheory Set Filter
noncomputable section
namespace Survey
open OracleCount OracleCount.RoughRisk OracleCount.JumpRisk OracleCount.LogNeeded

variable {p M v a : ℝ} {n m N : ℕ}

theorem power_split {l w : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (hl : 0 < l) (hw : 0 < w) : l^(1-p) ≤ l * w^(-p) + w^(1-p) := by
  rcases le_total w l with h | h
  · calc l^(1-p) = l * l^(-p) := by rw [sub_eq_add_neg, Real.rpow_add hl, Real.rpow_one]
      _ ≤ l * w^(-p) := by gcongr l * ?_; exact Real.rpow_le_rpow_of_nonpos hw h (by linarith)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · calc _ ≤ w^(1-p) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- **The roughness of a stretch** of N cells of width 1/m, next to 0. -/
theorem stretch_rough (h0 : 0 < p) (h1 : p ≤ 1) (hm : 0 < m) (ha : 0 ≤ a) :
    RoughLE (spikes m a (Finset.range N)) p (a^p * (4 * N * (m:ℝ)^(p-1) + 1)) := by
  intro F hF
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set e : ℝ := N/m with he
  let c (I : ℝ × ℝ) : ℝ := (if I.2 ≤ e then (I.2-I.1) * (m:ℝ)^p + LogNeeded.jumps m (Finset.range N) I * (m:ℝ)^(p-1) else 0) +
    if I.1 < e ∧ e < I.2 then 1 else 0
  have hc (I) (hI : I ∈ F) : (SharpRisk.bias (spikes m a (Finset.range N)) I.1 I.2 / (I.2-I.1))^(p/2) * (I.2-I.1)^(1-p) ≤
      a^p * c I := by
    obtain ⟨i0, i1, i2⟩ := hF.sub I hI
    have hl := sub_pos.mpr i1
    have hc0 : 0 ≤ c I := by
      refine add_nonneg ?_ (by split_ifs <;> norm_num)
      split_ifs
      · positivity
      · exact le_rfl
    have b0 := SharpRisk.bias_nonneg (f := spikes m a (Finset.range N)) i1.le
    have b1 := bias_jumps hm (RuleFails.spikes_through (S := Finset.range N) hm ha) i1
    rcases Nat.eq_zero_or_pos (LogNeeded.jumps m (Finset.range N) I) with hj | hj
    · rw [hj, Nat.cast_zero, mul_zero] at b1
      rw [le_antisymm b1 b0, zero_div, Real.zero_rpow (by positivity), zero_mul]; positivity
    have b2 := RuleFails.bias_near (RuleFails.spikes_bdd (S := Finset.range N) hm ha) i1 (spikes_near hm ha)
    have b3 : (SharpRisk.bias (spikes m a (Finset.range N)) I.1 I.2 / (I.2-I.1))^(p/2) ≤ a^p := by
      calc _ ≤ (a^2)^(p/2) := by
            gcongr; rwa [div_le_iff₀ hl]
        _ = a^p := by rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; congr 1; push_cast; ring
    have hi1 : I.1 < e := by
      by_contra! hcon
      refine absurd hj (not_lt.mpr (le_of_eq ?_))
      rw [LogNeeded.jumps]
      refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j _ => ite_eq_right fun hk2 => ?_
      have h3 : ((j:ℕ):ℝ) ≤ 2 := by exact_mod_cast (by omega : (j:ℕ) ≤ 2)
      have h4 : (k:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
      have h5 : jump m k j ≤ e := by rw [jump, he]; gcongr; linarith
      linarith [hk2.1]
    refine mul_le_mul b3 ?_ (by positivity) (by positivity)
    simp only [c]
    by_cases h2 : I.2 ≤ e
    · rw [ite_eq_left h2, ite_eq_right fun h => absurd h.2 (not_lt.mpr h2), add_zero]
      have h3 := power_split h0 h1 hl (show 0 < (1:ℝ)/m by positivity)
      have e1 : ((1:ℝ)/m)^(-p) = (m:ℝ)^p := by
        rw [one_div, Real.inv_rpow hm0.le, Real.rpow_neg hm0.le, inv_inv]
      have e2 : ((1:ℝ)/m)^(1-p) = (m:ℝ)^(p-1) := by
        rw [one_div, Real.inv_rpow hm0.le, ← Real.rpow_neg hm0.le]; congr 1; ring
      rw [e1, e2] at h3
      have h4 : (1:ℝ) ≤ LogNeeded.jumps m (Finset.range N) I := by exact_mod_cast hj
      have h5 := le_mul_of_one_le_left (show 0 ≤ (m:ℝ)^(p-1) by positivity) h4
      linarith
    · rw [ite_eq_right h2, ite_eq_left ⟨hi1, not_le.mp h2⟩, zero_add]
      exact Real.rpow_le_one hl.le (by linarith) (by linarith)
  refine (Finset.sum_le_sum hc).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [c]
  rw [Finset.sum_add_distrib]
  have s2 : ∑ I ∈ F, (if I.1 < e ∧ e < I.2 then (1:ℝ) else 0) ≤ 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (F.filter fun I => I.1 < e ∧ e < I.2).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro I hI J hJ
      rw [Finset.mem_filter] at hI hJ
      exact hF.disj.elim_set hI.1 hJ.1 e ⟨hI.2.1, hI.2.2.le⟩ ⟨hJ.2.1, hJ.2.2.le⟩
    exact_mod_cast this
  have s1 : ∑ I ∈ F, (if I.2 ≤ e then (I.2-I.1) * (m:ℝ)^p + LogNeeded.jumps m (Finset.range N) I * (m:ℝ)^(p-1) else 0) ≤
      4 * N * (m:ℝ)^(p-1) := by
    rw [← Finset.sum_filter, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have hG : Family (F.filter fun I => I.2 ≤ e) :=
      ⟨fun I hI => hF.sub I (Finset.mem_filter.mp hI).1, hF.disj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩
    have l1 : ∑ I ∈ F.filter (fun I => I.2 ≤ e), (I.2-I.1) ≤ e := by
      have := hG.len_le (c := 0) (e := e) (fun I hI => ⟨(hG.sub I hI).1, (Finset.mem_filter.mp hI).2⟩) (by positivity)
      rwa [sub_zero] at this
    have l2 : (∑ I ∈ F.filter (fun I => I.2 ≤ e), (LogNeeded.jumps m (Finset.range N) I : ℝ)) ≤ 3 * N := by
      have := RuleFails.jumps_le m (Finset.range N) hG
      rw [Finset.card_range] at this
      exact_mod_cast this
    calc _ ≤ e * (m:ℝ)^p + 3 * N * (m:ℝ)^(p-1) := by gcongr
      _ = _ := by rw [he, Real.rpow_sub hm0, Real.rpow_one]; field_simp; ring
  linarith

/-- The bias of a cell of the stretch. -/
theorem stretch_bias (hm : 0 < m) (ha : 0 ≤ a) {j : ℕ} (hj : j < N) (hN : N ≤ m) :
    SharpRisk.bias (spikes m a (Finset.range N)) ((j:ℝ)/m) (((j:ℝ)+1)/m) = a^2/m := by
  have hl := PoleRisk.edge_lt hm j
  have hb := RuleFails.spikes_bdd (S := Finset.range N) hm ha
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hs := box_sub hm (hj.trans_le hN)
  have hjN := Finset.mem_range.mpr hj
  have hi : IntegrableOn (bump m j) (box m j) := (bump_int hm).mono_measure (Measure.restrict_mono hs le_rfl)
  have z : ∫ x in box m j, bump m j x = 0 := by
    rw [← bump_zero hm (hj.trans_le hN)]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hs fun x hx => bump_out hm hx.2).symm
  have hv : volume.real (box m j) = 1/m := box_vol hm
  have e1 : prim (spikes m a (Finset.range N)) (((j:ℝ)+1)/m) - prim (spikes m a (Finset.range N)) ((j:ℝ)/m) = 1/m := by
    have : prim (spikes m a (Finset.range N)) (((j:ℝ)+1)/m) - prim (spikes m a (Finset.range N)) ((j:ℝ)/m) =
      ∫ x in ((j:ℝ)/m)..(((j:ℝ)+1)/m), spikes m a (Finset.range N) x :=
      intervalIntegral.integral_interval_sub_left (hb.ii _ _) (hb.ii _ _)
    rw [this, intervalIntegral.integral_of_le hl.le]
    change ∫ x in box m j, _ = _
    rw [setIntegral_congr_fun (s := box m j) measurableSet_Ioc fun x hx => spikes_mem hm hjN hx,
      integral_add (integrableOn_const (by simp [box]) (by simp)) (hi.const_mul a), integral_const_mul, z]
    simp [hv]
  rw [SharpRisk.bias, e1, show (1:ℝ)/m/(((j:ℝ)+1)/m - (j:ℝ)/m) = 1 by
    rw [show ((j:ℝ)+1)/m - (j:ℝ)/m = 1/m by ring]; field_simp, intervalIntegral.integral_of_le hl.le]
  change ∫ x in box m j, _ = _
  rw [setIntegral_congr_fun (s := box m j) (g := fun _ => a^2) measurableSet_Ioc fun x hx => by
    beta_reduce
    rw [spikes_mem hm hjN hx, add_sub_cancel_left, mul_pow, bump_sq hm, indicator_of_mem hx]; simp]
  rw [setIntegral_const, hv, smul_eq_mul]; ring

/-- **A density for m equal bins.** -/
theorem stretch_class (h0 : 0 < p) (h1 : p ≤ 1) (hM : 1 < M) (hv : 0 < v) : ∃ a : ℝ, 0 < a ∧ ∀ m : ℕ, 1 ≤ m →
    ∃ f, RoughClass p M v f ∧ a^2 * (m:ℝ)^(-p) ≤ PoleRisk.evenBias f m := by
  set a := min (min 1 (M-1)) ((v/9)^(1/p)) with had
  have ha : 0 < a := lt_min (lt_min one_pos (by linarith)) (by positivity)
  have a1 : a ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have a2 : a ≤ M-1 := (min_le_left _ _).trans (min_le_right _ _)
  have a3 : a^p ≤ v/9 := by
    calc _ ≤ ((v/9)^(1/p))^p := by gcongr; exact min_le_right _ _
      _ = _ := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h0.ne', Real.rpow_one]
  refine ⟨a, ha, fun m hm => ?_⟩
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have y1 : 1 ≤ (m:ℝ)^(1-p) := Real.one_le_rpow hm1 (by linarith)
  have hN : ⌈(m:ℝ)^(1-p)⌉₊ ≤ m := Nat.ceil_le.mpr (by
    simpa using Real.rpow_le_rpow_of_exponent_le hm1 (show 1-p ≤ 1 by linarith))
  have hN2 : (⌈(m:ℝ)^(1-p)⌉₊:ℝ) ≤ 2*(m:ℝ)^(1-p) := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans y1)]
  set N := ⌈(m:ℝ)^(1-p)⌉₊
  have hb (x) := abs_le.mp (spikes_near (S := Finset.range N) hm ha.le x)
  refine ⟨spikes m a (Finset.range N), .of ⟨spikes_meas, fun x => by linarith [(hb x).1], fun x => by linarith [(hb x).2],
    spikes_mass hm fun k hk => (Finset.mem_range.mp hk).trans_le hN⟩ fun F hF => (stretch_rough h0 h1 hm ha.le F hF).trans ?_, ?_⟩
  · have e : (m:ℝ)^(1-p) * (m:ℝ)^(p-1) = 1 := by rw [← Real.rpow_add hm0]; simp
    calc _ ≤ v/9 * (4 * (2*(m:ℝ)^(1-p)) * (m:ℝ)^(p-1) + 1) := by gcongr
      _ = v/9 * (8 * ((m:ℝ)^(1-p) * (m:ℝ)^(p-1)) + 1) := by ring
      _ = v := by rw [e]; ring
  · calc a^2 * (m:ℝ)^(-p) = (m:ℝ)^(1-p) * (a^2/m) := by rw [Real.rpow_sub hm0, Real.rpow_neg hm0.le, Real.rpow_one]; field_simp
      _ ≤ N * (a^2/m) := by gcongr; exact Nat.le_ceil _
      _ = ∑ j ∈ Finset.range N, SharpRisk.bias (spikes m a (Finset.range N)) ((j:ℝ)/m) (((j:ℝ)+1)/m) := by
          rw [Finset.sum_congr rfl fun j hj => stretch_bias hm ha.le (Finset.mem_range.mp hj) hN]; simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun j _ _ =>
          SharpRisk.bias_nonneg (PoleRisk.edge_lt hm j).le

/-- **Equal bins with one width for the class.** Let 0 < p ≤ 1, M > 1 and v > 0. For every n ≥ 1 the best number m of equal
bins for the worst density with f ≤ M and V_p(f) ≤ v has a worst mean loss of order n^(-p/(p+1)). That is n^(-1/2) for p = 1
and n^(-2/5) for p = 2/3. -/
theorem equal_class (h0 : 0 < p) (h1 : p ≤ 1) (hM : 1 < M) (hv : 0 < v) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (∀ m : ℕ, 1 ≤ m → ∃ f, RoughClass p M v f ∧ c * (n:ℝ)^(-(p/(p+1))) ≤ ∫ X, squareLoss f n m X ∂samples f n) ∧
    ∃ m : ℕ, 1 ≤ m ∧ ∀ f, RoughClass p M v f → ∫ X, squareLoss f n m X ∂samples f n ≤ C * (n:ℝ)^(-(p/(p+1))) := by
  obtain ⟨C, hC, up⟩ := equal_class_upper (v := v) h0 (by linarith : p ≤ 2) (by linarith : 0 < M) hv
  obtain ⟨a, ha, lo⟩ := stretch_class h0 h1 hM hv
  refine ⟨min (a^2) (1/2), C, by positivity, hC, fun n hn => ⟨fun m hm => ?_, up n hn⟩⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set y := (n:ℝ)^(1/(p+1)) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hn1 (by positivity)
  set t := (n:ℝ)^(-(p/(p+1))) with ht
  have e1 : y^(-p) = t := by rw [hy, ← Real.rpow_mul hn0.le, ht]; congr 1; ring
  have e2 : y/n = t := by
    rw [hy, ht, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; field_simp; ring
  rcases le_or_gt (m:ℝ) y with h | h
  · obtain ⟨f, hf, hb⟩ := lo m hm
    refine ⟨f, hf, ?_⟩
    rw [equal_mean hf.bdens hn hm]
    have hS := bdens_sdens hf.bdens
    have hP : ∑ j ∈ Finset.range m, PoleRisk.mass f m j ^ 2 ≤ 1 := by
      rw [← PoleRisk.mass_sum hS hm]
      refine Finset.sum_le_sum fun j hj => ?_
      have h1 := PoleRisk.mass_nonneg hS hm j
      have h2 : PoleRisk.mass f m j ≤ 1 := by
        rw [← PoleRisk.mass_sum hS hm]; exact Finset.single_le_sum (fun i _ => PoleRisk.mass_nonneg hS hm i) hj
      nlinarith
    have h3 : 0 ≤ (m:ℝ)/n * (1 - ∑ j ∈ Finset.range m, PoleRisk.mass f m j ^ 2) := mul_nonneg (by positivity) (by linarith)
    calc _ ≤ a^2 * (m:ℝ)^(-p) := by
          refine mul_le_mul (min_le_left _ _) ?_ (by positivity) (by positivity)
          rw [← e1]; exact Real.rpow_le_rpow_of_nonpos hm0 h (by linarith)
      _ ≤ _ := by linarith
  · have hone : RoughClass p M v fun _ => 1 := by
      refine .of ⟨measurable_const, fun _ => zero_le_one, fun _ => hM.le, by simp⟩ fun F hF => ?_
      refine (Finset.sum_eq_zero fun I hI => ?_).trans_le hv.le
      have hl := (hF.sub I hI).2.1
      have b := RuleFails.bias_near (RuleFails.bdd_const 1) hl (b := 0) (c := 1) (by simp)
      rw [le_antisymm (by simpa using b) (SharpRisk.bias_nonneg (f := fun _ => 1) hl.le), zero_div,
        Real.zero_rpow (by positivity), zero_mul]
    refine ⟨_, hone, ?_⟩
    rw [equal_mean hone.bdens hn hm]
    have hm2 : (2:ℝ) ≤ m := by
      have : 1 < m := by exact_mod_cast hy1.trans_lt h
      exact_mod_cast this
    have hP : ∑ j ∈ Finset.range m, PoleRisk.mass (fun _ => 1) m j ^ 2 = 1/m := by
      have e (j : ℕ) : PoleRisk.mass (fun _ => 1) m j = 1/m := by simp [PoleRisk.mass, prim]; ring
      simp only [e]; simp; field_simp
    rw [hP]
    have h4 := PoleRisk.evenBias_nonneg (fun _ => 1) m
    have h5 : (1:ℝ)/m ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hm2
    calc _ ≤ 1/2 * (y/n) := by rw [e2]; gcongr; exact min_le_right _ _
      _ ≤ (m:ℝ)/n * (1/2) := by rw [mul_comm]; gcongr
      _ ≤ (m:ℝ)/n * (1 - 1/m) := by gcongr; linarith
      _ ≤ _ := by linarith

end Survey
