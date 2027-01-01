import RuleFails.Rough

/-! # Many short spikes near 0

Stage k = 0, 1, 2, ... has N = 2^((k+1)²) spikes in (2^(-k-1), 2^(-k)]. With d = 2^(-(k+1)(k+2)) they are at distance d from
each other and have width d³. So N d = 2^(-k-1). `comb` is 1 on all spikes and 0 elsewhere. Its roughness of order 2/3 is at
most the sum of 2 N d, which is 2. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey.Spikes
open OracleCount OracleCount.RuleFails OracleCount.RoughRisk

/-- The distance of two spikes of a stage. -/
def gap (k : ℕ) : ℝ := (1/2)^((k+1)*(k+2))
/-- The number of spikes of a stage. -/
def num (k : ℕ) : ℕ := 2^((k+1)^2)
/-- The left end of a spike. -/
def spot (k j : ℕ) : ℝ := (1/2)^(k+1) + j * gap k
def spike (k j : ℕ) : Set ℝ := Ioc (spot k j) (spot k j + gap k^3)
def all : Set ℝ := ⋃ k, ⋃ j ∈ Finset.range (num k), spike k j
/-- 1 on the spikes and 0 elsewhere. -/
def comb : ℝ → ℝ := all.indicator 1

variable {k j k' j' K : ℕ} {x : ℝ} {F : Finset (ℝ × ℝ)}

theorem gap_pos (k : ℕ) : 0 < gap k := by unfold gap; positivity
theorem gap_le (k : ℕ) : gap k ≤ 1/4 := by
  calc gap k ≤ (1/2)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    _ = _ := by norm_num

theorem num_gap (k : ℕ) : num k * gap k = (1/2)^(k+1) := by
  rw [num, gap, show (k+1)*(k+2) = (k+1)^2 + (k+1) by ring, pow_add, ← mul_assoc]
  push_cast
  rw [← mul_pow]; norm_num

theorem cube_le (k : ℕ) : 2 * gap k^3 ≤ gap k := by
  have h1 := gap_pos k
  have h2 := gap_le k
  have : gap k^2 ≤ 1/2 := by nlinarith
  nlinarith

theorem spot_end (hj : j < num k) : spot k j + gap k ≤ (1/2)^k := by
  have h1 : ((j:ℝ)+1) * gap k ≤ num k * gap k := by
    have := gap_pos k
    gcongr; exact_mod_cast hj
  rw [num_gap] at h1
  calc _ = (1/2)^(k+1) + ((j:ℝ)+1) * gap k := by rw [spot]; ring
    _ ≤ (1/2)^(k+1) + (1/2)^(k+1) := by gcongr
    _ = _ := by rw [pow_succ]; ring

theorem spot_low (k j : ℕ) : (1/2)^(k+1) ≤ spot k j := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (gap_pos k).le)

/-- **The cells of width d at the spikes are disjoint**, for all stages together. -/
theorem cell_unique (hj : j < num k) (hj' : j' < num k') (h : x ∈ Ioc (spot k j) (spot k j + gap k))
    (h' : x ∈ Ioc (spot k' j') (spot k' j' + gap k')) : k = k' ∧ j = j' := by
  have lt {k j k' j' : ℕ} (hj' : j' < num k') (h : x ∈ Ioc (spot k j) (spot k j + gap k))
      (h' : x ∈ Ioc (spot k' j') (spot k' j' + gap k')) : k' ≤ k := by
    by_contra! hk
    have h1 : (1/2:ℝ)^k' ≤ (1/2)^(k+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith [h.1, spot_low k j, h'.2, spot_end hj']
  obtain rfl : k = k' := le_antisymm (lt hj h' h) (lt hj' h h')
  have h1 := h.1.trans_le h'.2
  have h2 := h'.1.trans_le h.2
  have hg := gap_pos k
  have h3 : (j:ℝ) < j'+1 := by rw [spot, spot] at h1; exact lt_of_mul_lt_mul_right (by linarith) hg.le
  have h4 : (j':ℝ) < j+1 := by rw [spot, spot] at h2; exact lt_of_mul_lt_mul_right (by linarith) hg.le
  have h5 : j < j'+1 := by exact_mod_cast h3
  have h6 : j' < j+1 := by exact_mod_cast h4
  exact ⟨rfl, by omega⟩

theorem spike_cell (h : x ∈ spike k j) : x ∈ Ioc (spot k j) (spot k j + gap k) :=
  ⟨h.1, h.2.trans (by linarith [cube_le k, pow_pos (gap_pos k) 3])⟩

theorem comb_spike (hj : j < num k) (h : x ∈ spike k j) : comb x = 1 :=
  indicator_of_mem (mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, h⟩⟩) _

/-- A cell has no spike except at its left end. -/
theorem comb_cell (hj : j < num k) (h : x ∈ Ioc (spot k j) (spot k j + gap k)) (hx : x ∉ spike k j) : comb x = 0 := by
  refine indicator_of_notMem (fun h' => hx ?_) _
  obtain ⟨k', h'⟩ := mem_iUnion.mp h'
  obtain ⟨j', hj', h'⟩ := mem_iUnion₂.mp h'
  obtain ⟨rfl, rfl⟩ := cell_unique hj (Finset.mem_range.mp hj') h (spike_cell h')
  exact h'

theorem comb_meas : Measurable comb := measurable_one.indicator
  (.iUnion fun _ => Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc)

theorem comb_mem (x : ℝ) : 0 ≤ comb x ∧ comb x ≤ 1 :=
  ⟨indicator_nonneg (fun _ _ => zero_le_one) _, indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) _⟩

theorem comb_bdd : Bdd comb := ⟨comb_meas, 1, fun x => abs_le.mpr ⟨by linarith [(comb_mem x).1], (comb_mem x).2⟩⟩

/-! ### One spike -/

theorem ind_bdd (a b : ℝ) : Bdd ((Ioc a b).indicator 1) := ⟨measurable_one.indicator measurableSet_Ioc, 1, fun x => by
  by_cases h : x ∈ Ioc a b <;> simp [h]⟩

/-- **One spike** of width w has roughness at most 2 w^(1/3): only intervals with one of its ends inside count. -/
theorem rough_ind {a b : ℝ} (hab : a ≤ b) (hF : Family F) : rough ((Ioc a b).indicator 1) F ≤ 2 * (b-a)^(1/3:ℝ) := by
  have hw := sub_nonneg.mpr hab
  have one (y : ℝ) : ∑ I ∈ F, (if y ∈ Ioo I.1 I.2 then (1:ℝ) else 0) ≤ 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (F.filter fun I => y ∈ Ioo I.1 I.2).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro I hI J hJ
      rw [Finset.mem_filter] at hI hJ
      exact hF.disj.elim_set hI.1 hJ.1 y (Ioo_subset_Ioc_self hI.2) (Ioo_subset_Ioc_self hJ.2)
    exact_mod_cast this
  have key (I) (hI : I ∈ F) : SharpRisk.bias ((Ioc a b).indicator 1) I.1 I.2 ^ (1/3:ℝ) ≤
      (b-a)^(1/3:ℝ) * ((if a ∈ Ioo I.1 I.2 then (1:ℝ) else 0) + if b ∈ Ioo I.1 I.2 then 1 else 0) := by
    have hl := (hF.sub I hI).2.1
    have b0 := SharpRisk.bias_nonneg (f := (Ioc a b).indicator 1) hl.le
    have le (c : ℝ) := (ind_bdd a b).bias_le hl c
    by_cases h : a ∈ Ioo I.1 I.2 ∨ b ∈ Ioo I.1 I.2
    · have h1 : SharpRisk.bias ((Ioc a b).indicator 1) I.1 I.2 ≤ b - a := by
        refine (le 0).trans ?_
        rw [intervalIntegral.integral_of_le hl.le]
        have e (x : ℝ) : ((Ioc a b).indicator (1:ℝ → ℝ) x - 0)^2 = (Ioc a b).indicator 1 x := by
          by_cases hx : x ∈ Ioc a b <;> simp [hx]
        simp only [e]
        rw [integral_indicator_one measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc]
        calc _ ≤ volume.real (Ioc a b) := measureReal_mono inter_subset_left (by simp)
          _ = _ := Real.volume_real_Ioc_of_le hab
      refine (Real.rpow_le_rpow b0 h1 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) ?_)
      rcases h with h | h <;> rw [ite_eq_left h] <;> split_ifs <;> norm_num
    · have h2 : ∃ c : ℝ, ∀ x ∈ Ioc I.1 I.2, (Ioc a b).indicator (1:ℝ → ℝ) x = c := by
        simp only [mem_Ioo, not_or, not_and, not_lt] at h
        by_cases h3 : a ≤ I.1 ∧ I.2 ≤ b
        · exact ⟨1, fun x hx => indicator_of_mem (show x ∈ Ioc a b from ⟨h3.1.trans_lt hx.1, hx.2.trans h3.2⟩) _⟩
        · refine ⟨0, fun x hx => indicator_of_notMem (fun hx2 : x ∈ Ioc a b => h3 ⟨?_, ?_⟩) _⟩
          · by_contra! h4; linarith [h.1 h4, hx.2, hx2.1]
          · by_contra! h4
            rcases lt_or_ge I.1 b with h5 | h5
            · linarith [h.2 h5]
            · linarith [hx.1, hx2.2]
      obtain ⟨c, hc⟩ := h2
      have h3 := le c
      rw [intervalIntegral.integral_of_le hl.le, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc fun x hx => by
        beta_reduce; rw [hc x hx]; simp] at h3
      rw [integral_zero] at h3
      rw [le_antisymm h3 b0, Real.zero_rpow (by norm_num)]
      positivity
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  nlinarith [one a, one b, Real.rpow_nonneg hw (1/3)]

/-- Sums of bounded functions. -/
theorem sum_rough {ι : Type} (T : Finset ι) (u : ι → ℝ → ℝ) (hu : ∀ i, Bdd (u i)) (hF : Family F) :
    Bdd (fun x => ∑ i ∈ T, u i x) ∧ rough (fun x => ∑ i ∈ T, u i x) F ≤ ∑ i ∈ T, rough (u i) F := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have := rough_near (bdd_const 0) hF (b := 0) (c := 0) (by simp)
    norm_num at this
    exact ⟨by simpa using bdd_const 0, by simpa using this⟩
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(hu i).add ih.1, (rough_add (hu i) ih.1 hF).trans (by gcongr; exact ih.2)⟩

/-! ### All spikes -/

/-- The first K stages. -/
def part (K : ℕ) (x : ℝ) : ℝ := ∑ i ∈ (Finset.range K).sigma fun k => Finset.range (num k), (spike i.1 i.2).indicator 1 x

theorem part_rough (K : ℕ) (hF : Family F) : Bdd (part K) ∧ rough (part K) F ≤ 2 := by
  obtain ⟨h1, h2⟩ := sum_rough ((Finset.range K).sigma fun k => Finset.range (num k))
    (fun i => (spike i.1 i.2).indicator 1) (fun i => ind_bdd _ _) hF
  refine ⟨h1, h2.trans ?_⟩
  have h3 (k j : ℕ) : rough ((spike k j).indicator 1) F ≤ 2 * gap k := by
    have hg := gap_pos k
    refine (rough_ind (le_add_of_nonneg_right (by positivity)) hF).trans_eq ?_
    rw [add_sub_cancel_left, ← Real.rpow_natCast_mul hg.le]; norm_num
  calc _ ≤ ∑ i ∈ (Finset.range K).sigma fun k => Finset.range (num k), 2 * gap i.1 := Finset.sum_le_sum fun i _ => h3 _ _
    _ = ∑ k ∈ Finset.range K, (1/2:ℝ)^k := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun k _ => ?_
        change ∑ _j ∈ Finset.range (num k), 2 * gap k = _
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm, num_gap, pow_succ]; ring
    _ ≤ _ := sum_geometric_two_le K

theorem part_eq (hj : j < num k) (h : x ∈ spike k j) : part K x = if k < K then 1 else 0 := by
  have h0 (i : (_ : ℕ) × ℕ) (hi : i ∈ (Finset.range K).sigma fun k => Finset.range (num k)) (hne : i ≠ ⟨k, j⟩) :
      (spike i.1 i.2).indicator (1:ℝ → ℝ) x = 0 := by
    refine indicator_of_notMem (fun h' => hne ?_) _
    obtain ⟨a, b⟩ := i
    obtain ⟨rfl, rfl⟩ := cell_unique (Finset.mem_range.mp (Finset.mem_sigma.mp hi).2) hj (spike_cell h') (spike_cell h)
    rfl
  split_ifs with hk
  · rw [part, Finset.sum_eq_single_of_mem ⟨k, j⟩ (by simp [hk, hj]) h0]
    exact indicator_of_mem h _
  · exact Finset.sum_eq_zero fun i hi => h0 i hi fun e => hk (by rw [e] at hi; simpa using (Finset.mem_sigma.mp hi).1)

theorem part_out (h : x ∉ all) : part K x = 0 := Finset.sum_eq_zero fun i hi => indicator_of_notMem (fun h' => h
  (mem_iUnion.mpr ⟨i.1, mem_iUnion₂.mpr ⟨i.2, (Finset.mem_sigma.mp hi).2, h'⟩⟩)) _

/-- The other stages. -/
theorem rest (x : ℝ) : (∀ K, |comb x - part K x| ≤ 1) ∧ ∀ᶠ K in atTop, comb x - part K x = 0 := by
  by_cases h : x ∈ all
  · obtain ⟨k, h⟩ := mem_iUnion.mp h
    obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp h
    have hj := Finset.mem_range.mp hj
    refine ⟨fun K => ?_, (eventually_gt_atTop k).mono fun K hK => ?_⟩
    · rw [comb_spike hj h, part_eq hj h]; split_ifs <;> norm_num
    · rw [comb_spike hj h, part_eq hj h, ite_eq_left hK, sub_self]
  · have h1 : comb x = 0 := indicator_of_notMem h _
    exact ⟨fun K => by rw [h1, part_out h]; norm_num, .of_forall fun K => by rw [h1, part_out h, sub_zero]⟩

/-- **The roughness of all spikes** is at most 2. -/
theorem comb_rough (hF : Family F) : rough comb F ≤ 2 := by
  have hb (K) : Bdd fun x => comb x - part K x := comb_bdd.sub (part_rough K hF).1
  have h1 : Tendsto (fun K => ∫ x in (0:ℝ)..1, (comb x - part K x)^2) atTop (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := 0) (b := 1)
      (F := fun K x => (comb x - part K x)^2) (f := fun _ => 0) (l := atTop) (fun _ => (1:ℝ))
      (.of_forall fun K => (hb K).sq.1.aestronglyMeasurable)
      (.of_forall fun K => ae_of_all _ fun x _ => by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]; exact (rest x).1 K)
      (by simp) (ae_of_all _ fun x _ => tendsto_const_nhds.congr' ((rest x).2.mono fun K h => by beta_reduce; rw [h]; simp))
    simpa using this
  have h2 : Tendsto (fun K => 2 + F.card * (∫ x in (0:ℝ)..1, (comb x - part K x)^2)^(1/3:ℝ)) atTop (𝓝 2) := by
    have := ((h1.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/3))).const_mul (F.card:ℝ)).const_add 2
    rwa [Real.zero_rpow (by norm_num), mul_zero, add_zero] at this
  refine ge_of_tendsto' h2 fun K => ?_
  have h3 := rough_add (part_rough K hF).1 (hb K) hF
  simp only [add_sub_cancel] at h3
  refine h3.trans (add_le_add (part_rough K hF).2 ?_)
  rw [rough, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun I hI => ?_
  obtain ⟨i0, i1, i2⟩ := hF.sub I hI
  refine Real.rpow_le_rpow (SharpRisk.bias_nonneg i1.le) (((hb K).bias_le i1 0).trans ?_) (by norm_num)
  simp only [sub_zero]
  exact intervalIntegral.integral_mono_interval i0 i1.le i2 (ae_of_all _ fun _ => sq_nonneg _) ((hb K).sq.ii _ _)

end Survey.Spikes
