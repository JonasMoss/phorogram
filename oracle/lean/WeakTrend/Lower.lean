module

public import WeakTrend.Sample
public import WeakTrend.NearPairs
public import Count.Knots
import Mathlib.Tactic

/-! # A good partition has all its cuts near zero

If a partition does no worse than one bin, then at every cut the two distribution functions differ
by at most |b|. So all cuts are in cells near zero (`Near`), and the bias of the bins is at least
that of the gaps between these cells. -/

open MeasureTheory Set Finset OracleCount.GeneralPilot
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {n i j K : ℕ} {b x δ : ℝ} {X : Fin n → ℝ} {l : List ℕ} {B : Bins}

/-- The count error at a cut is at most the root of the loss. -/
theorem knot_sq_cont {f : ℝ → ℝ} (hf : Continuous f) (hB : FreePartition B)
    (hX : ∀ r, X r ∈ Set.Ioo (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hk : ∀ e ∈ B, e.1 < x → e.2 ≤ x) :
    (leftCDF X x - ∫ z in (0:ℝ)..x, f z)^2 ≤ histLoss f X B := by
  have hi : IntervalIntegrable (histogram X B) volume 0 1 := hB.histogram_integrable X
  have hs0 : IntervalIntegrable (fun z => (histogram X B z - f z)^2) volume 0 1 :=
    (hB.integrate X (fun c z => (c - f z)^2) (by
      intro c; fun_prop)).1
  have hsub : uIcc 0 x ⊆ uIcc (0:ℝ) 1 := by
    rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc le_rfl hx.2
  have hs := hs0.mono_set hsub
  have hg : IntervalIntegrable (fun z => histogram X B z - f z) volume 0 x :=
    (hi.mono_set hsub).sub (hf.intervalIntegrable _ _)
  set I := ∫ z in (0:ℝ)..x, (histogram X B z - f z)
  have h1 : I = leftCDF X x - ∫ z in (0:ℝ)..x, f z := by
    simp only [I]
    rw [intervalIntegral.integral_sub (hi.mono_set hsub) (hf.intervalIntegrable _ _),
      hB.at_knot (fun r => (hX r).1.le) hx hk]
  have h2 : ∫ z in (0:ℝ)..x, (2*I*(histogram X B z - f z) - I^2) ≤
      ∫ z in (0:ℝ)..x, (histogram X B z - f z)^2 :=
    intervalIntegral.integral_mono_on hx.1 ((hg.const_mul _).sub intervalIntegrable_const) hs
      fun z _ => by nlinarith [sq_nonneg (histogram X B z - f z - I)]
  rw [intervalIntegral.integral_sub (hg.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  have h3 : ∫ z in (0:ℝ)..x, (histogram X B z - f z)^2 ≤ histLoss f X B :=
    intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (ae_of_all _ fun z => sq_nonneg _) hs0
  rw [← h1]
  change 2*I*I - x*I^2 ≤ _ at h2
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg I)]

theorem knot_sq (hB : FreePartition B) (hX : ∀ r, X r ∈ Set.Ioo (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hk : ∀ e ∈ B, e.1 < x → e.2 ≤ x) :
    (leftCDF X x - wcdf b x)^2 ≤ histLoss (wline b) X B := by
  have h := knot_sq_cont (wline_cont b) hB hX hx hk
  rwa [wline_int, wcdf_zero, sub_zero] at h

/-- A cut with a small error is in a cell near zero. -/
theorem cut_near (hb : |b| < 2) (hn : 0 < n) (hX : ∀ r, X r ∈ Set.Ioo (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (h : |leftCDF X x - wcdf b x| ≤ δ) (hK : n*δ + 1 ≤ K)
    (hj : 0 < j) (hjn : j ≤ n) (h1 : ((j-1:ℕ):ℝ) ≤ n * wcdf b x) (h2 : n * wcdf b x ≤ j) :
    Near K j (lst b hn X) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have e1 : ((j-1:ℕ):ℝ) = j - 1 := by rw [Nat.cast_sub hj]; simp
  have a1 : tk b n (j-1) ≤ x := not_lt.mp fun h' => ((lt_tk hb hn (by omega) hx).mp h').not_ge h1
  have a2 : x ≤ tk b n j := by
    rw [← (wcdf_strict hb).le_iff_le hx (tk_mem hn hjn), tk_eq hn hjn, le_div_iff₀ hn0]
    linarith
  have b1 := leftCDF_mono (X := X) a1
  have b2 := leftCDF_mono (X := X) a2
  have c1 := ht_eq hb hn (show j-1 ≤ n by omega) hX
  have c2 := ht_eq hb hn hjn hX
  rw [tk_eq hn (by omega), mul_sub, mul_div_cancel₀ _ hn0.ne'] at c1
  rw [tk_eq hn hjn, mul_sub, mul_div_cancel₀ _ hn0.ne'] at c2
  obtain ⟨d1, d2⟩ := abs_le.mp h
  have f1 := mul_le_mul_of_nonneg_left b1 hn0.le
  have f2 := mul_le_mul_of_nonneg_left b2 hn0.le
  have g1 := mul_le_mul_of_nonneg_left d1 hn0.le
  have g2 := mul_le_mul_of_nonneg_left d2 hn0.le
  constructor
  · have : (ht (j-1) (lst b hn X) : ℝ) ≤ (K:ℝ) := by rw [c1]; linarith
    exact_mod_cast this
  · have : -(K:ℝ) ≤ (ht j (lst b hn X) : ℝ) := by rw [c2]; linarith
    exact_mod_cast this

/-- The pairs of numbers in one interval. -/
theorem block_pairs (n : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
    6 * ∑ p ∈ (cellPairs n).filter (fun p => a ≤ (p.2:ℝ) - 1 ∧ (p.1:ℝ) ≤ c), ((p.1:ℝ) - p.2) ≤
      (c-a)^3 := by
  have hc : 0 ≤ c := ha.trans hac
  by_cases h : ⌈a⌉₊ ≤ ⌊c⌋₊
  · obtain ⟨L, hL⟩ := Nat.exists_eq_add_of_le h
    have h1 : (L:ℝ) ≤ c - a := by
      have e1 := Nat.floor_le hc
      have e2 := Nat.le_ceil a
      rw [hL] at e1; push_cast at e1; linarith
    have h2 := gap_pairs ⌈a⌉₊ L
    rw [sum_sigma'] at h2
    refine le_trans (b := (L:ℝ)^3 - L) ?_ ?_
    · rw [← h2]
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) ?_)
        (by norm_num)
      · obtain ⟨p1, p2, p3⟩ := mem_filter.mp hp
        have p4 := mem_cellPairs.mp p1
        have q1 : p.1 ≤ ⌊c⌋₊ := Nat.le_floor p3
        have q2 : ⌈a⌉₊ ≤ p.2 - 1 := Nat.ceil_le.mpr (by
          rw [Nat.cast_sub (by omega)]; simpa using p2)
        simp only [mem_sigma, Finset.mem_Ioc, Finset.mem_Ioo]; omega
      · intro p hp _
        simp only [mem_sigma, Finset.mem_Ioc, Finset.mem_Ioo] at hp
        have : (p.2:ℝ) < p.1 := by exact_mod_cast hp.2.2
        linarith
    · have := pow_le_pow_left₀ (Nat.cast_nonneg L) h1 3
      have := Nat.cast_nonneg (α := ℝ) L
      linarith
  · rw [sum_eq_zero, mul_zero]
    · exact pow_nonneg (sub_nonneg.mpr hac) 3
    · intro p hp
      obtain ⟨p1, p2, p3⟩ := mem_filter.mp hp
      have p4 := mem_cellPairs.mp p1
      have q1 : p.1 ≤ ⌊c⌋₊ := Nat.le_floor p3
      have q2 : ⌈a⌉₊ ≤ p.2 - 1 := Nat.ceil_le.mpr (by
        rw [Nat.cast_sub (by omega)]; simpa using p2)
      omega

theorem nearGaps_le (n K : ℕ) (l : List ℕ) : nearGaps n K l ≤ (n:ℝ)^3 := by
  have h := block_pairs n (a := 0) (c := n) le_rfl (Nat.cast_nonneg n)
  rw [sub_zero, filter_true_of_mem fun p hp => ?_] at h
  · refine le_trans ?_ h
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by norm_num)
    have : (p.2:ℝ) < p.1 := by exact_mod_cast (mem_cellPairs.mp hp).2.1
    exact mul_le_of_le_one_right (by linarith) (ind_le_one _)
  · have := mem_cellPairs.mp hp
    have h1 : (1:ℝ) ≤ p.2 := by exact_mod_cast this.1
    exact ⟨by linarith, by exact_mod_cast this.2.2⟩

/-- The cubes of the bins are at least the gaps between the cells near zero, if the error at each cut
is at most δ. -/
theorem bins_ge (hb : |b| < 2) (hn : 0 < n) (hX : ∀ r, X r ∈ Set.Ioo (0:ℝ) 1)
    (proper : ∀ e ∈ B, 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1)
    (covers : ∀ t ∈ Set.Ico (0:ℝ) 1, ∃ e ∈ B, t ∈ Set.Ico e.1 e.2) (hK : n*δ + 1 ≤ K)
    (hδ : ∀ e ∈ B, |leftCDF X e.2 - wcdf b e.2| ≤ δ) :
    nearGaps n K (lst b hn X) ≤ ∑ e ∈ B, (n * wcdf b e.2 - n * wcdf b e.1)^3 := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hmem (e) (he : e ∈ B) : e.1 ∈ Set.Icc (0:ℝ) 1 ∧ e.2 ∈ Set.Icc (0:ℝ) 1 := by
    have := proper e he
    exact ⟨⟨this.1, by linarith⟩, ⟨by linarith, this.2.2⟩⟩
  have hmono (e) (he : e ∈ B) : n * wcdf b e.1 < n * wcdf b e.2 :=
    mul_lt_mul_of_pos_left (wcdf_strict hb (hmem e he).1 (hmem e he).2 (proper e he).2.1) hn0
  have hpos (e) (he : e ∈ B) : 0 ≤ n * wcdf b e.1 := by
    have := (wcdf_strict hb).monotoneOn ⟨le_rfl, zero_le_one⟩ (hmem e he).1 (hmem e he).1.1
    rw [wcdf_zero] at this; positivity
  have key : ∀ p ∈ cellPairs n,
      ((p.1:ℝ) - p.2) * ind (∀ j, p.2 ≤ j → j ≤ p.1 → ¬ Near K j (lst b hn X)) ≤
      ∑ e ∈ B, if n * wcdf b e.1 ≤ (p.2:ℝ) - 1 ∧ (p.1:ℝ) ≤ n * wcdf b e.2 then ((p.1:ℝ) - p.2) else 0 := by
    intro p hp
    have hp := mem_cellPairs.mp hp
    have hlt : (p.2:ℝ) < p.1 := by exact_mod_cast hp.2.1
    have hnn : ∀ e ∈ B, (0:ℝ) ≤ if n * wcdf b e.1 ≤ (p.2:ℝ) - 1 ∧ (p.1:ℝ) ≤ n * wcdf b e.2
        then ((p.1:ℝ) - p.2) else 0 := fun e _ => by split_ifs <;> linarith
    by_cases h : ∀ j, p.2 ≤ j → j ≤ p.1 → ¬ Near K j (lst b hn X)
    swap
    · rw [ind_false h, mul_zero]; exact sum_nonneg hnn
    rw [ind_true h, mul_one]
    have hk1 : ((p.2-1:ℕ):ℝ) = p.2 - 1 := by rw [Nat.cast_sub hp.1]; simp
    have hx0 := tk_mem (b := b) hn (show p.2-1 ≤ n by omega)
    have hx1 : tk b n (p.2-1) < 1 := by
      rw [← tk_one hb hn]; exact tk_lt hb hn le_rfl (by omega)
    obtain ⟨d, hd, hd1, hd2⟩ := covers _ ⟨hx0.1, hx1⟩
    have e1 : n * wcdf b d.1 ≤ (p.2:ℝ) - 1 := by
      have h3 := (wcdf_strict hb).monotoneOn (hmem d hd).1 hx0 hd1
      rw [tk_eq hn (by omega), le_div_iff₀ hn0, hk1] at h3; linarith
    have e2 : (p.2:ℝ) - 1 < n * wcdf b d.2 := by
      have h3 := wcdf_strict hb hx0 (hmem d hd).2 hd2
      rw [tk_eq hn (by omega), div_lt_iff₀ hn0, hk1] at h3; linarith
    have e3 : (p.1:ℝ) ≤ n * wcdf b d.2 := by
      by_contra h4
      push Not at h4
      set y := n * wcdf b d.2
      have hy0 : 0 ≤ y := (hpos d hd).trans (hmono d hd).le
      have j1 : p.2 ≤ ⌈y⌉₊ := by
        have : p.2 - 1 < ⌈y⌉₊ := Nat.lt_ceil.mpr (by rw [hk1]; exact e2)
        omega
      have j2 : ⌈y⌉₊ ≤ p.1 := Nat.ceil_le.mpr h4.le
      refine h _ j1 j2 (cut_near hb hn hX (hmem d hd).2 (hδ d hd) hK (by omega) (by omega) ?_
        (Nat.le_ceil y))
      have h6 := Nat.ceil_lt_add_one hy0
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    refine le_trans (le_of_eq ?_) (single_le_sum hnn hd)
    rw [ite_eq_left ⟨e1, e3⟩]
  calc nearGaps n K (lst b hn X) ≤ 6 * ∑ p ∈ cellPairs n, ∑ e ∈ B,
        if n * wcdf b e.1 ≤ (p.2:ℝ) - 1 ∧ (p.1:ℝ) ≤ n * wcdf b e.2 then ((p.1:ℝ) - p.2) else 0 :=
        mul_le_mul_of_nonneg_left (sum_le_sum key) (by norm_num)
    _ = ∑ e ∈ B, 6 * ∑ p ∈ (cellPairs n).filter fun p =>
        n * wcdf b e.1 ≤ (p.2:ℝ) - 1 ∧ (p.1:ℝ) ≤ n * wcdf b e.2, ((p.1:ℝ) - p.2) := by
        rw [sum_comm, mul_sum]; simp only [sum_filter]
    _ ≤ _ := sum_le_sum fun e he => block_pairs n (hpos e he) (hmono e he).le

/-- **The oracle does no better than the gaps between the cells near zero.** -/
theorem oracle_lower (hb : |b| < 2) (hn : 0 < n) (hX : ∀ r, X r ∈ Set.Ioo (0:ℝ) 1)
    (hK : n*|b| + 1 ≤ K) :
    b^2/12 * (1/((1+|b|/2)^3 * (n:ℝ)^3)) * nearGaps n K (lst b hn X) ≤ oracleLoss (wline b) X := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 1 ≤ 1+|b|/2 := by linarith [abs_nonneg b]
  have hc3 : 1 ≤ (1+|b|/2)^3 := one_le_pow₀ hc
  have : Nonempty {C : Bins // FreePartition C} := ⟨⟨_, (unit_partition (G := 1) one_pos).free⟩⟩
  refine le_ciInf fun ⟨B, hB⟩ => ?_
  simp only
  by_cases hL : histLoss (wline b) X B ≤ b^2/12
  · have hδ : ∀ d ∈ B, |leftCDF X d.2 - wcdf b d.2| ≤ |b| := fun d hd => by
      have p := hB.proper d hd
      refine sq_le_sq.mp ((knot_sq hB hX ⟨by linarith, p.2.2⟩ fun e he h5 => ?_).trans
        (hL.trans (by linarith [sq_nonneg b])))
      rcases hB.sep e he d hd with h6 | h6 | h6
      · rw [h6]
      · exact h6.trans p.2.1.le
      · exact absurd h5 (not_lt.mpr h6)
    have h1 := bins_ge hb hn hX hB.proper hB.covers hK hδ
    rw [hB.histLoss_cont X (wline_cont b), lossOf]
    calc _ ≤ b^2/12 * (1/((1+|b|/2)^3 * (n:ℝ)^3)) *
          ∑ e ∈ B, (n * wcdf b e.2 - n * wcdf b e.1)^3 := by gcongr
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun e he => ?_
        obtain ⟨p1, p2, p3⟩ := hB.proper e he
        have m1 : e.1 ∈ Set.Icc (0:ℝ) 1 := ⟨p1, by linarith⟩
        have m2 : e.2 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, p3⟩
        have h2 := wcdf_le (b := b) m1 m2 p2.le
        have h3 := (wcdf_strict hb).monotoneOn m1 m2 p2.le
        have h4 : (n * wcdf b e.2 - n * wcdf b e.1)^3 ≤ (n*((1+|b|/2)*(e.2-e.1)))^3 := by
          rw [← mul_sub]; gcongr
        have h5 : 0 < e.2 - e.1 := sub_pos.mpr p2
        rw [wbin p2]
        refine le_trans (mul_le_mul_of_nonneg_left h4 (by positivity)) ?_
        refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity))
        field_simp
  · refine le_trans ?_ (not_le.mp hL).le
    have h1 := nearGaps_le n K (lst b hn X)
    calc _ ≤ b^2/12 * (1/((1+|b|/2)^3 * (n:ℝ)^3)) * (n:ℝ)^3 := by gcongr
      _ = b^2/12 * (1/(1+|b|/2)^3) := by field_simp
      _ ≤ b^2/12 * 1 := by
        gcongr; exact (div_le_one (by positivity)).mpr hc3
      _ = _ := mul_one _

end OracleCount.WeakTrend
