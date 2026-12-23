module

public import LineThreshold.TailKnots
public import LineThreshold.Unit
public import LineUpper.Mean

/-! # Few bins outside the window

All bins here have fixed knots, except for the last knot, which lies beyond all observations. The
mean loss of a fixed bin is at most the squared oscillation of p times the length, plus the mass
over n times the length, up to constants. `right_end`, `left_end`: about n^{1/3} bins in a monotone
tail beyond r, with loss at most A r^{-1/4} n^{-2/3} + A/n in mean. `front_end`: short bins of equal
length on a short interval. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineThreshold
open LineRisk HalfRisk SharpRisk
variable {p : ℝ → ℝ} {n : ℕ} {D : Set ℝ}

/-! ### Fixed bins -/

/-- The mean squared error of the mass of a fixed interval. -/
theorem mass_mean (hp : SquareDensity p) (hn : 0 < n) {l r : ℝ} (hlr : l ≤ r) :
    Integrable (fun X => (sampleMass X l r - ∫ x in l..r, p x)^2) (sampleLaw n (tailLaw p)) ∧
    ∫ X, (sampleMass X l r - ∫ x in l..r, p x)^2 ∂sampleLaw n (tailLaw p) ≤
      2*(∫ x in l..r, p x)/n := by
  have := hp.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, -, h1, h2⟩ := tally_moments (n := n) (ν := tailLaw p) (measurableSet_Ico (a := l)
    (b := r))
  rw [hp.law_Ico, mass_eq_interval hlr] at h1 h2
  have h3 : (fun X : Fin n → ℝ => (sampleMass X l r - ∫ x in l..r, p x)^2) =
      fun X => ((tally X (Ico l r):ℝ) - n * ∫ x in l..r, p x)^2/n^2 := funext fun X => by
    rw [← tally_Ico, ← mul_sub, mul_pow, mul_div_cancel_left₀ _ (by positivity)]
  rw [h3]
  refine ⟨h1.div_const _, ?_⟩
  rw [integral_div, div_le_div_iff₀ (by positivity) hn']
  calc _ ≤ 2*(n * ∫ x in l..r, p x)*n := by gcongr
    _ = _ := by ring

/-- **The mean loss of a fixed bin.** Here d bounds the oscillation of p on the bin. -/
theorem bin_mean (hp : SquareDensity p) (hn : 0 < n) {l r d : ℝ} (hlr : l < r)
    (hd : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, |p x - p y| ≤ d) : ∃ U : (Fin n → ℝ) → ℝ,
      Integrable U (sampleLaw n (tailLaw p)) ∧ (∀ X, binLossOf p X l r ≤ U X) ∧
      ∫ X, U X ∂sampleLaw n (tailLaw p) ≤ 2*((r-l)*d^2) + 4*(∫ x in l..r, p x)/(n*(r-l)) := by
  have := hp.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw p)) := by unfold sampleLaw; infer_instance
  have hw : 0 < r-l := sub_pos.mpr hlr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := mass_mean hp hn hlr.le
  have hi : IntervalIntegrable p volume l r := hp.integrable.intervalIntegrable
  refine ⟨fun X => 2*((r-l)*d^2) + 2*(sampleMass X l r - ∫ x in l..r, p x)^2/(r-l),
    (integrable_const _).add ((h1.const_mul 2).div_const _), fun X => ?_, ?_⟩
  · set I := ∫ x in l..r, p x
    -- the mean of p is close to p
    have h3 (x : ℝ) (hx : x ∈ Icc l r) : |p x - I/(r-l)| ≤ d := by
      have h4 : p x - I/(r-l) = (∫ y in l..r, (p x - p y))/(r-l) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
          intervalIntegral.integral_const, smul_eq_mul, sub_div, mul_div_cancel_left₀ _ hw.ne']
      rw [h4, abs_div, abs_of_pos hw, div_le_iff₀ hw]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r) (C := d)
        (f := fun y => p x - p y) fun y hy => by
          rw [uIoc_of_le hlr.le] at hy
          exact hd x hx y (Ioc_subset_Icc_self hy)
      rwa [abs_of_pos hw] at this
    have hm : AEStronglyMeasurable p (volume.restrict (uIoc l r)) :=
      hp.integrable.aestronglyMeasurable.restrict
    set h := sampleHeight X l r
    have h5 (x : ℝ) (hx : x ∈ Icc l r) : (p x - h)^2 ≤ 2*d^2 + 2*(I/(r-l) - h)^2 := by
      have h6 := sq_le_sq.mpr ((h3 x hx).trans (le_abs_self d))
      nlinarith [sq_nonneg ((p x - I/(r-l)) - (I/(r-l) - h))]
    have h7 : IntervalIntegrable (fun x => (p x - h)^2) volume l r := by
      refine (intervalIntegrable_const (c := 2*d^2 + 2*(I/(r-l) - h)^2)).mono_fun
        ((hm.sub aestronglyMeasurable_const).pow 2) ?_
      refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun x hx => ?_)
      rw [uIoc_of_le hlr.le] at hx
      beta_reduce
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
      exact h5 x (Ioc_subset_Icc_self hx)
    refine (intervalIntegral.integral_mono_on hlr.le h7 intervalIntegrable_const h5).trans
      (le_of_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul]
    simp only [h, sampleHeight]
    field_simp
    ring
  · rw [integral_add (integrable_const _) ((h1.const_mul 2).div_const _), integral_const,
      probReal_univ, one_smul, integral_div, integral_const_mul]
    refine add_le_add le_rfl ?_
    calc _ ≤ 2*(2*(∫ x in l..r, p x)/n)/(r-l) := by gcongr
      _ = _ := by field_simp; ring

/-- Several fixed bins. -/
theorem bins_mean (hp : SquareDensity p) (hn : 0 < n) {M : ℕ} {l r d : ℕ → ℝ}
    (hlr : ∀ i < M, l i < r i)
    (hd : ∀ i < M, ∀ x ∈ Icc (l i) (r i), ∀ y ∈ Icc (l i) (r i), |p x - p y| ≤ d i) :
    ∃ U : (Fin n → ℝ) → ℝ, Integrable U (sampleLaw n (tailLaw p)) ∧
      (∀ X, ∑ i ∈ Finset.range M, binLossOf p X (l i) (r i) ≤ U X) ∧
      ∫ X, U X ∂sampleLaw n (tailLaw p) ≤ ∑ i ∈ Finset.range M,
        (2*((r i-l i)*d i^2) + 4*(∫ x in l i..r i, p x)/(n*(r i-l i))) := by
  have h (i : ℕ) : ∃ U : (Fin n → ℝ) → ℝ, i < M → Integrable U (sampleLaw n (tailLaw p)) ∧
      (∀ X, binLossOf p X (l i) (r i) ≤ U X) ∧ ∫ X, U X ∂sampleLaw n (tailLaw p) ≤
        2*((r i-l i)*d i^2) + 4*(∫ x in l i..r i, p x)/(n*(r i-l i)) := by
    by_cases hi : i < M
    · obtain ⟨U, hU⟩ := bin_mean hp hn (hlr i hi) (hd i hi)
      exact ⟨U, fun _ => hU⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose U hU using h
  refine ⟨fun X => ∑ i ∈ Finset.range M, U i X,
    integrable_finsetSum _ fun i hi => (hU i (Finset.mem_range.mp hi)).1,
    fun X => Finset.sum_le_sum fun i hi => (hU i (Finset.mem_range.mp hi)).2.1 X, ?_⟩
  rw [integral_finsetSum _ fun i hi => (hU i (Finset.mem_range.mp hi)).1]
  exact Finset.sum_le_sum fun i hi => (hU i (Finset.mem_range.mp hi)).2.2

/-- A chain of M bins has at most M bins. -/
theorem up_patch_card (f : ℝ → ℝ) (X : Fin n → ℝ) {S : Set ℝ} {s : ℕ → ℝ}
    (hs : ∀ i, s i < s (i+1)) (hS : ∀ i, s i ∈ S) (M : ℕ) : s 0 ≤ s M ∧
      ∃ C, Patch (· ∈ S) (s 0) (s M) C ∧ C.card ≤ M ∧
        lossOf f X C = ∑ i ∈ Finset.range M, binLossOf f X (s i) (s (i+1)) := by
  induction M with
  | zero => exact ⟨le_rfl, ∅, empty_patch S _, le_rfl, by simp [lossOf]⟩
  | succ M ih =>
    obtain ⟨h1, C, hC, hc, hl⟩ := ih
    have h2 := Patch.singleton (allowed := (· ∈ S)) (hs M) (hS M) (hS (M+1))
    refine ⟨h1.trans (hs M).le, _, hC.append h2 h1 (hs M).le, ?_, ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_singleton]; omega
    · rw [hC.lossOf_append h2, hl, Finset.sum_range_succ]
      simp only [lossOf, Finset.sum_singleton]

/-- The same, going down. -/
theorem down_patch_card (f : ℝ → ℝ) (X : Fin n → ℝ) {S : Set ℝ} {t : ℕ → ℝ}
    (ht : ∀ i, t (i+1) < t i) (hS : ∀ i, t i ∈ S) (M : ℕ) : t M ≤ t 0 ∧
      ∃ C, Patch (· ∈ S) (t M) (t 0) C ∧ C.card ≤ M ∧
        lossOf f X C = ∑ i ∈ Finset.range M, binLossOf f X (t (i+1)) (t i) := by
  induction M with
  | zero => exact ⟨le_rfl, ∅, empty_patch S _, le_rfl, by simp [lossOf]⟩
  | succ M ih =>
    obtain ⟨h1, C, hC, hc, hl⟩ := ih
    have h2 := Patch.singleton (allowed := (· ∈ S)) (ht M) (hS (M+1)) (hS M)
    refine ⟨(ht M).le.trans h1, _, h2.append hC (ht M).le h1, ?_, ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_singleton]; omega
    · rw [h2.lossOf_append hC, hl, Finset.sum_range_succ, add_comm]
      simp only [lossOf, Finset.sum_singleton]

/-- One long bin costs little more than the integral of p² there. -/
theorem long_bin (hp : SquareDensity p) (hn : 0 < n) (X : Fin n → ℝ) {l r : ℝ}
    (hlr : l + n ≤ r) : binLossOf p X l r ≤ 2*(∫ x in l..r, p x ^ 2) + 2/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw : l < r := by linarith
  have hc (c : ℝ) : IntervalIntegrable (fun _ => c) volume l r := intervalIntegrable_const
  have hm : MemLp p 2 volume := (memLp_two_iff_integrable_sq hp.integrable.1).mpr hp.sq
  have h1 : IntervalIntegrable (fun x => (p x - sampleHeight X l r)^2) volume l r := by
    have h2 : (fun x => (p x - sampleHeight X l r)^2) = fun x =>
        p x ^ 2 - 2*sampleHeight X l r*p x + sampleHeight X l r ^ 2 := funext fun x => by ring
    rw [h2]
    exact (hp.sq.intervalIntegrable.sub (hp.integrable.intervalIntegrable.const_mul _)).add (hc _)
  have h2 : binLossOf p X l r ≤ ∫ x in l..r, (2*p x ^ 2 + 2*sampleHeight X l r ^ 2) :=
    intervalIntegral.integral_mono_on hw.le h1 ((hp.sq.intervalIntegrable.const_mul 2).add (hc _))
      fun x _ => by nlinarith [sq_nonneg (p x + sampleHeight X l r)]
  rw [intervalIntegral.integral_add (hp.sq.intervalIntegrable.const_mul 2) (hc _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h2
  refine h2.trans (add_le_add le_rfl ?_)
  have h3 : 0 ≤ sampleMass X l r ∧ sampleMass X l r ≤ 1 := by
    rw [sampleMass_card]
    refine ⟨by positivity, div_le_one_of_le₀ ?_ hn'.le⟩
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have h4 : (r-l)*(2*sampleHeight X l r ^ 2) = 2*sampleMass X l r ^ 2/(r-l) := by
    have := (sub_pos.mpr hw).ne'
    rw [sampleHeight]; field_simp
  rw [h4]
  have h5 : sampleMass X l r ^ 2 ≤ 1 := pow_le_one₀ h3.1 h3.2
  exact div_le_div₀ (by norm_num) (by linarith) hn' (by linarith)

/-! ### The tails -/

/-- The arithmetic for the tails, with about n^{1/3} knots. -/
theorem tail_arith (hn : 0 < n) {r : ℝ} (hr : 1 ≤ r) {M m : ℕ} (hm : (n:ℝ)^(1/3:ℝ) ≤ m)
    (hM : (M:ℝ) ≤ 3*m) (hm2 : (m:ℝ) ≤ 2*(n:ℝ)^(1/3:ℝ)) {a : ℕ → ℝ}
    (ha : ∀ i < M, a i ≤ 2*(5308416*r^(-(1/4):ℝ)/(m:ℝ)^3) + 4*(2/r)/n) :
    (n:ℝ)^(2/3:ℝ) * ∑ i ∈ Finset.range M, a i ≤ 40000000*r^(-(1/4):ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set t := (n:ℝ)^(1/3:ℝ) with ht
  have ht0 : 0 < t := by positivity
  have h1 : (n:ℝ)^(2/3:ℝ) = t^2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have h2 : (n:ℝ) = t^3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have hm0 : (0:ℝ) < m := ht0.trans_le hm
  set y := r^(-(1/4):ℝ)
  have hy : 0 < y := Real.rpow_pos_of_pos (by linarith) _
  have h3 : 1/r ≤ y := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have h4 : ∑ i ∈ Finset.range M, a i ≤ M * (2*(5308416*y/(m:ℝ)^3) + 4*(2/r)/n) := by
    refine (Finset.sum_le_sum fun i hi => ha i (Finset.mem_range.mp hi)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h5 : 0 ≤ 2*(5308416*y/(m:ℝ)^3) + 4*(2/r)/n := by positivity
  have h6 : 3*m*(2*(5308416*y/(m:ℝ)^3)) = 31850496*y/(m:ℝ)^2 := by field_simp; ring
  have h7 : 31850496*y/(m:ℝ)^2 ≤ 31850496*y/t^2 := by gcongr
  have h8 : 3*m*(4*(2/r)/n) ≤ 48*y/t^2 := by
    calc 3*m*(4*(2/r)/n) = 24*m*(1/r)/n := by ring
      _ ≤ 24*(2*t)*y/n := by gcongr
      _ = _ := by rw [h2]; field_simp; ring
  rw [h1]
  calc _ ≤ t^2 * (3*m*(2*(5308416*y/(m:ℝ)^3) + 4*(2/r)/n)) := by gcongr; exact h4.trans (by gcongr)
    _ = t^2 * (3*m*(2*(5308416*y/(m:ℝ)^3)) + 3*m*(4*(2/r)/n)) := by ring
    _ ≤ t^2 * (31850496*y/t^2 + 48*y/t^2) := by rw [h6]; gcongr
    _ = 31850544*y := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

/-- What a tail beyond r needs: p is monotone and at most 2/|x| there. -/
structure TailOK (p : ℝ → ℝ) (r : ℝ) : Prop where
  one_le : 1 ≤ r
  anti : AntitoneOn p (Ici r)
  cont : ContinuousOn p (Ici r)
  le : ∀ x ∈ Ici r, p x ≤ 2/x

/-- The integral of p² far out. -/
theorem TailOK.sq_le (h : TailOK p r) (hp : SquareDensity p) {s : ℝ} (hs : r ≤ s) :
    ∫ x in Ioi s, p x ^ 2 ≤ 2/s := by
  have hs0 : 0 < s := by linarith [h.one_le]
  calc ∫ x in Ioi s, p x ^ 2 ≤ ∫ x in Ioi s, (2/s) * p x :=
        setIntegral_mono_on hp.sq.integrableOn (hp.integrable.integrableOn.const_mul _)
          measurableSet_Ioi fun x hx => by
            have h1 : p x ≤ 2/s := (h.anti hs (hs.trans (le_of_lt hx)) (le_of_lt hx)).trans
              (h.le s hs)
            rw [pow_two]; exact mul_le_mul_of_nonneg_right h1 (hp.nonneg x)
    _ = (2/s) * ∫ x in Ioi s, p x := integral_const_mul _ _
    _ ≤ (2/s) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hp.total]
        exact setIntegral_le_integral hp.integrable (Eventually.of_forall hp.nonneg)
    _ = 2/s := mul_one _

theorem TailOK.mono (h : TailOK p r) {s : ℝ} (hs : r ≤ s) : TailOK p s :=
  ⟨h.one_le.trans hs, h.anti.mono (Ici_subset_Ici.mpr hs), h.cont.mono (Ici_subset_Ici.mpr hs),
    fun x hx => h.le x (Ici_subset_Ici.mpr hs hx)⟩

/-- **The knots of a tail with their costs.** -/
theorem TailOK.exists_knots (h : TailOK p r) (hp : SquareDensity p) (hn : 0 < n) :
    ∃ (M : ℕ) (s : ℕ → ℝ), s 0 = r ∧ (∀ i, s i < s (i+1)) ∧ (M:ℝ) ≤ 6*(n:ℝ)^(1/3:ℝ) ∧
      2*(∫ x in Ioi (s M), p x ^ 2) ≤ 64/n ∧
      (∀ i < M, ∀ x ∈ Icc (s i) (s (i+1)), ∀ y ∈ Icc (s i) (s (i+1)),
        |p x - p y| ≤ p (s i) - p (s (i+1))) ∧
      (n:ℝ)^(2/3:ℝ) * ∑ i ∈ Finset.range M, (2*((s (i+1)-s i)*(p (s i) - p (s (i+1)))^2) +
        4*(∫ x in s i..s (i+1), p x)/(n*(s (i+1)-s i))) ≤ 40000000*r^(-(1/4):ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  set t := (n:ℝ)^(1/3:ℝ) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hn' (by norm_num)
  have ht3 : t^3 = n := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hm := Nat.le_ceil t
  have hm2 : (⌈t⌉₊:ℝ) ≤ 2*t := by
    have := Nat.ceil_lt_add_one (show 0 ≤ t by linarith); linarith
  have hm0 : 0 < ⌈t⌉₊ := Nat.ceil_pos.mpr (by linarith)
  obtain ⟨M, s, h0, h1, h2, h3, h4⟩ := exists_tail_knots h.one_le h.anti h.cont
    (fun x _ => hp.nonneg x) h.le hm0
  have hmono : Monotone s := (strictMono_nat_of_lt_succ h1).monotone
  have hrs (i : ℕ) : r ≤ s i := h0 ▸ hmono (Nat.zero_le i)
  have hr0 : 0 < r := by linarith [h.one_le]
  refine ⟨M, s, h0, h1, by linarith, ?_, fun i hi x hx y hy => ?_,
    tail_arith hn h.one_le hm h2 hm2 fun i hi => ?_⟩
  · have h5 := h.sq_le hp (hrs M)
    have h6 : (n:ℝ)/16 ≤ s M := by
      refine le_trans ?_ h3
      have h7 : t^3 ≤ (⌈t⌉₊:ℝ)^4 := by
        calc t^3 ≤ t^4 := pow_le_pow_right₀ ht1 (by norm_num)
          _ ≤ _ := pow_le_pow_left₀ (by linarith) hm 4
      rw [ht3] at h7
      linarith
    have h8 : 2/s M ≤ 2/((n:ℝ)/16) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h6
    have h9 : 2/((n:ℝ)/16) = 32/n := by field_simp; norm_num
    have h10 : 2*(32/(n:ℝ)) = 64/n := by ring
    linarith
  · have a1 := h.anti (hrs i) ((hrs i).trans hx.1) hx.1
    have a2 := h.anti ((hrs i).trans hx.1) (hrs (i+1)) hx.2
    have a3 := h.anti (hrs i) ((hrs i).trans hy.1) hy.1
    have a4 := h.anti ((hrs i).trans hy.1) (hrs (i+1)) hy.2
    rw [abs_le]; constructor <;> linarith
  · refine add_le_add (mul_le_mul_of_nonneg_left (h4 i hi) (by norm_num)) ?_
    have hw := sub_pos.mpr (h1 i)
    have h5 : ∫ x in s i..s (i+1), p x ≤ (s (i+1)-s i)*(2/r) := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      refine intervalIntegral.integral_mono_on (h1 i).le hp.integrable.intervalIntegrable
        intervalIntegrable_const fun x hx => ?_
      have hx' : r ≤ x := (hrs i).trans hx.1
      exact (h.le x hx').trans (div_le_div_of_nonneg_left (by norm_num) hr0 hx')
    calc _ ≤ 4*((s (i+1)-s i)*(2/r))/(n*(s (i+1)-s i)) := by gcongr
      _ = _ := by field_simp

/-- Few bins from r to the right, where r is close to b, with mean loss at most δ n^{-2/3}. -/
def EndR (D : Set ℝ) (p : ℝ → ℝ) (δ b : ℝ) : Prop := ∃ η : ℝ, 0 < η ∧ ∃ A : ℝ,
  ∀ᶠ n : ℕ in atTop, ∀ r, |r-b| ≤ η → ∃ U : (Fin n → ℝ) → ℝ,
    Integrable U (sampleLaw n (tailLaw p)) ∧ (n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw n (tailLaw p) ≤ δ ∧
    ∀ᵐ X ∂sampleLaw n (tailLaw p), ∃ T C, r ≤ T ∧ Patch (· ∈ D) r T C ∧ (∀ i, X i < T) ∧
      (C.card:ℝ) ≤ A*(n:ℝ)^(1/3:ℝ) ∧ lossOf p X C + ∫ x in Ioi T, p x ^ 2 ≤ U X

/-- Few bins from the left up to l, where l is close to a, with mean loss at most δ n^{-2/3}. -/
def EndL (D : Set ℝ) (p : ℝ → ℝ) (δ a : ℝ) : Prop := ∃ η : ℝ, 0 < η ∧ ∃ A : ℝ,
  ∀ᶠ n : ℕ in atTop, ∀ l, |l-a| ≤ η → ∃ U : (Fin n → ℝ) → ℝ,
    Integrable U (sampleLaw n (tailLaw p)) ∧ (n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw n (tailLaw p) ≤ δ ∧
    ∀ᵐ X ∂sampleLaw n (tailLaw p), ∃ T C, T ∈ D ∧ T ≤ l ∧ Patch (· ∈ D) T l C ∧ (∀ i, T ≤ X i) ∧
      (C.card:ℝ) ≤ A*(n:ℝ)^(1/3:ℝ) ∧ lossOf p X C + ∫ x in Iic T, p x ^ 2 ≤ U X

/-- The constants for both tails. -/
theorem tail_const {δ : ℝ} (hδ : 0 < δ) : (∀ᶠ b : ℝ in atTop,
      40000000*(b-1)^(-(1/4):ℝ) ≤ δ/2) ∧
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ)*(66/n) ≤ δ/2 := by
  constructor
  · have h1 := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)).comp
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id)).const_mul 40000000
    rw [mul_zero] at h1
    exact h1.eventually_le_const (half_pos hδ)
  · have h1 := (AlmostSure.pow_tendsto_zero (show (-(1/3):ℝ) < 0 by norm_num)).const_mul 66
    rw [mul_zero] at h1
    filter_upwards [h1.eventually_le_const (half_pos hδ), eventually_gt_atTop 0] with n h2 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    refine (le_of_eq ?_).trans h2
    have h3 : (n:ℝ)^(-(1/3):ℝ) * n = (n:ℝ)^(2/3:ℝ) := by
      nth_rw 2 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn']; norm_num
    rw [← h3]; field_simp

theorem le_sum_abs (X : Fin n → ℝ) (i : Fin n) : |X i| ≤ ∑ j, |X j| :=
  Finset.single_le_sum (f := fun j => |X j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- **The right tail.** -/
theorem right_end (hp : SquareDensity p) (h : TailOK p r) (hD : Ici r ⊆ D) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b in atTop, EndR D p δ b := by
  obtain ⟨c1, c2⟩ := tail_const hδ
  filter_upwards [c1, eventually_ge_atTop (r+1)] with b hb hrb
  refine ⟨1, one_pos, 7, ?_⟩
  filter_upwards [c2, eventually_gt_atTop 0] with n h66 hn r' hr'
  have := hp.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw p)) := by unfold sampleLaw; infer_instance
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hrb' : b-1 ≤ r' := by linarith [(abs_le.mp hr').1]
  have hrr : r ≤ r' := by linarith
  have h' := h.mono hrr
  obtain ⟨M, s, h0, h1, h2, h3, h4, h5⟩ := h'.exists_knots hp hn
  obtain ⟨U, hUi, hU, hUe⟩ := bins_mean hp hn (l := s) (r := fun i => s (i+1))
    (d := fun i => p (s i) - p (s (i+1))) (fun i _ => h1 i) h4
  refine ⟨fun X => U X + 66/n, hUi.add (integrable_const _), ?_, Eventually.of_forall fun X => ?_⟩
  · rw [integral_add hUi (integrable_const _), integral_const, probReal_univ, one_smul, mul_add]
    have h6 := (mul_le_mul_of_nonneg_left hUe (show 0 ≤ (n:ℝ)^(2/3:ℝ) by positivity)).trans h5
    have h7 : r'^(-(1/4):ℝ) ≤ (b-1)^(-(1/4):ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [h.one_le]) hrb' (by norm_num)
    linarith
  · have hrs (i : ℕ) : r' ≤ s i := h0 ▸ (strictMono_nat_of_lt_succ h1).monotone (Nat.zero_le i)
    have hsD (i : ℕ) : s i ∈ D := hD (hrr.trans (hrs i))
    obtain ⟨a1, C, hC, hCc, hCl⟩ := up_patch_card p X h1 hsD M
    have hs0 : 0 ≤ ∑ j, |X j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    set T := s M + n + ∑ j, |X j| with hT
    have hsT : s M < T := by linarith
    have hP := Patch.singleton (allowed := (· ∈ D)) hsT (hsD M)
      (hD (hrr.trans ((hrs M).trans hsT.le)))
    rw [h0] at a1 hC
    refine ⟨T, _, a1.trans hsT.le, hC.append hP a1 hsT.le, fun i => ?_, ?_, ?_⟩
    · have := (le_abs_self _).trans (le_sum_abs X i)
      linarith [h'.one_le, hrs M]
    · have h6 : ((C ∪ {(s M, T)}).card:ℝ) ≤ M+1 := by
        exact_mod_cast (Finset.card_union_le _ _).trans (by rw [Finset.card_singleton]; omega)
      have h7 : 1 ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow hn' (by norm_num)
      linarith
    · rw [hC.lossOf_append hP, hCl]
      have h6 := long_bin hp hn X (show s M + n ≤ T by linarith)
      have h7 : (∫ x in s M..T, p x ^ 2) + ∫ x in Ioi T, p x ^ 2 = ∫ x in Ioi (s M), p x ^ 2 := by
        rw [intervalIntegral.integral_of_le hsT.le, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
          measurableSet_Ioi hp.sq.integrableOn hp.sq.integrableOn, Ioc_union_Ioi_eq_Ioi hsT.le]
      have h8 : 0 ≤ ∫ x in Ioi T, p x ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have h9 : lossOf p X {(s M, T)} = binLossOf p X (s M) T := by
        simp only [lossOf, Finset.sum_singleton]
      have h10 : (64:ℝ)/n + 2/n = 66/n := by ring
      rw [h9]
      linarith [hU X]

theorem reflect_density (hp : SquareDensity p) : SquareDensity fun x => p (-x) :=
  ⟨fun _ => hp.nonneg _, hp.integrable.comp_neg, (integral_neg_eq_self p volume).trans hp.total,
    hp.sq.comp_neg⟩

/-- **The left tail**, by reflection of the knots. -/
theorem left_end (hp : SquareDensity p) (h : TailOK (fun x => p (-x)) r) (hD : Iic (-r) ⊆ D) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ b in atTop, EndL D p δ (-b) := by
  have hq := reflect_density hp
  obtain ⟨c1, c2⟩ := tail_const hδ
  filter_upwards [c1, eventually_ge_atTop (r+1)] with b hb hrb
  refine ⟨1, one_pos, 7, ?_⟩
  filter_upwards [c2, eventually_gt_atTop 0] with n h66 hn l hl
  have := hp.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw p)) := by unfold sampleLaw; infer_instance
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hrb' : b-1 ≤ -l := by linarith [(abs_le.mp hl).2]
  have hrr : r ≤ -l := by linarith
  have h' := h.mono hrr
  obtain ⟨M, s, h0, h1, h2, h3, h4, h5⟩ := h'.exists_knots hq hn
  have e1 (i : ℕ) : ∫ x in s i..s (i+1), p (-x) = ∫ x in -s (i+1)..-s i, p x :=
    intervalIntegral.integral_comp_neg p
  have e2 (i : ℕ) : -s i - -s (i+1) = s (i+1) - s i := by ring
  obtain ⟨U, hUi, hU, hUe⟩ := bins_mean hp hn (M := M) (l := fun i => -s (i+1))
    (r := fun i => -s i) (d := fun i => p (-s i) - p (-s (i+1))) (fun i _ => neg_lt_neg (h1 i))
    fun i hi x hx y hy => by
      have := h4 i hi (-x) ⟨le_neg_of_le_neg hx.2, neg_le.mp hx.1⟩ (-y)
        ⟨le_neg_of_le_neg hy.2, neg_le.mp hy.1⟩
      simpa only [neg_neg] using this
  simp_rw [e2, ← e1] at hUe
  refine ⟨fun X => U X + 66/n, hUi.add (integrable_const _), ?_, Eventually.of_forall fun X => ?_⟩
  · rw [integral_add hUi (integrable_const _), integral_const, probReal_univ, one_smul, mul_add]
    have h6 := (mul_le_mul_of_nonneg_left hUe (show 0 ≤ (n:ℝ)^(2/3:ℝ) by positivity)).trans h5
    have h7 : (-l)^(-(1/4):ℝ) ≤ (b-1)^(-(1/4):ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [h.one_le]) hrb' (by norm_num)
    linarith
  · have hrs (i : ℕ) : -l ≤ s i := h0 ▸ (strictMono_nat_of_lt_succ h1).monotone (Nat.zero_le i)
    have hsD (i : ℕ) : -s i ∈ D := hD (neg_le_neg (hrr.trans (hrs i)))
    obtain ⟨a1, C, hC, hCc, hCl⟩ := down_patch_card p X (t := fun i => -s i)
      (fun i => neg_lt_neg (h1 i)) hsD M
    have hs0 : 0 ≤ ∑ j, |X j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    set T := -(s M + n + ∑ j, |X j|) with hT
    have hsT : T < -s M := by linarith
    have hTD : T ∈ D := hD (mem_Iic.mpr (by linarith [hrs M]))
    have hP := Patch.singleton (allowed := (· ∈ D)) hsT hTD (hsD M)
    simp only [h0, neg_neg] at a1 hC
    refine ⟨T, _, hTD, hsT.le.trans a1, hP.append hC hsT.le a1, fun i => ?_, ?_, ?_⟩
    · have := (neg_le_abs _).trans (le_sum_abs X i)
      linarith [h'.one_le, hrs M]
    · have h6 : (({(T, -s M)} ∪ C : Bins).card:ℝ) ≤ M+1 := by
        exact_mod_cast (Finset.card_union_le _ _).trans (by rw [Finset.card_singleton]; omega)
      have h7 : 1 ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow hn' (by norm_num)
      linarith
    · rw [hP.lossOf_append hC, hCl]
      have h6 := long_bin hp hn X (show T + n ≤ -s M by linarith)
      have h7 : (∫ x in T..-s M, p x ^ 2) + ∫ x in Iic T, p x ^ 2 = ∫ x in Iic (-s M), p x ^ 2 := by
        rw [intervalIntegral.integral_of_le hsT.le,
          ← setIntegral_union (Iic_disjoint_Ioc le_rfl).symm measurableSet_Iic
          hp.sq.integrableOn hp.sq.integrableOn, union_comm,
          Iic_union_Ioc_eq_Iic hsT.le]
      have h8 : 0 ≤ ∫ x in Iic T, p x ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have h9 : lossOf p X {(T, -s M)} = binLossOf p X T (-s M) := by
        simp only [lossOf, Finset.sum_singleton]
      have h10 : (64:ℝ)/n + 2/n = 66/n := by ring
      have h11 : ∫ x in Ioi (s M), p (-x) ^ 2 = ∫ x in Iic (-s M), p x ^ 2 :=
        integral_comp_neg_Ioi (s M) fun x => p x ^ 2
      rw [h11] at h3
      rw [h9]
      linarith [hU X]

/-! ### Near the end point 0 -/

/-- **Equal short bins on [0,l].** The interval D begins at 0. -/
theorem front_end (h : Setting (Ici 0) p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, 0 < a → a ≤ a₀ → EndL (Ici 0) p δ a := by
  have hp := h.density
  have h00 : (0:ℝ) ∈ Ici (0:ℝ) := mem_Ici.mpr le_rfl
  obtain ⟨-, hb⟩ := h.bump_int h00 zero_le_one
  have hc1 := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => hb.intervalIntegrable (a := a) (b := b)) 0
  have hc2 := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => hp.integrable.intervalIntegrable (a := a) (b := b)) 0
  have hlim : Tendsto (fun x => 2*(∫ t in (0:ℝ)..x, bump p 0 1 t ^ 2) + 8*∫ t in (0:ℝ)..x, p t)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((hc1.tendsto 0).const_mul 2).add ((hc2.tendsto 0).const_mul 8)
    simp only [intervalIntegral.integral_same, mul_zero, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  obtain ⟨c, ⟨hc, hc'⟩, hc0⟩ := ((hlim.eventually_le_const hδ).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (zero_lt_one' ℝ))) |>.and
      self_mem_nhdsWithin).exists
  have hc0 : 0 < c := hc0
  refine ⟨c/2, half_pos hc0, fun a ha hac => ⟨a/2, half_pos ha, 4*a, ?_⟩⟩
  have ht0 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht0.eventually_ge_atTop (2/a), eventually_gt_atTop 0] with n htn hn l hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set t := (n:ℝ)^(1/3:ℝ) with ht
  have ht1 : 0 < t := by positivity
  have hla : a/2 ≤ l := by linarith [(abs_le.mp hl).1]
  have hlc : l ≤ c := by linarith [(abs_le.mp hl).2]
  have hl0 : 0 < l := by linarith
  have hlt : 1 ≤ l*t := by
    rw [div_le_iff₀ ha] at htn; nlinarith
  set N := ⌈l*t⌉₊ with hN
  have hN1 := Nat.le_ceil (l*t)
  have hN2 : (N:ℝ) ≤ 2*(l*t) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ l*t by positivity); linarith
  have hN0 : (0:ℝ) < N := by linarith
  have hw : 0 < l/N := by positivity
  have hstep (i : ℕ) : ((i+1:ℕ):ℝ)*(l/N) - i*(l/N) = l/N := by push_cast; ring
  have hlt' (i : ℕ) : (i:ℝ)*(l/N) < ((i+1:ℕ):ℝ)*(l/N) := by linarith [hstep i]
  have hle (i : ℕ) (hi : i < N) : ((i+1:ℕ):ℝ)*(l/N) ≤ l := by
    have : ((i+1:ℕ):ℝ) ≤ N := by exact_mod_cast hi
    calc _ ≤ N*(l/N) := by gcongr
      _ = l := by field_simp
  have hbi (a b : ℝ) : IntervalIntegrable (fun x => bump p 0 1 x ^ 2) volume a b :=
    hb.intervalIntegrable
  have hJ (i : ℕ) : 0 ≤ ∫ x in i*(l/N)..((i+1:ℕ):ℝ)*(l/N), bump p 0 1 x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (hlt' i).le fun _ => sq_nonneg _
  -- the oscillation
  have hosc (i : ℕ) (hi : i < N) : ∀ x ∈ Icc ((i:ℝ)*(l/N)) (((i+1:ℕ):ℝ)*(l/N)),
      ∀ y ∈ Icc ((i:ℝ)*(l/N)) (((i+1:ℕ):ℝ)*(l/N)), |p x - p y| ≤
        √((l/N)*∫ x in i*(l/N)..((i+1:ℕ):ℝ)*(l/N), bump p 0 1 x ^ 2) := by
    have key : ∀ x ∈ Icc ((i:ℝ)*(l/N)) (((i+1:ℕ):ℝ)*(l/N)),
        ∀ y ∈ Icc ((i:ℝ)*(l/N)) (((i+1:ℕ):ℝ)*(l/N)), x < y → |p x - p y| ≤
          √((l/N)*∫ x in i*(l/N)..((i+1:ℕ):ℝ)*(l/N), bump p 0 1 x ^ 2) := by
      intro x hx y hy hxy
      have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
      have hy1 : y ≤ 1 := hy.2.trans ((hle i hi).trans (hlc.trans hc'))
      refine Real.abs_le_sqrt ?_
      have h1 : p y - p x = ∫ t in x..y, bump p 0 1 t := by
        rw [← (h.ac x hx0 y hxy.le).integral_deriv_eq_sub]
        rw [intervalIntegral.integral_of_le hxy.le, intervalIntegral.integral_of_le hxy.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
          (indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨hx0.trans_lt ht.1, ht.2.trans hy1⟩) _).symm
      rw [sub_sq_comm, h1]
      refine (integral_cauchy hxy (h.bump_int h00 zero_le_one).1.intervalIntegrable
        (hbi _ _)).trans ?_
      refine mul_le_mul (by linarith [hx.1, hy.2, hstep i]) (intervalIntegral.integral_mono_interval
        hx.1 hxy.le hy.2 (Eventually.of_forall fun _ => sq_nonneg _) (hbi _ _))
        (intervalIntegral.integral_nonneg_of_forall hxy.le fun _ => sq_nonneg _) hw.le
    intro x hx y hy
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact key x hx y hy h1
    · rw [h1, sub_self, abs_zero]; exact Real.sqrt_nonneg _
    · rw [abs_sub_comm]; exact key y hy x hx h1
  obtain ⟨U, hUi, hU, hUe⟩ := bins_mean hp hn (M := N) (fun i _ => hlt' i) hosc
  refine ⟨U, hUi, ?_, ?_⟩
  · have h1 : ∑ i ∈ Finset.range N, (2*((((i+1:ℕ):ℝ)*(l/N) - i*(l/N))*
        √((l/N)*∫ x in i*(l/N)..((i+1:ℕ):ℝ)*(l/N), bump p 0 1 x ^ 2)^2) +
        4*(∫ x in i*(l/N)..((i+1:ℕ):ℝ)*(l/N), p x)/(n*(((i+1:ℕ):ℝ)*(l/N) - i*(l/N)))) =
        2*(l/N)^2*(∫ x in (0:ℝ)..l, bump p 0 1 x ^ 2) + 4/(n*(l/N))*∫ x in (0:ℝ)..l, p x := by
      have e1 := intervalIntegral.sum_integral_adjacent_intervals (n := N)
        (a := fun i : ℕ => (i:ℝ)*(l/N)) (f := fun x => bump p 0 1 x ^ 2) (μ := volume)
        fun i _ => hbi _ _
      have e2 := intervalIntegral.sum_integral_adjacent_intervals (n := N)
        (a := fun i : ℕ => (i:ℝ)*(l/N)) (f := p) (μ := volume)
        fun i _ => hp.integrable.intervalIntegrable
      have e3 : (N:ℝ)*(l/N) = l := by field_simp
      simp only [Nat.cast_zero, zero_mul, e3] at e1 e2
      rw [← e1, ← e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hstep, Real.sq_sqrt (mul_nonneg hw.le (hJ i))]
      ring
    rw [h1] at hUe
    have e4 : (n:ℝ)^(2/3:ℝ) = t^2 := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    have e5 : (n:ℝ) = t^3 := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    have e6 : l/N ≤ 1/t := by
      rw [div_le_div_iff₀ hN0 ht1]; linarith
    have e7 : 1/(2*t) ≤ l/N := by
      rw [div_le_div_iff₀ (by positivity) hN0]; linarith
    have i1 : 0 ≤ ∫ x in (0:ℝ)..l, bump p 0 1 x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall hl0.le fun _ => sq_nonneg _
    have i2 : 0 ≤ ∫ x in (0:ℝ)..l, p x :=
      intervalIntegral.integral_nonneg_of_forall hl0.le hp.nonneg
    have i3 : ∫ x in (0:ℝ)..l, bump p 0 1 x ^ 2 ≤ ∫ x in (0:ℝ)..c, bump p 0 1 x ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hl0.le hlc
        (Eventually.of_forall fun _ => sq_nonneg _) (hbi _ _)
    have i4 : ∫ x in (0:ℝ)..l, p x ≤ ∫ x in (0:ℝ)..c, p x :=
      intervalIntegral.integral_mono_interval le_rfl hl0.le hlc
        (Eventually.of_forall hp.nonneg) hp.integrable.intervalIntegrable
    have e8 : t^2*(2*(l/N)^2) ≤ 2 := by
      calc _ ≤ t^2*(2*(1/t)^2) := by gcongr
        _ = 2 := by field_simp
    have e9 : t^2*(4/(n*(l/N))) ≤ 8 := by
      calc _ ≤ t^2*(4/(n*(1/(2*t)))) := by gcongr
        _ = 8 := by rw [e5]; field_simp; norm_num
    rw [e4]
    calc _ ≤ t^2*(2*(l/N)^2*(∫ x in (0:ℝ)..l, bump p 0 1 x ^ 2) +
          4/(n*(l/N))*∫ x in (0:ℝ)..l, p x) := by gcongr
      _ = (t^2*(2*(l/N)^2))*(∫ x in (0:ℝ)..l, bump p 0 1 x ^ 2) +
          (t^2*(4/(n*(l/N))))*∫ x in (0:ℝ)..l, p x := by ring
      _ ≤ 2*(∫ x in (0:ℝ)..l, bump p 0 1 x ^ 2) + 8*∫ x in (0:ℝ)..l, p x := by gcongr
      _ ≤ _ := by linarith
  · filter_upwards [h.fits n] with X hX
    obtain ⟨B, hB, hBD⟩ := hX
    obtain ⟨a1, C, hC, hCc, hCl⟩ := up_patch_card p X (S := Ici 0) hlt'
      (fun i => mem_Ici.mpr (by positivity)) N
    have e3 : (N:ℝ)*(l/N) = l := by field_simp
    simp only [Nat.cast_zero, zero_mul, e3] at a1 hC
    refine ⟨0, C, h00, a1, hC, fun i => ?_, ?_, ?_⟩
    · obtain ⟨e, he, hi⟩ := hB.covers i
      exact (mem_Ici.mp (hBD e he).1).trans hi.1
    · have : (C.card:ℝ) ≤ N := by exact_mod_cast hCc
      have h2 : l ≤ 2*a := by linarith [(abs_le.mp hl).2]
      calc _ ≤ 2*(l*t) := this.trans hN2
        _ ≤ 2*(2*a*t) := by gcongr
        _ = _ := by ring
    · have h2 : ∫ x in Iic (0:ℝ), p x ^ 2 = 0 := by
        rw [integral_Iic_eq_integral_Iio]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
        have : p x = 0 := by
          by_contra h3
          exact (mem_Iio.mp hx).not_ge (h.pos x ((hp.nonneg x).lt_of_ne' h3))
        rw [this]; norm_num
      rw [h2, add_zero, hCl]
      exact hU X

end OracleCount.LineThreshold
