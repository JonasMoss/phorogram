import PricedTree.GridMoment
import PricedTree.LowRun
import PricedTree.UpRun

/-! # The critical price is above 4.25 and at most 4.45

The two calculations are exact and are checked by the kernel. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace OracleCount.PricedTree.Grid
attribute [local irreducible] N B

theorem mean_law {K g : ℕ} {e : ℕ → ℕ} (h : Law K g e) :
    mean K g 0 0 = ∑ a ∈ Finset.range K, a * e a := by
  rw [mean_eq, zero_add]
  exact Finset.sum_congr rfl fun a ha => by rw [h.dig_eq (Finset.mem_range.mp ha), zero_add]

/-- A large integer mean gives a large mean gain. -/
theorem mean_gain {m K g j : ℕ} {e : ℕ → ℕ} {h t : ℝ} (hh : 0 < h) (hg : Law K g e)
    (he : GainBelow Convex h t K e j) (hm : m*N < mean K g 0 0) : m*h < meanGain t j := by
  have h3 := he id ⟨monotone_id, LipschitzWith.id, convexOn_id convex_univ⟩
  rw [mean_law hg] at hm
  have h6 : (m:ℝ)*N < ∑ a ∈ Finset.range K, (a:ℝ) * e a := by exact_mod_cast hm
  have h7 : ∑ i ∈ Finset.range K, (e i:ℝ) * id ((i:ℝ)*h) = h * ∑ a ∈ Finset.range K, (a:ℝ) * e a := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by simp only [id]; ring
  rw [h7] at h3
  change _ ≤ N * meanGain t j at h3
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr N_pos
  refine lt_of_mul_lt_mul_left ?_ hN.le
  nlinarith

theorem unbounded_of_run {l : List ℕ} {J : ℕ} (hs : l.sum ≤ N) (hl : l.length = 120)
    (hm : every lowTest 1 l = true)
    (hrun : 13*N < mean 321 (iter (pack ((N - l.sum) :: l)) 17 320 460 J N) 0 0) : ¬Bounded (17/4) := by
  intro hb
  have hq := pack_law (l := (N - l.sum) :: l) (by rw [List.sum_cons]; exact Nat.sub_add_cancel hs)
  have hz := low_below hs hm
  rw [List.length_cons, hl] at hq
  rw [hl] at hz
  obtain ⟨e, h1, h2⟩ := iter_below (P := Convex) (h := 1/4) (t := 17/4) (K := 321) (T := 17) (C := 320)
    (r := 460) (by norm_num) (convex_tests _) (by norm_num) (by norm_num) (by norm_num) hq (by norm_num) hz J
    N 0 _ (start_law (by norm_num)) (start_below _ _ (by norm_num))
  have h4 := (bounded_iff _).mp hb (0+J)
  have h5 := mean_gain (by norm_num) h1 h2 hrun
  norm_num at h4 h5
  linarith

theorem excess_eq (k n s : ℕ) : excess k n s =
    s + ∑ i ∈ Finset.range k, dig n i * (N - N * e60^(k-i) / (10^12)^(k-i)) := by
  induction k generalizing n s with
  | zero => simp [excess]
  | succ k ih =>
    rw [excess, force_eq, force_eq, ih, Finset.sum_range_succ', dig_zero]
    simp only [dig_succ, Nat.add_sub_add_right, Nat.sub_zero]; ring

theorem e60_le : (e60:ℝ)/10^12 ≤ exp (-(1/60)) := by
  have h := exp_bound' (show (0:ℝ) ≤ 1/60 by norm_num) (by norm_num) (show 0 < 8 by norm_num)
  rw [exp_neg]
  refine le_trans ?_ (inv_anti₀ (exp_pos _) h)
  norm_num [e60, Finset.sum_range_succ, Nat.factorial]

theorem weight_le (k : ℕ) : N * (1 - exp (-(k/60))) ≤ ((N - N * e60^k / (10^12)^k : ℕ) : ℝ) := by
  have h1 : ((N * e60^k / (10^12)^k : ℕ):ℝ) ≤ N * exp (-(k/60)) := by
    refine (Nat.cast_div_le).trans ?_
    push_cast
    rw [mul_div_assoc, ← div_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e : exp (-(k/60)) = exp (-(1/60))^k := by rw [← exp_natCast_mul]; congr 1; ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) ((le_of_eq (by norm_num)).trans e60_le) k
  have h2 : (N:ℝ) ≤ ((N - N * e60^k / (10^12)^k : ℕ):ℝ) + (N * e60^k / (10^12)^k : ℕ) := by
    have : N ≤ (N - N * e60^k / (10^12)^k) + N * e60^k / (10^12)^k := le_tsub_add
    exact_mod_cast this
  linarith

theorem rootMass_le : N * (√3 * exp (-((89/20:ℝ)/3))) ≤ rootMass := by
  have h1 : √3 ≤ 1732050807569/10^12 := sqrt_le_iff.mpr (by norm_num)
  have h2 : exp (-((89/20:ℝ)/3)) ≤ 226880159340/10^12 := by
    rw [exp_neg]
    refine (inv_anti₀ ?_ (sum_le_exp_of_nonneg (show (0:ℝ) ≤ 89/20/3 by norm_num) 22)).trans ?_
    · norm_num [Finset.sum_range_succ, Nat.factorial]
    · norm_num [Finset.sum_range_succ, Nat.factorial]
  have h3 := mul_le_mul h1 h2 (exp_pos _).le (by norm_num)
  have h4 : (N:ℝ) = 10^15 := by unfold N; norm_num
  rw [h4]
  refine (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans ?_
  norm_num [rootMass]

theorem loss_le {K Q g q j : ℕ} {e z : ℕ → ℕ} (hg : Law K g e) (hq : Law Q q z)
    (hz : SquareBelow Mono (1/20) Q z) (he : GainBelow Mono (1/20) (89/20) K e j) :
    (N:ℝ) * loss (89/20) j ≤ (excess 89 (g^2*q) 0 / N^3 + 1 : ℕ) := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr N_pos
  have h1 := triple_below (F := lack (89/20)) (by norm_num) hz he (lack_mono _).2 fun s _ => mono_add (lack_mono _) s
  rw [← dig_triple hg hq (le_max_left (2*K+Q) 89)] at h1
  have h2 : ∑ i ∈ Finset.range (max (2*K+Q) 89), (dig (g^2*q) i:ℝ) * (-(N*lack (89/20) (i*(1/20)))) ≤
      excess 89 (g^2*q) 0 := by
    rw [excess_eq, zero_add, Nat.cast_sum,
      ← Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right (2*K+Q) 89)) fun i _ hi => ?_]
    · refine Finset.sum_le_sum fun i hi => ?_
      have hi := Finset.mem_range.mp hi
      rw [Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (weight_le _)) (Nat.cast_nonneg _)
      have : (i:ℝ) ≤ 89 := by exact_mod_cast hi.le
      rw [Nat.cast_sub hi.le, lack, min_eq_right (by linarith)]
      push_cast
      rw [show ((i:ℝ)*(1/20) - 89/20)/3 = -((89-i)/60) by ring]; ring
    · have : (89:ℝ) ≤ i := by exact_mod_cast not_lt.mp fun h => hi (Finset.mem_range.mpr h)
      rw [lack, min_eq_left (by linarith)]; simp
  have h3 : (N:ℝ)^3 * loss (89/20) j * N ≤ excess 89 (g^2*q) 0 := by
    refine le_trans ?_ h2
    rw [loss, integral_neg]
    have := mul_le_mul_of_nonneg_right h1 hN.le
    simp only [mul_neg, Finset.sum_neg_distrib, neg_mul]
    refine neg_le_neg (le_of_eq_of_le ?_ this)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : (excess 89 (g^2*q) 0:ℝ) ≤ N^3 * (excess 89 (g^2*q) 0 / N^3 + 1 : ℕ) := by
    exact_mod_cast (Nat.lt_mul_div_succ _ (pow_pos N_pos 3)).le
  refine le_of_mul_le_mul_left ?_ (pow_pos hN 3)
  linarith

theorem step_moment {t A u c m : ℝ} {j : ℕ} (hu : moment t j ≤ ENNReal.ofReal u)
    (hm : √3 * exp (-(t/3)) ≤ m) (hc : loss t j ≤ c) (hu0 : 0 ≤ u) (hc0 : 0 ≤ c) (hA : m*u^2 + c ≤ A) :
    moment t (j+1) ≤ ENNReal.ofReal A := by
  have hm0 : 0 ≤ m := le_trans (by positivity) hm
  rw [moment_succ]
  calc _ ≤ ENNReal.ofReal m * ENNReal.ofReal u^2 + ENNReal.ofReal c := by gcongr
    _ = ENNReal.ofReal (m*u^2+c) := by
      rw [← ENNReal.ofReal_pow hu0, ← ENNReal.ofReal_mul hm0, ← ENNReal.ofReal_add (by positivity) hc0]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hA

theorem run_bounded {K Q q C r : ℕ} {z : ℕ → ℕ} (hC : 0 < C) (hK : K = C+1) (hq : Law Q q z)
    (hr : 2*K + Q ≤ 89+1+(C-1)+r) (hz : SquareBelow Mono (1/20) Q z) (J : ℕ) : ∀ (g u j : ℕ) (e : ℕ → ℕ),
    Law K g e → GainBelow Mono (1/20) (89/20) K e j → moment (89/20) j ≤ ENNReal.ofReal (u/N) →
    upperRun q C r J g u = true → Bounded (89/20) := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr N_pos
  have hm : √3 * exp (-((89/20:ℝ)/3)) ≤ rootMass/N := by
    rw [le_div_iff₀ hN]; linarith [rootMass_le]
  induction J with
  | zero =>
    intro g u j e hg he hu h
    rw [upperRun, force_eq, Bool.and_eq_true] at h
    set c := excess 89 (g^2*q) 0 / N^3 + 1
    have a1 : 4*(rootMass:ℝ)*c ≤ N^2 := by exact_mod_cast Nat.le_of_ble_eq_true h.1
    have a2 : 2*(rootMass:ℝ)*u ≤ N^2 := by exact_mod_cast Nat.le_of_ble_eq_true h.2
    have m0 : (0:ℝ) < rootMass := by exact_mod_cast (by decide : 0 < rootMass)
    refine bounded_moment (J := j) (M := N/(2*rootMass)) fun k => ?_
    induction k with
    | zero =>
      refine hu.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_div_iff₀ hN (by positivity)]; nlinarith
    | succ k ih =>
      have hl := loss_le hg hq hz (he.later (mono_tests _) k)
      refine step_moment (c := c/N) ih hm ?_ (by positivity) (by positivity) ?_
      · rw [le_div_iff₀ hN, mul_comm]; exact hl
      · have : (c:ℝ)/N ≤ N/(4*rootMass) := by rw [div_le_div_iff₀ hN (by positivity)]; nlinarith
        have e1 : (rootMass:ℝ)/N*(N/(2*rootMass))^2 = N/(4*rootMass) := by field_simp; norm_num
        have e2 : (N:ℝ)/(2*rootMass) = N/(4*rootMass) + N/(4*rootMass) := by field_simp; norm_num
        rw [e1, e2]; linarith
  | succ J ih =>
    intro g u j e hg he hu h
    rw [upperRun, force_eq, force_eq] at h
    obtain ⟨e', h1, h2⟩ := step_below (by norm_num) (mono_tests (89/20)) (by norm_num) hC hK hg hq hr hz he
    refine ih _ _ (j+1) e' h1 h2 ?_ h
    have hl := loss_le hg hq hz he
    set c := excess 89 (g^2*q) 0 / N^3 + 1
    refine step_moment (c := c/N) hu hm (by rw [le_div_iff₀ hN, mul_comm]; exact hl) (by positivity) (by positivity) ?_
    have h4 : (rootMass:ℝ)*u^2 ≤ N^2 * (rootMass*u^2/N^2 + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_mul_div_succ (rootMass*u^2) (pow_pos N_pos 2)).le
    rw [Nat.cast_add _ c, add_div]
    refine add_le_add ?_ le_rfl
    rw [show (rootMass:ℝ)/N*(u/N)^2 = rootMass*u^2/N^2/N by field_simp]
    gcongr
    rwa [div_le_iff₀' (by positivity)]

theorem bounded_of_run {l : List ℕ} {J : ℕ} (hs : l.sum ≤ N) (hl : l.length = 499)
    (hm : every upTest 1 l = true) (hrun : upperRun (pack ((N - l.sum) :: l)) 400 813 J N N = true) :
    Bounded (89/20) := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr N_pos
  have hq := pack_law (l := (N - l.sum) :: l) (by rw [List.sum_cons]; exact Nat.sub_add_cancel hs)
  have hz := up_below hs hm
  rw [List.length_cons, hl] at hq
  rw [hl] at hz
  refine run_bounded (K := 401) (by norm_num) (by norm_num) hq (by norm_num) hz J N N 0 _
    (start_law (by norm_num)) (start_below _ _ (by norm_num)) ?_ hrun
  simp [moment, gain, div_self hN.ne']

theorem low_unbounded : ¬Bounded (17/4) :=
  unbounded_of_run low_sum (by decide +kernel) low_mass low_run

theorem up_bounded : Bounded (89/20) :=
  bounded_of_run up_sum (by decide +kernel) up_mass up_run

end Grid

/-- **The critical price for pure noise is above 4.25 and at most 4.45.** -/
theorem critical_bounds : 17/4 < critical ∧ critical ≤ 89/20 := by
  have h := bounded_critical ⟨_, Grid.up_bounded⟩
  exact ⟨lt_of_not_ge fun hc => Grid.low_unbounded ((h _).mpr hc), (h _).mp Grid.up_bounded⟩

end OracleCount.PricedTree
