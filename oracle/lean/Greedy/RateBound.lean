import Greedy.RateMean
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The rate under the condition of one good cut

If f is a Lipschitz density on the line, restricted to [0,1], and in every bin one noiseless cut takes a
fixed share of the bias, then greedy splitting from one bin has loss of order n^(-2/3). The bound is a
function of the sample alone, so it holds for all ways to break ties at once.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
noncomputable section
namespace GreedyStuck

variable {f g : ℝ → ℝ}

/-- The loss of every greedy rule is below one function of the sample with mean at most v. -/
def MeanBound (f : ℝ → ℝ) (n : ℕ) (v : ℝ) : Prop :=
  ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧ Integrable K (iidLaw (densLaw f) n) ∧
    (∫ X, K X ∂iidLaw (densLaw f) n) ≤ v ∧
    ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ pick : Rule (List.ofFn X), Greedy f pick → treeLoss f pick ≤ K X

/-- Geometric levels with N levels per halving of the width. -/
theorem exists_ratio {κ : ℝ} (hκ : 0 < κ) :
    ∃ q : ℝ, ∃ N : ℕ, 0 < N ∧ 0 < q ∧ q ≤ 1 ∧ 1 - κ/2 ≤ q ∧ q^N = 1/8 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/8 by norm_num)
    (show 1 - κ/2 < 1 by linarith)
  have hN0 : N ≠ 0 := by rintro rfl; norm_num at hN
  have e : (((1:ℝ)/8)^((N:ℝ)⁻¹))^N = 1/8 := Real.rpow_inv_natCast_pow (by norm_num) hN0
  refine ⟨((1:ℝ)/8)^((N:ℝ)⁻¹), N, Nat.pos_of_ne_zero hN0, by positivity,
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity), ?_, e⟩
  exact le_of_pow_le_pow_left₀ hN0 (by positivity) (hN.le.trans_eq e.symm)

theorem sum_levels {N : ℕ} (hN : 0 < N) (J : ℕ) :
    ∑ m ∈ Finset.range (N*J), (2:ℝ)^(m/N) ≤ N * 2^J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    have : ∑ i ∈ Finset.range N, (2:ℝ)^((N*J+i)/N) = N * 2^J := by
      rw [Finset.sum_congr rfl fun i hi => by
        rw [Nat.mul_add_div hN, Nat.div_eq_of_lt (Finset.mem_range.mp hi), add_zero]]
      simp
    rw [this, pow_succ]; linarith

theorem root_err (hD : Dens f g) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ X ∂iidLaw (densLaw f) n, err f (left (List.ofFn X)) (right (List.ofFn X)) = 0 := by
  filter_upwards [hD.reg n] with X hX
  have h1 : (right (List.ofFn X)).k = n := by
    change List.countP (fun y => y ≤ 1) (List.ofFn X) = n
    rw [countP_card, Finset.filter_true_of_mem fun i _ => (hX.mem i).2.le]; simp
  have h2 : (left (List.ofFn X)).k = 0 := by
    change List.countP (fun y => y < 0) (List.ofFn X) = 0
    rw [countP_card, Finset.filter_false_of_mem fun i _ => (hX.mem i).1.le.not_gt]; simp
  have h3 : (n:ℝ) ≠ 0 := by positivity
  rw [err, h1, h2, List.length_ofFn]
  change _ - ∫ x in (0:ℝ)..1, f x = 0
  rw [hD.mass]; simp [h3]

theorem depth_zero (hD : Dens f g) {L : ℝ} (hL : ∀ x y, |f x - f y| ≤ L * |x - y|) {X : List ℝ}
    (pick : Rule X) (h : err f (left X) (right X) = 0) : treeLoss f pick ≤ L^2 := by
  refine (treeLoss_le f pick 0).trans ?_
  have h1 := loss_nil hD.cont (f := f) (l := left X) (r := right X) zero_lt_one
  have h2 := bias_le hL hD.cont zero_lt_one
  rw [h] at h1
  change loss f _ [] _ ≤ _
  rw [h1]
  change bias f 0 1 + _ ≤ _
  simpa using h2

theorem rate_core (hD : Dens f g) {L κ : ℝ} (hL1 : 1 ≤ L)
    (hL : ∀ x y, |f x - f y| ≤ L * |x - y|) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hO : OneCut f κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → MeanBound f n (C * (n:ℝ)^(-(2/3):ℝ)) := by
  have hL0 : 0 < L := by linarith
  obtain ⟨q, N, hN, hq0, hq1, hq, hqN⟩ := exists_ratio hκ
  obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one (show 0 < (κ/2)^3/512 by positivity)
    (show (1:ℝ)/8 < 1 by norm_num)
  obtain ⟨F, hF⟩ : ∃ F, ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F := by
    obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
      hD.cont.continuousOn
    exact ⟨f y, fun x hx => hy hx⟩
  set B := 2^j₀ * (2*L) with hB
  obtain ⟨C, hC, hP⟩ := potential_mean hD hF (show 0 < B by positivity)
  set C₁ := 2/κ*C + 2 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨L^2 + 1 + C₁ * 2^j₀ * N * (2*L), by positivity, fun n hn => ?_⟩
  have := hD.prob
  have hn0 : (0:ℝ) < n := by positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rcases (Nat.succ_le_of_lt hn).eq_or_lt with rfl | hn2
  · refine ⟨fun _ => L^2, measurable_const, fun _ => by positivity, integrable_const _, ?_, ?_⟩
    · rw [integral_const]
      simp only [probReal_univ, one_smul, Nat.cast_one, Real.one_rpow, mul_one]
      have : 0 ≤ C₁ * 2^j₀ * N * (2*L) := by positivity
      linarith
    · filter_upwards [root_err hD one_pos] with X hX pick _
      exact depth_zero hD hL pick hX
  -- the number of halvings J, with 2^J of order n^(1/3)
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J : ℕ, L^2 * n ≤ 8^J ∧ (8:ℝ)^J ≤ 8*(L^2*n) := by
    have h1 : 1 ≤ L^2 * n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) hn1
    obtain ⟨k, h2, h3⟩ := exists_nat_pow_near h1 (show (1:ℝ) < 8 by norm_num)
    exact ⟨k+1, h3.le, by rw [pow_succ]; linarith⟩
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow hn1 (by norm_num)
  have hT3 : T^3 = n := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hTn : T ≤ n := by rw [← hT3]; exact le_self_pow₀ hT1 (by norm_num)
  have hJT : (2:ℝ)^J ≤ 2*L*T := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    calc ((2:ℝ)^J)^3 = 8^J := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ 8*(L^2*n) := hJ2
      _ ≤ 8*(L^3*n) := by gcongr; norm_num
      _ = (2*L*T)^3 := by rw [mul_pow, mul_pow, hT3]; ring
  set M := N*J with hM
  let j (m : ℕ) : ℕ := m/N + j₀
  have hj (m : ℕ) (hm : m < M) : (2:ℝ)^(j m) ≤ B*n := by
    have h1 : m/N ≤ J := (Nat.div_lt_of_lt_mul hm).le
    calc (2:ℝ)^(j m) = 2^j₀ * 2^(m/N) := by rw [← pow_add, add_comm]
      _ ≤ 2^j₀ * 2^J := by gcongr; norm_num
      _ ≤ 2^j₀ * (2*L*n) := by gcongr; exact hJT.trans (by gcongr)
      _ = _ := by rw [hB]; ring
  choose! P p1 p2 p3 p4 p5 using fun m (hm : m < M) => hP n hn2 (j m) (hj m hm)
  let c (m : ℕ) : ℝ := 1/n / (1/2^(j m+1))
  have hc (m : ℕ) : 0 ≤ c m := by unfold c; positivity
  have hmem {m : ℕ} (hm : m ∈ Finset.range M) : m < M := Finset.mem_range.mp hm
  have i1 (m : ℕ) (hm : m ∈ Finset.range M) : Integrable (fun X => 2/κ * P m X + c m)
      (iidLaw (densLaw f) n) := ((p3 m (hmem hm)).const_mul _).add (integrable_const _)
  refine ⟨fun X => 1/n + ∑ m ∈ Finset.range M, (2/κ * P m X + c m), ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.measurable_fun_sum _ fun m hm =>
      ((p1 m (hmem hm)).const_mul _).add_const _).const_add _
  · intro X
    refine add_nonneg (by positivity) (Finset.sum_nonneg fun m hm => ?_)
    have := p2 m (hmem hm) X
    have := hc m
    positivity
  · exact (integrable_const _).add (integrable_finsetSum _ i1)
  · rw [integral_add (integrable_const _) (integrable_finsetSum _ i1), integral_const,
      integral_finsetSum _ i1]
    simp only [probReal_univ, one_smul]
    have h1 : ∀ m ∈ Finset.range M, (∫ X, (2/κ * P m X + c m) ∂iidLaw (densLaw f) n) ≤
        C₁ * 2^j₀ / n * 2^(m/N) := by
      intro m hm
      rw [integral_add ((p3 m (hmem hm)).const_mul _) (integrable_const _), integral_const,
        integral_const_mul]
      simp only [probReal_univ, one_smul]
      calc _ ≤ 2/κ * (C * 2^(j m)/n) + c m :=
            add_le_add (mul_le_mul_of_nonneg_left (p4 m (hmem hm)) (by positivity)) le_rfl
        _ = _ := by
          simp only [c, j, hC₁, pow_add]; field_simp
    have h2 : 1/(n:ℝ) + C₁ * 2^j₀ / n * (N * (2*L*T)) ≤
        (L^2 + 1 + C₁ * 2^j₀ * N * (2*L)) * (T/n) := by
      have h3 : 1/(n:ℝ) ≤ T/n := by gcongr
      have h4 : 0 ≤ L^2 * (T/n) := by positivity
      calc _ ≤ T/n + C₁ * 2^j₀ / n * (N * (2*L*T)) := by gcongr
        _ = (1 + C₁ * 2^j₀ * N * (2*L)) * (T/n) := by ring
        _ ≤ _ := by linarith
    have h5 : (n:ℝ)^(-(2/3):ℝ) = T/n := by
      rw [hT, show (-(2/3):ℝ) = 1/3 - 1 by norm_num, Real.rpow_sub hn0, Real.rpow_one]
    rw [h5]
    refine le_trans (add_le_add le_rfl ((Finset.sum_le_sum h1).trans ?_)) h2
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_levels hN J).trans (by gcongr)) (by positivity)
  · have h1 : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ m, m < M → ∃ A : ℝ → ℝ, Monotone A ∧
        Pays f (List.ofFn X) (1/2^(j m+1)) A ∧ A 1 - A 0 ≤ P m X :=
      ae_all_iff.mpr fun m => by
        by_cases hm : m < M
        · filter_upwards [p5 m hm] with X hX _ using hX
        · exact ae_of_all _ fun X h => absurd h hm
    filter_upwards [h1, root_err hD hn] with X hX hr pick hg
    choose! A a1 a2 a3 using hX
    have key := descent hg hD.cont (M := M) (e := 1/n) (σ := fun m => 1/2^(j m+1)) (A := A) hL0 hL
      hκ hκ1 hO hq (by positivity) ?_ (fun m => by positivity) ?_ a2 a1 M 0 (zero_add M) M le_rfl
      (left (List.ofFn X)) (right (List.ofFn X)) le_rfl zero_lt_one le_rfl ?_
    · refine (treeLoss_le f pick M).trans (key.trans ?_)
      rw [hr, zero_pow two_ne_zero, zero_div, zero_add, Finset.range_eq_Ico]
      refine add_le_add le_rfl (Finset.sum_le_sum fun m hm => ?_)
      have hm' := (Finset.mem_Ico.mp hm).2
      change level κ (1/n) _ A m 1 - level κ (1/n) _ A m 0 ≤ _
      have h2 := mul_le_mul_of_nonneg_left (a3 m hm') (by positivity : 0 ≤ 2/κ)
      unfold level
      simp only [mul_one, mul_zero, add_zero, c]
      linarith
    · rw [hM, pow_mul, hqN, one_div_pow, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) hn0]
      linarith
    · intro m hm s hs h2
      by_contra! h3
      have h4 : ((1:ℝ)/8)^(m/N+1) ≤ q^(m+1) := by
        rw [← hqN, ← pow_mul]
        refine pow_le_pow_of_le_one hq0.le hq1 ?_
        have h5 := Nat.lt_div_mul_add hN (a := m)
        have h6 : N*(m/N+1) = m/N*N + N := by ring
        omega
      have h5 : s^3 ≤ ((1:ℝ)/8)^(j m+1) := by
        refine (pow_le_pow_left₀ hs.le h3 3).trans_eq ?_
        rw [← one_div_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
      have h6 : ((1:ℝ)/8)^(j m+1) = (1/8)^j₀ * (1/8)^(m/N+1) := by
        rw [← pow_add]; congr 1; simp only [j]; omega
      have h7 : ((1:ℝ)/8)^j₀ * (1/8)^(m/N+1) ≤ (κ/2)^3/512 * q^(m+1) := by gcongr
      linarith
    · have := bias_le hL hD.cont zero_lt_one
      change bias f 0 1 ≤ _
      simpa using this

end GreedyStuck
