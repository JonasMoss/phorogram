import Greedy.RateWindow

/-!
# The mean of the potential

For windows down to width 2^(-j) the potential has mean increment of order 2^j/n over [0,1].
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
noncomputable section
namespace GreedyStuck

variable {f g : ℝ → ℝ}

theorem sum_scales (k : ℕ) :
    ∑ b ∈ Finset.range (k+1), (2:ℝ)^b * (3/2)^(k-b) ≤ 4 * 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : ∑ b ∈ Finset.range (k+1), (2:ℝ)^b * (3/2)^(k+1-b) =
        3/2 * ∑ b ∈ Finset.range (k+1), (2:ℝ)^b * (3/2)^(k-b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)), pow_succ]; ring
    rw [this, Nat.sub_self, pow_zero, pow_succ]
    linarith

theorem sum_two_pow (j : ℕ) : ∑ k ∈ Finset.range (j+1), (2:ℝ)^k ≤ 2 * 2^j := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [Finset.sum_range_succ, pow_succ]; linarith

/-- An upper bound for six times the increment of the potential over [0,1]. -/
def total (n : ℝ) (K : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  6 * ∑ k ∈ Finset.range (j+1), ∑ b ∈ Finset.range (k+1), 4 * 2^k * 2^b *
    (theta n k b + ∑ i ∈ Finset.range (2^k), K k i / (n^4 * theta n k b) * (3/2^b))

theorem pot_total {n : ℝ} (hn : 0 < n) {K : ℕ → ℕ → ℝ} (hK : ∀ k i, 0 ≤ K k i) (j : ℕ) :
    6 * pot n K j 1 - 6 * pot n K j 0 ≤ total n K j := by
  rw [← mul_sub, pot, pot, total, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun b hb => ?_
  have hθ := theta_pos hn k b
  unfold term
  rw [← mul_sub, mul_one, mul_zero, zero_add, add_sub_assoc, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
    (by positivity)
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hK k i) (by positivity))
  have h1 : (1:ℝ)/2^k ≤ 1/2^b := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)))
  have h2 : (0:ℝ) < 1/2^b := by positivity
  have h3 : (0:ℝ) < 1/2^k := by positivity
  have h4 : ((i:ℝ)+1)/2^k = i/2^k + 1/2^k := by ring
  refine (clamp_le (by linarith) _ _).trans ?_
  rw [h4, show (3:ℝ)/2^b = 3*(1/2^b) by ring]
  linarith

/-- The mean of one summand, when the windows have fourth moments S (n/2^k)^2. -/
theorem summand_le {n S : ℝ} (hn : 0 < n) (hS : 0 ≤ S) {k b : ℕ} (hb : b ≤ k) :
    4 * 2^k * 2^b * (theta n k b + 2^k * (S * (n/2^k)^2 / (n^4 * theta n k b) * (3/2^b))) ≤
      (4 + 12*S)/n * (2^b * (3/2)^(k-b)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [theta, Nat.add_sub_cancel_left]
  have h1 : (2:ℝ)^d ≤ (3/2)^d * (3/2)^d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have e : 4 * 2^(b+d) * 2^b * ((3/2)^d/(2^(b+d)*n) +
      2^(b+d) * (S * (n/2^(b+d))^2 / (n^4 * ((3/2)^d/(2^(b+d)*n))) * (3/2^b))) =
      4/n * (2^b * (3/2)^d) + 12*S/n * (2^b * (2^d/(3/2)^d)) := by
    rw [pow_add]; field_simp; ring
  have h2 : (2:ℝ)^d/(3/2)^d ≤ (3/2)^d := by rwa [div_le_iff₀ (by positivity)]
  rw [e, add_div, add_mul]
  gcongr

theorem potential_mean (hD : Dens f g) {F B : ℝ} (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ j : ℕ, (2:ℝ)^j ≤ B * n →
      ∃ P : (Fin n → ℝ) → ℝ, Measurable P ∧ (∀ X, 0 ≤ P X) ∧ Integrable P (iidLaw (densLaw f) n) ∧
        (∫ X, P X ∂iidLaw (densLaw f) n) ≤ C * 2^j / n ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, ∃ A : ℝ → ℝ, Monotone A ∧
          Pays f (List.ofFn X) (1/2^(j+1)) A ∧ A 1 - A 0 ≤ P X := by
  obtain ⟨M, hM, h⟩ := window_cuts
  have hF0 : 0 ≤ F := (hD.nonneg 0).trans (hF 0 ⟨le_rfl, zero_le_one⟩)
  set S := M * (2*F+B)^2 with hSdef
  have hS : 0 ≤ S := by positivity
  refine ⟨48*(4+12*S), by positivity, fun n hn j hj => ?_⟩
  have := hD.prob
  have hn0 : (0:ℝ) < n := by positivity
  have hK : ∀ k i : ℕ, ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧
      Integrable K (iidLaw (densLaw f) n) ∧ (k ≤ j → i < 2^k →
        (∫ X, K X ∂iidLaw (densLaw f) n) ≤ S * (n/2^k)^2 ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r : Cut (List.ofFn X), (i:ℝ)/2^k ≤ l.x → l.x ≤ r.x →
          r.x ≤ (i+2)/2^k → r.x ≤ 1 → (n * err f l r)^4 ≤ K X) := by
    intro k i
    by_cases hki : k ≤ j ∧ i < 2^k
    · obtain ⟨hk, hi⟩ := hki
      have hP : (0:ℝ) < 2^k := by positivity
      have hp1 : (i:ℝ)/2^k ≤ 1 := by
        rw [div_le_one hP]; exact_mod_cast hi.le
      have hpq : (i:ℝ)/2^k ≤ min 1 (((i:ℝ)+2)/2^k) :=
        le_min hp1 ((div_le_div_iff_of_pos_right hP).mpr (by linarith))
      obtain ⟨K, k1, k2, k3, k4, k5⟩ := h f g hD n hn (i/2^k) (min 1 (((i:ℝ)+2)/2^k)) (by positivity)
        hpq (min_le_left _ _)
      refine ⟨K, k1, k2, k3, fun _ _ => ⟨k4.trans ?_, ?_⟩⟩
      · rw [hSdef, mul_assoc, ← mul_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (mul_nonneg hn0.le
          (sub_nonneg.mpr (hD.mono hpq))) zero_le_one) ?_ 2) (by linarith)
        have h1 : prim f (min 1 (((i:ℝ)+2)/2^k)) - prim f (i/2^k) ≤ F * (2/2^k) := by
          rw [prim_sub hD.cont]
          have := intervalIntegral.integral_mono_on (μ := volume) hpq (hD.cont.intervalIntegrable _ _)
            intervalIntegrable_const (fun x hx => hF x
              ⟨(by positivity : (0:ℝ) ≤ i/2^k).trans hx.1, hx.2.trans (min_le_left _ _)⟩)
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
          refine this.trans (mul_le_mul_of_nonneg_left ?_ hF0)
          have h2 := min_le_right 1 (((i:ℝ)+2)/2^k)
          rw [add_div] at h2
          rw [add_div]; linarith
        have h2 : 1 ≤ B * (n/2^k) := by
          rw [← mul_div_assoc, one_le_div hP]
          exact (pow_le_pow_right₀ (by norm_num) hk).trans hj
        have h3 := mul_le_mul_of_nonneg_left h1 hn0.le
        calc _ ≤ n * (F * (2/2^k)) + B * (n/2^k) := add_le_add h3 h2
          _ = _ := by ring
      · filter_upwards [k5] with X hX l r h1 h2 h3 h4
        exact hX l r h1 h2 (le_min h4 h3)
    · exact ⟨fun _ => 0, measurable_const, fun _ => le_rfl, integrable_zero _ _ _,
        fun h1 h2 => absurd ⟨h1, h2⟩ hki⟩
  choose K k1 k2 k3 k4 using hK
  have hθ (k b : ℕ) := theta_pos hn0 k b
  have i1 (k b i : ℕ) : Integrable (fun X => K k i X / (n^4 * theta n k b) * (3/2^b))
      (iidLaw (densLaw f) n) := ((k3 k i).div_const _).mul_const _
  have i2 (k b : ℕ) : Integrable (fun X => 4 * 2^k * 2^b * (theta n k b +
      ∑ i ∈ Finset.range (2^k), K k i X / (n^4 * theta n k b) * (3/2^b))) (iidLaw (densLaw f) n) :=
    ((integrable_const _).add (integrable_finsetSum _ fun i _ => i1 k b i)).const_mul _
  refine ⟨fun X => total n (fun k i => K k i X) j, ?_, ?_, ?_, ?_, ?_⟩
  · unfold total
    exact (Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun b _ =>
      ((Finset.measurable_fun_sum _ fun i _ => ((k1 k i).div_const _).mul_const _).const_add
        _).const_mul _).const_mul _
  · intro X
    have := hθ
    have := fun k i => k2 k i X
    unfold total
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (by positivity) (add_nonneg (hθ k b).le (Finset.sum_nonneg fun i _ =>
        mul_nonneg (div_nonneg (k2 k i X) (mul_nonneg (by positivity) (hθ k b).le))
          (by positivity))))
  · exact (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ => i2 k b).const_mul _
  · unfold total
    rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ => i2 k b]
    have h1 : ∀ k ∈ Finset.range (j+1), (∫ X, ∑ b ∈ Finset.range (k+1), 4 * 2^k * 2^b * (theta n k b +
        ∑ i ∈ Finset.range (2^k), K k i X / (n^4 * theta n k b) * (3/2^b)) ∂iidLaw (densLaw f) n) ≤
        (4+12*S)/n * (4 * 2^k) := by
      intro k hk
      have hk' : k ≤ j := by have := Finset.mem_range.mp hk; omega
      rw [integral_finsetSum _ fun b _ => i2 k b]
      refine le_trans (Finset.sum_le_sum fun b hb => ?_) ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left (sum_scales k) (by positivity)))
      refine le_trans ?_ (summand_le hn0 hS (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)))
      rw [integral_const_mul, integral_add (integrable_const _)
        (integrable_finsetSum _ fun i _ => i1 k b i), integral_const,
        integral_finsetSum _ fun i _ => i1 k b i]
      simp only [probReal_univ, one_smul]
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
      have h2 : ∀ i ∈ Finset.range (2^k), (∫ X, K k i X / (n^4 * theta n k b) * (3/2^b)
          ∂iidLaw (densLaw f) n) ≤ S * (n/2^k)^2 / (n^4 * theta n k b) * (3/2^b) := by
        intro i hi
        have := hθ k b
        rw [integral_mul_const, integral_div]
        have := (k4 k i hk' (Finset.mem_range.mp hi)).1
        gcongr
      refine (Finset.sum_le_card_nsmul _ _ _ h2).trans_eq ?_
      rw [Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (by norm_num)).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h3 := mul_le_mul_of_nonneg_left (sum_two_pow j) (by positivity : 0 ≤ 24*((4+12*S)/n))
    refine le_of_eq_of_le (by ring) (h3.trans_eq (by ring))
  · have h1 : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ k i : ℕ, k ≤ j → i < 2^k →
        ∀ l r : Cut (List.ofFn X), (i:ℝ)/2^k ≤ l.x → l.x ≤ r.x →
          r.x ≤ (i+2)/2^k → r.x ≤ 1 → (n * err f l r)^4 ≤ K k i X :=
      ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => by
        by_cases hki : k ≤ j ∧ i < 2^k
        · filter_upwards [(k4 k i hki.1 hki.2).2] with X hX _ _ using hX
        · exact ae_of_all _ fun X h1 h2 => absurd ⟨h1, h2⟩ hki
    filter_upwards [h1] with X hX
    have hW : Windows f (List.ofFn X) n (fun k i => K k i X) j := fun k hk i hi =>
      ⟨k2 k i X, hX k i hk hi⟩
    exact ⟨fun x => 6 * pot n (fun k i => K k i X) j x,
      fun x y hxy => mul_le_mul_of_nonneg_left (pot_mono hn0 hW hxy) (by norm_num),
      pot_pays hD.cont hn0 hW, pot_total hn0 (fun k i => k2 k i X) j⟩

end GreedyStuck
