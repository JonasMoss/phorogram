import PrunedTree.RoughMax

/-! # One logarithm less for p > 2/3

The price of all cuts is at most the price of the leaves (`down_price`), and that is at most a multiple of the integral
of the maximal function `peak`. So the number of levels does not count, and the factor log n of `rough_tree` goes away.
The written argument is in the proof of Theorem 10, part 2, of `oracle/entries/roughness.md`. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good
open SquareRisk (QDens)
open RoughRisk (RoughLE)

variable {f : ℝ → ℝ} {n J : ℕ} {p W s : ℝ}

/-- The price of a half is at most twice the price, and both halves have at least twice the price. -/
theorem price_half (h : QDens f) {j k : ℕ} (hk : k < 2^j) :
    price f n (j+1, 2*k) ≤ 2 * price f n (j,k) ∧ price f n (j+1, 2*k+1) ≤ 2 * price f n (j,k) ∧
      2 * price f n (j,k) ≤ price f n (j+1, 2*k) + price f n (j+1, 2*k+1) := by
  have h1 := mass_nonneg (fun x _ => h.nonneg x) (show 2*k < 2^(j+1) by rw [pow_succ]; omega)
  have h2 := mass_nonneg (fun x _ => h.nonneg x) (show 2*k+1 < 2^(j+1) by rw [pow_succ]; omega)
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have a1 : 0 ≤ 2^(j+1) * (mass f (j+1, 2*k) * Real.log n / n) := by positivity
  have a2 : 0 ≤ 2^(j+1) * (mass f (j+1, 2*k+1) * Real.log n / n) := by positivity
  have a3 : 0 ≤ 2^(j+1) * (Real.log n^2 / n^2) := by positivity
  have e : 2 * price f n (j,k) = 2^(j+1) * (mass f (j+1, 2*k) * Real.log n / n) +
      2^(j+1) * (mass f (j+1, 2*k+1) * Real.log n / n) + 2^(j+1) * (Real.log n^2 / n^2) := by
    simp only [price]; rw [mass_split h.int_one hk, pow_succ]; ring
  simp only [e]
  simp only [price, mul_add]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- An interval whose parent is cut. -/
theorem reach_le (h : QDens f) (hs : Real.log n / n = s) (h0 : 0 < s) {j k : ℕ} (hj : j < J)
    (hk : k ∈ reach f n (j+1)) : price f n (j+1,k) ≤ 8 * s^(2/3:ℝ) * mass (peak f J) (j+1,k) := by
  obtain ⟨h1, h2⟩ := mem_filter.mp hk
  have hk2 := mem_range.mp (cuts_sub j h2)
  have h3 := price_cut h hk2 hs h0 (cuts_lt h2)
  have h4 : price f n (j+1,k) ≤ 2 * price f n (j,k/2) := by
    obtain ⟨a, b, -⟩ := price_half h (n := n) hk2
    rcases Nat.mod_two_eq_zero_or_one k with hm | hm
    · rwa [show 2*(k/2) = k by omega] at a
    · rwa [show 2*(k/2)+1 = k by omega] at b
  have h5 : steep f (j,k/2) * (2^(j+1))⁻¹ ≤ mass (peak f J) (j+1,k) := by
    have hi : IntegrableOn (peak f J) (cell (j+1,k)) := peak_int.mono_set (cell_sub (mem_range.mp h1))
    have hv : volume (cell (j+1,k)) ≠ ⊤ := by rw [cell_vol]; exact ENNReal.ofReal_ne_top
    have hx (x) (hx : x ∈ cell (j+1,k)) : steep f (j,k/2) ≤ peak f J x :=
      steep_le_peak hj.le (by simpa using cell_up j 1 k hx)
    have := setIntegral_mono_on (integrableOn_const hv) hi (cell_meas _) hx
    rwa [setIntegral_const, smul_eq_mul, measureReal_def, cell_vol, ENNReal.toReal_ofReal (by positivity), one_div,
      mul_comm] at this
  have e : steep f (j,k/2) * (2^(j+1))⁻¹ = wild f (j,k/2)^(1/3:ℝ) / 2 := by
    rw [steep, pow_succ]; field_simp
  rw [e] at h5
  calc _ ≤ 8 * s^(2/3:ℝ) * (wild f (j,k/2)^(1/3:ℝ) / 2) := by linarith
    _ ≤ _ := by gcongr

/-- **The price of the cuts** is at most the one of the leaves. -/
theorem down_price (h : QDens f) (hs : Real.log n / n = s) (h0 : 0 < s) (hJ : 0 < J) :
    ∑ i ∈ down f n J, price f n i ≤ 8 * s^(2/3:ℝ) * ∫ x in Set.Ioc 0 1, peak f J x := by
  classical
  set g := mass (peak f J) with hg
  have hg0 : ∀ j, ∀ k < 2^j, 0 ≤ g (j,k) := fun j k hk => mass_nonneg (fun x _ => peak_nonneg x) hk
  set r := 8 * s^(2/3:ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hsplit (j : ℕ) : ∑ k ∈ cuts f n j, g (j,k) = ∑ k ∈ reach f n (j+1), g (j+1,k) := by
    rw [reach_sum (fun k => g (j+1,k))]
    exact sum_congr rfl fun k hk => mass_split peak_int (mem_range.mp (cuts_sub j hk))
  have hdbl (j : ℕ) : 2 * ∑ k ∈ cuts f n j, price f n (j,k) ≤ ∑ k ∈ reach f n (j+1), price f n (j+1,k) := by
    rw [reach_sum (fun k => price f n (j+1,k)), mul_sum]
    exact sum_le_sum fun k hk => (price_half h (mem_range.mp (cuts_sub j hk))).2.2
  have hc0 (j : ℕ) : 0 ≤ ∑ k ∈ cuts f n j, price f n (j,k) :=
    sum_nonneg fun k hk => price_nonneg h.l2 (mem_range.mp (cuts_sub j hk))
  have key : ∀ m < J, ∑ j ∈ range (m+1), ∑ k ∈ cuts f n j, price f n (j,k) ≤
      ∑ k ∈ reach f n (m+1), price f n (m+1,k) + r * (g (0,0) - ∑ k ∈ reach f n (m+1), g (m+1,k)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h1 : ∑ k ∈ cuts f n 0, g (0,k) ≤ g (0,0) := by
        refine (sum_le_sum_of_subset_of_nonneg (cuts_sub 0) fun k hk _ => hg0 0 k (mem_range.mp hk)).trans ?_
        simp
      rw [hsplit] at h1
      have h2 := mul_nonneg hr0.le (sub_nonneg.mpr h1)
      simp only [zero_add, range_one, sum_singleton] at h2 ⊢
      linarith [hdbl 0, hc0 0]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      rw [sum_range_succ]
      have e1 := sum_filter_add_sum_filter_not (reach f n (m+1)) (fun k => price f n (m+1,k) < rest f (m+1,k))
        (fun k => price f n (m+1,k))
      have e2 := sum_filter_add_sum_filter_not (reach f n (m+1)) (fun k => price f n (m+1,k) < rest f (m+1,k))
        (fun k => g (m+1,k))
      rw [← cuts_eq] at e1 e2
      rw [hsplit (m+1)] at e2
      have h3 : ∑ k ∈ reach f n (m+1) with ¬ price f n (m+1,k) < rest f (m+1,k), price f n (m+1,k) ≤
          r * ∑ k ∈ reach f n (m+1) with ¬ price f n (m+1,k) < rest f (m+1,k), g (m+1,k) := by
        rw [mul_sum]
        exact sum_le_sum fun k hk => reach_le h hs h0 (by omega) (mem_filter.mp hk).1
      have h4 := hdbl (m+1)
      rw [← e2] at h1
      rw [← e1] at h1
      linarith
  obtain ⟨m, rfl⟩ : ∃ m, J = m+1 := ⟨J-1, by omega⟩
  have h1 := key m (Nat.lt_succ_self m)
  have h2 : ∑ k ∈ reach f n (m+1), price f n (m+1,k) ≤ r * ∑ k ∈ reach f n (m+1), g (m+1,k) := by
    rw [mul_sum]; exact sum_le_sum fun k hk => reach_le h hs h0 (Nat.lt_succ_self m) hk
  have e : g (0,0) = ∫ x in Set.Ioc 0 1, peak f (m+1) x := by simp [hg, mass, cell]
  rw [down_sum, ← e]
  linarith

/-- **A tree without the factor log n**, for p > 2/3. -/
theorem power_tree (h : QDens f) (hp : 2/3 < p) (hW : RoughLE (SquareRisk.sq f) p W) (hn : 2 ≤ n) :
    ∃ T, IsTree n T ∧ cost f n T ≤ 84 * (3*p/(3*p-2)) * (1 + W^(1/p)) * (Real.log n / n)^(2/3:ℝ) := by
  obtain ⟨hL, hs, hs1, hL1, -⟩ := rate_facts hn
  have hW0 := order_nonneg hW
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < 3*p-2 := by linarith
  have hn0 : (0:ℝ) < n := by positivity
  set A := 3*p/(3*p-2) with hA
  have hA1 : 1 ≤ A := by rw [hA, one_le_div hp2]; linarith
  set s := Real.log n / n with hsd
  set r := s^(2/3:ℝ) with hrd
  have hr0 : 0 < r := by positivity
  have hsr : s ≤ r := by
    rw [hrd]; nth_rewrite 1 [← Real.rpow_one s]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs1 (by norm_num)
  set J := Nat.log 2 (n^2) + 1 with hJd
  have hn2 : n^2 ≠ 0 := by positivity
  have hJ : ∀ j < J, 2^j ≤ n^2 := fun j hj => Nat.pow_le_of_le_log hn2 (by omega)
  have hJ2 : n^2 < 2^J := Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨down f n J, down_isTree hJ, ?_⟩
  have hU : W^(2/(3*p)) ≤ 1 + W^(1/p) := by
    rcases le_total W 1 with h1 | h1
    · exact (Real.rpow_le_one hW0 h1 (by positivity)).trans (by linarith [Real.rpow_nonneg hW0 (1/p)])
    · have : W^(2/(3*p)) ≤ W^(1/p) := Real.rpow_le_rpow_of_exponent_le h1 (by
        rw [div_le_div_iff₀ (by positivity) hp0]; linarith)
      linarith
  have hU0 : 0 ≤ W^(1/p) := Real.rpow_nonneg hW0 _
  have hP : ∑ i ∈ down f n J, price f n i ≤ 8 * r * (A * (2 * (1 + W^(1/p)))) := by
    refine (down_price h hsd.symm hs (by omega)).trans ?_
    gcongr
    refine (peak_integral hp hW).trans ?_
    gcongr; linarith
  have hB : ∑ k ∈ reach f n J, rest f (J,k) ≤ 3/2 * r * W^(1/p) := by
    have h1 := fine_level h (rough_power hp hW) (reach_sub (f := f) (n := n) J) (d := 1/n) (by positivity) (by
      rw [one_div, inv_pow]; gcongr; exact_mod_cast hJ2.le)
    rw [← Real.rpow_mul hW0, show 2/(3*p)*(3/2) = 1/p by field_simp] at h1
    refine h1.trans ?_
    gcongr
    calc 1/(n:ℝ) ≤ (3/2 * Real.log n) * (1/n) := le_mul_of_one_le_left (by positivity) hL1
      _ = 3/2 * s := by rw [hsd]; ring
      _ ≤ _ := by gcongr
  have h0 : price f n (0,0) ≤ 2 * r := by
    have hm : mass f (0,0) = 1 := by
      have := h.mass
      rw [intervalIntegral.integral_of_le zero_le_one] at this
      simpa [mass, cell] using this
    have e : price f n (0,0) = s + s^2 := by rw [price, hm, hsd]; ring
    rw [e]; nlinarith
  have h1 := down_cost h.l2 (n := n) J
  have h2 : r * (1 + W^(1/p)) ≤ A * (r * (1 + W^(1/p))) := le_mul_of_one_le_left (by positivity) hA1
  have h3 : 0 ≤ r * W^(1/p) := by positivity
  calc _ ≤ 2 * r + 5 * (8 * r * (A * (2 * (1 + W^(1/p))))) + 3/2 * r * W^(1/p) := by linarith
    _ ≤ 80 * (A * (r * (1 + W^(1/p)))) + 4 * (r * (1 + W^(1/p))) := by nlinarith
    _ ≤ 84 * (A * (r * (1 + W^(1/p)))) := by linarith
    _ = _ := by ring

/-- From a tree to the mean loss. -/
theorem absorb_power (hn : 2 ≤ n) {lam c F A U : ℝ} (hlam : 0 ≤ lam) (hU : 0 ≤ U) (hF : F ≤ 1 + U)
    (h : c ≤ 84 * A * (1+U) * (Real.log n / n)^(2/3:ℝ)) :
    100 * lam * c + 32 / n^4 * (1 + F) ≤ (8400 * lam * A + 96) * (1+U) * (Real.log n / n)^(2/3:ℝ) := by
  obtain ⟨hL, hs, hs1, hL1, -⟩ := rate_facts hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hsr : Real.log n / n ≤ (Real.log n / n)^(2/3:ℝ) := by
    nth_rewrite 1 [← Real.rpow_one (Real.log n / n)]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs1 (by norm_num)
  have h4 : 32 / (n:ℝ)^4 ≤ 48 * (Real.log n / n)^(2/3:ℝ) := by
    calc _ ≤ 32 * (1/(n:ℝ)) := by rw [mul_one_div]; gcongr; exact le_self_pow₀ hn1 (by norm_num)
      _ ≤ 32 * ((3/2 * Real.log n) * (1/n)) := by gcongr; exact le_mul_of_one_le_left (by positivity) hL1
      _ = 48 * (Real.log n / n) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ 100 * lam * (84 * A * (1+U) * (Real.log n / n)^(2/3:ℝ)) +
        48 * (Real.log n / n)^(2/3:ℝ) * (2 * (1+U)) := by
        refine add_le_add (by gcongr) ?_
        calc _ ≤ 32 / (n:ℝ)^4 * (2 * (1+U)) := by gcongr; linarith
          _ ≤ _ := by gcongr
    _ = _ := by ring

end OracleCount.PrunedTree.Good
