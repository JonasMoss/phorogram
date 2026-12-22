module

public import GridCounts.VisitedGrid
public import GridCounts.Transfer
public import GridCounts.Order

/-! The upper bound. One integrable variable of mean C n^{4/15} G^{1/5}
bounds the number of bins of every minimizer on the grid, ties included. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

theorem geometric_root (K : ℕ) : ∑ k ∈ Finset.range K, 1/√((2:ℝ)^k) ≤ 4 := by
  have hs : (4/3:ℝ) ≤ √2 := by apply le_sqrt_of_sq_le; norm_num
  have h (k : ℕ) : 1/√((2:ℝ)^k) ≤ (3/4:ℝ)^k := by
    rw [sqrt_eq_rpow,← rpow_natCast_mul (by norm_num),mul_comm,rpow_mul_natCast (by norm_num),
      ← sqrt_eq_rpow,← one_div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine (Finset.sum_le_sum fun k _ => h k).trans ?_
  rw [geom_sum_eq (by norm_num),div_le_iff_of_neg (by norm_num)]
  have : (0:ℝ) ≤ (3/4)^K := by positivity
  linarith

/-- The upper bound for every minimizer at once. The cube T^3 = n fixes T = n^{1/3}. -/
theorem grid_upper_majorant : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (T : ℝ), 16 ≤ T → (n:ℝ) = T^3 → ∀ G : ℕ,
    T ≤ (G:ℝ) → (G:ℝ)^4 ≤ (n:ℝ)^3 →
    ∃ M : (Fin n → ℝ) → ℝ, Integrable M (iidLaw linearLaw n) ∧
      ∫ X, M X ∂iidLaw linearLaw n ≤ C*gridOrder n G ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ B, GridMinimizer X G B → ∀ m g, GridSeq B G m g → (m:ℝ) ≤ M X := by
  obtain ⟨c₀,A,hc₀,hA,hlev⟩ := level_bound
  obtain ⟨A',hA',hvis⟩ := visited_grid
  let c : ℝ := min (1/8) ((c₀/5)^2)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc8 : c ≤ 1/8 := min_le_left _ _
  have hsc : 5*√c ≤ c₀ := by
    have : √c ≤ c₀/5 := by
      rw [sqrt_le_left (by positivity)]; exact min_le_right _ _
    linarith
  refine ⟨1/c^2+3*A+6*A'*(8/c+6),by positivity,?_⟩
  intro n T hT hn G hG hGn
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hq := criticalSize_pos hn1 hG0
  have hq5 := criticalSize_pow (n := n) (G := G)
  have hJT := le_gridOrder hn1 hG0 hT' hn hG
  have hJsq := gridOrder_sq hn1 hG0 hT' hn
  have hdrift := critical_drift hn1 hG0
  have htie := critical_tie hn1 hG0 hGn
  set q := criticalSize n G
  set Jt := gridOrder n G
  have hJ0 : 0 < Jt := by linarith
  by_cases hcq : c*q < 1
  · refine ⟨fun _ => G,integrable_const _,?_,ae_of_all _ fun X B _ m g s => Nat.cast_le.mpr s.le⟩
    have h9 : ∫ _, (G:ℝ) ∂iidLaw linearLaw n = G := by simp
    rw [h9]
    have h1 : (G:ℝ) ≤ T/c^2 := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      have h2 : (G:ℝ)^3 = q^5*n := by rw [hq5]; field_simp
      have h3 : c^6*q^5 ≤ 1 := by
        have h4 : (c*q)^5 ≤ 1 := pow_le_one₀ (by positivity) hcq.le
        calc c^6*q^5 = c*(c*q)^5 := by ring
          _ ≤ 1*1 := mul_le_mul (by linarith) h4 (by positivity) (by norm_num)
          _ = 1 := one_mul _
      rw [h2,hn,div_pow,le_div_iff₀ (by positivity)]
      calc q^5*T^3*(c^2)^3 = (c^6*q^5)*T^3 := by ring
        _ ≤ 1*T^3 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = T^3 := one_mul _
    calc (G:ℝ) ≤ 1/c^2*T := by rw [one_div_mul_eq_div]; exact h1
      _ ≤ 1/c^2*Jt := mul_le_mul_of_nonneg_left hJT (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hJ0.le
        have : 0 ≤ 6*A'*(8/c+6) := by positivity
        linarith
  push Not at hcq
  have hq8 : 8 ≤ q := by nlinarith
  have hG4 : 4*T ≤ (G:ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hG'.le ?_
    have h2 : (G:ℝ)^3 = q^5*n := by rw [hq5]; field_simp
    have h3 : (8:ℝ)^5 ≤ q^5 := by gcongr
    rw [h2,hn,mul_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hGn4 : 4*G ≤ n := by
    by_contra! h
    have h' : (n:ℝ) < 4*G := by exact_mod_cast h
    have h2 : (n:ℝ)^4 < (4*G)^4 := by gcongr
    have h3 : (4096:ℝ) ≤ n := by
      rw [hn]
      calc (4096:ℝ) = 16^3 := by norm_num
        _ ≤ T^3 := by gcongr
    have h4 : (4096:ℝ)*n^3 ≤ n^4 := by
      calc _ ≤ (n:ℝ)*n^3 := by gcongr
        _ = _ := by ring
    have h5 : (0:ℝ) < n^3 := by positivity
    linarith
  let Q := ⌊c*q⌋₊
  have hQ : 0 < Q := Nat.floor_pos.mpr hcq
  have hQle : (Q:ℝ) ≤ c*q := Nat.floor_le (by positivity)
  have hQge : c*q/2 ≤ Q := by
    have h1 := Nat.lt_floor_add_one (c*q)
    have h2 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    change c*q < (Q:ℝ)+1 at h1
    linarith
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  let K := 3*⌈T⌉₊
  have hK1 : (K:ℝ) ≤ 6*T := by
    have := (Nat.ceil_lt_add_one hT'.le).le
    unfold K; push_cast; linarith
  have hKG : G ≤ Q*2^K := by
    have h1 : (T:ℝ) ≤ 2^⌈T⌉₊ := (Nat.le_ceil T).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)
    have h2 : (n:ℝ) ≤ 2^K := by
      unfold K
      rw [hn,mul_comm,pow_mul]
      gcongr
    have h3 : n ≤ 2^K := by exact_mod_cast h2
    calc G ≤ n := by omega
      _ ≤ 1*2^K := by rw [one_mul]; exact h3
      _ ≤ _ := Nat.mul_le_mul_right _ hQ
  have hcond : 2*(√((n:ℝ)/G)/G)*(√(Q:ℝ)*Q*Q) + 3*√(Q:ℝ)/√((n:ℝ)/G) ≤ c₀ := by
    have hs : 0 < √((n:ℝ)/G) := by positivity
    have h1 : √(Q:ℝ) ≤ √c*√q := by rw [← sqrt_mul hc.le]; exact sqrt_le_sqrt hQle
    have h2 : √(Q:ℝ)*Q*Q ≤ √c*(√q*q*q) := by
      calc _ ≤ (√c*√q)*(c*q)*(c*q) := by gcongr
        _ = c^2*(√c*(√q*q*q)) := by ring
        _ ≤ 1*(√c*(√q*q*q)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
        _ = _ := one_mul _
    have h3 : 2*(√((n:ℝ)/G)/G)*(√(Q:ℝ)*Q*Q) ≤ 2*√c := by
      calc _ ≤ 2*(√((n:ℝ)/G)/G)*(√c*(√q*q*q)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2*√c*(√((n:ℝ)/G)/G*(√q*q*q)) := by ring
        _ = _ := by rw [hdrift,mul_one]
    have h4 : √q ≤ √((n:ℝ)/G) := sqrt_le_sqrt htie
    have h5 : 3*√(Q:ℝ)/√((n:ℝ)/G) ≤ 3*√c := by
      rw [div_le_iff₀ hs]
      calc _ ≤ 3*(√c*√q) := by gcongr
        _ ≤ 3*(√c*√((n:ℝ)/G)) := by gcongr
        _ = _ := by ring
    linarith
  obtain ⟨Z,hZ,_,hZm,hZa⟩ := hlev Q K G n hQ hG0 hn1 (by omega) hKG hcond
  have hv (k : ℕ) := hvis n T hT hn G hG4 hGn4 (Q*2^k) (by positivity)
  choose V hV hV0 hVm hVa using hv
  refine ⟨fun X => Z X + 6*∑ k ∈ Finset.range K, V k X,
    hZ.add ((integrable_finsetSum _ fun k _ => hV k).const_mul 6),?_,?_⟩
  · rw [integral_add hZ ((integrable_finsetSum _ fun k _ => hV k).const_mul 6),integral_const_mul,
      integral_finsetSum _ fun k _ => hV k]
    have h1 : A*(1+log n) ≤ 3*A*T := by
      have : log n ≤ 3*(T-1) := by
        rw [hn,log_pow]
        push_cast
        linarith [log_le_sub_one_of_pos hT']
      nlinarith
    have h2 : √(T*G/Q) ≤ 2/c*Jt := by
      rw [sqrt_le_left (by positivity),div_le_iff₀ hQ',← hJsq]
      have h3 : 1 ≤ 2/c := by rw [le_div_iff₀ hc]; linarith
      calc Jt^2*q = (2/c)*Jt^2*(c*q/2) := by field_simp
        _ ≤ (2/c)*Jt^2*Q := mul_le_mul_of_nonneg_left hQge (by positivity)
        _ ≤ (2/c)^2*Jt^2*Q := by
          have : 2/c ≤ (2/c)^2 := by nlinarith
          gcongr
        _ = _ := by ring
    have h3 : ∑ k ∈ Finset.range K, ∫ X, V k X ∂iidLaw linearLaw n ≤ A'*(8/c*Jt+6*T) := by
      calc _ ≤ ∑ k ∈ Finset.range K, A'*(√(T*G/Q)*(1/√((2:ℝ)^k))+1) := by
            refine Finset.sum_le_sum fun k _ => (hVm k).trans (le_of_eq ?_)
            push_cast
            rw [← div_div,sqrt_div (by positivity),mul_one_div]
        _ = A'*(√(T*G/Q)*∑ k ∈ Finset.range K, 1/√((2:ℝ)^k)+K) := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
          simp
        _ ≤ A'*(2/c*Jt*4+6*T) := by
          have := geometric_root K
          have h0 : 0 ≤ ∑ k ∈ Finset.range K, 1/√((2:ℝ)^k) := Finset.sum_nonneg fun _ _ => by positivity
          gcongr
        _ = _ := by ring
    have h4 : A'*(8/c*Jt+6*T) ≤ A'*(8/c+6)*Jt := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hA'
      linarith
    have h5 : 3*A*T ≤ 3*A*Jt := by gcongr
    have h6 : 0 ≤ 1/c^2*Jt := by positivity
    linarith
  · filter_upwards [hZa,ae_all_iff.mpr hVa] with X hX hXV B hB m g s
    have h1 := hX B hB m g s
    have h2 : ((∑ j ∈ Finset.range (m-1), lvl Q K (g j) (g (j+2)) : ℕ):ℝ) ≤
        2*∑ k ∈ Finset.range K, V k X := by
      refine le_trans (Nat.cast_le.mpr (s.level_sum Q K)) ?_
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      linarith [hXV k B hB m g s]
    linarith

end OracleCount
