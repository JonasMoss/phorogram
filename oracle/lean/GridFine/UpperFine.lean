module

public import GridCounts.UpperBound
public import GridFine.StrictChain
public import GridFine.VisitedFine

/-! The upper bound for the smallest count on grids of n^{3/4} to n^2 cells.
A minimizer with the smallest count is strict, and strict chains have no term
for ties. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

/-- One variable of mean C n^{4/15} G^{1/5} bounds the number of bins of every
strict minimizer. -/
theorem strict_majorant : ∃ C N : ℝ, 0 < C ∧ ∀ (n : ℕ) (T : ℝ), 16 ≤ T → N ≤ T → (n:ℝ) = T^3 →
    ∀ G : ℕ, (n:ℝ)^3 ≤ (G:ℝ)^4 → G ≤ n^2 →
    ∃ M : (Fin n → ℝ) → ℝ, Integrable M (iidLaw linearLaw n) ∧
      ∫ X, M X ∂iidLaw linearLaw n ≤ C*gridOrder n G ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ B, GridMinimizer X G B → Strict X B →
        ∀ m g, GridSeq B G m g → (m:ℝ) ≤ M X := by
  obtain ⟨c₀,A,hc₀,hA,hlev⟩ := strict_level_bound
  let c : ℝ := min (1/8) ((c₀/28)^2)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc8 : c ≤ 1/8 := min_le_left _ _
  have hsc : 28*√c ≤ c₀ := by
    have : √c ≤ c₀/28 := by
      rw [sqrt_le_left (by positivity)]; exact min_le_right _ _
    linarith
  let L := ⌈8/c⌉₊
  have hL : 8/c ≤ L := Nat.le_ceil _
  have hL0 : 0 < L := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨A',hA',hvis⟩ := visited_grid_split L hL0
  refine ⟨3*A+6*A'*(8/c+7),1/c^2,by positivity,?_⟩
  intro n T hT hN hn G hGl hGn
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hG4 : 4*T ≤ (G:ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (Nat.cast_nonneg _) (le_trans ?_ hGl)
    rw [hn]
    calc (4*T)^4 = 256*T^4 := by ring
      _ ≤ T^5*T^4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (256:ℝ) ≤ 16^5 := by norm_num
          _ ≤ T^5 := by gcongr
      _ = _ := by ring
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hq := criticalSize_pos hn1 hG0
  have hq5 := criticalSize_pow (n := n) (G := G)
  have hJT := le_gridOrder hn1 hG0 hT' hn (by linarith)
  have hJsq := gridOrder_sq hn1 hG0 hT' hn
  have hdrift := critical_drift hn1 hG0
  set q := criticalSize n G
  set Jt := gridOrder n G
  have hJ0 : 0 < Jt := by linarith
  have hGn' : (G:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hGn
  -- the critical size is at least n^{1/4} and at least G/n
  have hq20 : (n:ℝ)^5 ≤ q^20 := by
    have e : q^20 = ((G:ℝ)^4)^3/n^4 := by
      calc q^20 = (q^5)^4 := by ring
        _ = _ := by rw [hq5]; field_simp
    rw [e,le_div_iff₀ (by positivity)]
    calc (n:ℝ)^5*n^4 = ((n:ℝ)^3)^3 := by ring
      _ ≤ _ := by gcongr
  have hcq : 1 ≤ c*q := by
    have h1 : 1/c ≤ q := by
      refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) hq.le (le_trans ?_ hq20)
      have h2 : (1/c)^2 ≤ T := by rw [one_div_pow]; exact hN
      have h3 : (1:ℝ) ≤ T := by linarith
      calc (1/c)^20 = ((1/c)^2)^10 := by ring
        _ ≤ T^10 := by gcongr
        _ ≤ T^15 := pow_le_pow_right₀ h3 (by norm_num)
        _ = _ := by rw [hn]; ring
    rw [div_le_iff₀ hc] at h1
    linarith
  have hGq : (G:ℝ) ≤ n*q := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    rw [mul_pow,hq5]
    calc (G:ℝ)^5 = (G:ℝ)^3*(G:ℝ)^2 := by ring
      _ ≤ (G:ℝ)^3*((n:ℝ)^2)^2 := by gcongr
      _ = _ := by field_simp
  let Q := ⌊c*q⌋₊
  have hQ : 0 < Q := Nat.floor_pos.mpr hcq
  have hQle : (Q:ℝ) ≤ c*q := Nat.floor_le (by positivity)
  have hQge : c*q/2 ≤ Q := by
    have h1 := Nat.lt_floor_add_one (c*q)
    have h2 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
    change c*q < (Q:ℝ)+1 at h1
    linarith
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  let K := 6*⌈T⌉₊
  have hK1 : (K:ℝ) ≤ 7*T := by
    have := (Nat.ceil_lt_add_one hT'.le).le
    unfold K; push_cast; linarith
  have hKG : G ≤ Q*2^K := by
    have h1 : (T:ℝ) ≤ 2^⌈T⌉₊ := (Nat.le_ceil T).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)
    have h2 : (n:ℝ)^2 ≤ 2^K := by
      unfold K
      rw [hn,mul_comm,pow_mul,← pow_mul]
      gcongr
    have h3 : n^2 ≤ 2^K := by exact_mod_cast h2
    calc G ≤ 1*2^K := by rw [one_mul]; exact hGn.trans h3
      _ ≤ _ := Nat.mul_le_mul_right _ hQ
  have hcond : 28*(√((n:ℝ)/G)/G)*(√(Q:ℝ)*Q*Q) ≤ c₀ := by
    have h1 : √(Q:ℝ) ≤ √c*√q := by rw [← sqrt_mul hc.le]; exact sqrt_le_sqrt hQle
    have h2 : √(Q:ℝ)*Q*Q ≤ √c*(√q*q*q) := by
      calc _ ≤ (√c*√q)*(c*q)*(c*q) := by gcongr
        _ = c^2*(√c*(√q*q*q)) := by ring
        _ ≤ 1*(√c*(√q*q*q)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
        _ = _ := one_mul _
    refine le_trans ?_ hsc
    calc _ ≤ 28*(√((n:ℝ)/G)/G)*(√c*(√q*q*q)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 28*√c*(√((n:ℝ)/G)/G*(√q*q*q)) := by ring
      _ = _ := by rw [hdrift,mul_one]
  obtain ⟨Z,hZ,_,hZm,hZa⟩ := hlev Q K G n hQ hG0 hn1 hGn hKG hcond
  have hsize (k : ℕ) : 4*G ≤ n*(Q*2^k*L) := by
    have h1 : 4*(G:ℝ) ≤ n*(Q*L) := by
      have h2 : 4*q ≤ Q*L := by
        calc 4*q = c*q/2*(8/c) := by field_simp; norm_num
          _ ≤ _ := by gcongr
      calc _ ≤ 4*(n*q) := by linarith
        _ = n*(4*q) := by ring
        _ ≤ _ := by gcongr
    have h3 : 4*G ≤ n*(Q*L) := by exact_mod_cast h1
    calc 4*G ≤ n*(Q*L)*1 := by rw [mul_one]; exact h3
      _ ≤ n*(Q*L)*2^k := Nat.mul_le_mul_left _ Nat.one_le_two_pow
      _ = _ := by ring
  have hv (k : ℕ) := hvis n T hT hn G hG4 (Q*2^k) (by positivity) (hsize k)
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
    have h3 : ∑ k ∈ Finset.range K, ∫ X, V k X ∂iidLaw linearLaw n ≤ A'*(8/c*Jt+7*T) := by
      calc _ ≤ ∑ k ∈ Finset.range K, A'*(√(T*G/Q)*(1/√((2:ℝ)^k))+1) := by
            refine Finset.sum_le_sum fun k _ => (hVm k).trans (le_of_eq ?_)
            push_cast
            rw [← div_div,sqrt_div (by positivity),mul_one_div]
        _ = A'*(√(T*G/Q)*∑ k ∈ Finset.range K, 1/√((2:ℝ)^k)+K) := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
          simp
        _ ≤ A'*(2/c*Jt*4+7*T) := by
          have := geometric_root K
          have h0 : 0 ≤ ∑ k ∈ Finset.range K, 1/√((2:ℝ)^k) :=
            Finset.sum_nonneg fun _ _ => by positivity
          gcongr
        _ = _ := by ring
    have h4 : A'*(8/c*Jt+7*T) ≤ A'*(8/c+7)*Jt := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hA'
      linarith
    have h5 : 3*A*T ≤ 3*A*Jt := by gcongr
    linarith
  · filter_upwards [hZa,ae_all_iff.mpr hVa] with X hX hXV B hB hs m g s
    have h1 := hX B hs m g s
    have h2 : ((∑ j ∈ Finset.range (m-1), lvl Q K (g j) (g (j+2)) : ℕ):ℝ) ≤
        2*∑ k ∈ Finset.range K, V k X := by
      refine le_trans (Nat.cast_le.mpr (s.level_sum Q K)) ?_
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      linarith [hXV k B hB m g s]
    linarith

/-- The upper bound for the mean of the smallest number of occupied bins. -/
theorem grid_min_upper_fine : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n G : ℕ, N ≤ n →
    (n:ℝ)^(3/4:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(2:ℕ) →
    ∫ X, gridMinCount G X ∂iidLaw linearLaw n ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) := by
  obtain ⟨C,N,hC,h⟩ := strict_majorant
  let N' := max 16 N
  have hN' : 0 < N' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C,hC,⌈N'^3⌉₊,fun n G hn hG hGn => ?_⟩
  obtain ⟨_,hc,_⟩ := cube_scale n
  have hn' : N'^3 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hT : N' ≤ (n:ℝ)^(1/3:ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rwa [← hc]
  have hGl : (n:ℝ)^3 ≤ (G:ℝ)^4 := by
    calc (n:ℝ)^3 = ((n:ℝ)^(3/4:ℝ))^4 := by
          rw [← rpow_mul_natCast (by positivity),← rpow_natCast]; norm_num
      _ ≤ _ := by gcongr
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn'
  have hG0 : 0 < G := by
    have : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hG
    exact_mod_cast this
  obtain ⟨M,hM,hMm,hMa⟩ := h n _ ((le_max_left _ _).trans hT) ((le_max_right _ _).trans hT) hc G
    hGl (by exact_mod_cast hGn)
  refine (integral_mono_ae (gridMinCount_integrable n G) hM ?_).trans hMm
  filter_upwards [hMa] with X hX
  obtain ⟨B,hB,he,hs⟩ := gridMin_strict X hG0
  obtain ⟨m,g,s⟩ := hB.valid.gridSeq hG0
  rw [he]
  refine le_trans ?_ (hX B hB hs m g s)
  exact_mod_cast s.occupied_le X

end OracleCount.GridFine
