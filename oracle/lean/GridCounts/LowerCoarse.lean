module

public import GridCounts.LowerProb

/-! The lower bound in probability for G at least a large multiple of n^{1/3}. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

/-- A lower bound that fails only on a bad event or when Φ is large. -/
theorem lower_of_markov {n G : ℕ} {E : Set (Fin n → ℝ)} {Φ : (Fin n → ℝ) → ℝ} {δ b x : ℝ}
    (hE : (iidLaw linearLaw n).real Eᶜ ≤ δ/2) (hΦ : Integrable Φ (iidLaw linearLaw n)) (hΦ0 : ∀ X, 0 ≤ Φ X)
    (hb : 0 < b) (hm : ∫ X, Φ X ∂iidLaw linearLaw n ≤ δ/2*b)
    (h : ∀ᵐ X ∂iidLaw linearLaw n, X ∈ E → Φ X < b → x ≤ gridMinCount G X) :
    (iidLaw linearLaw n).real {X | gridMinCount G X < x} ≤ δ := by
  let P := iidLaw linearLaw n
  have h1 : P.real {X | gridMinCount G X < x} ≤ P.real (Eᶜ ∪ {X | b ≤ Φ X}) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h] with X hX hlt
    by_contra hnot
    obtain ⟨h2,h3⟩ := not_or.mp hnot
    exact absurd (hX (not_not.mp h2) (not_le.mp h3)) (not_le.mpr hlt)
  have h2 : b*P.real {X | b ≤ Φ X} ≤ ∫ X, Φ X ∂P :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hΦ0) hΦ b
  have h3 : P.real {X | b ≤ Φ X} ≤ δ/2 := by
    refine le_of_mul_le_mul_left ?_ hb
    linarith [h2.trans hm]
  linarith [h1.trans (measureReal_union_le _ _)]

set_option maxHeartbeats 1000000 in
theorem grid_min_coarse {δ : ℝ} (hδ : 0 < δ) : ∃ c D : ℝ, 0 < c ∧ 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    D*(n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ)^4 ≤ (n:ℝ)^3 →
    (iidLaw linearLaw n).real {X | gridMinCount G X < c*gridOrder n G} ≤ δ := by
  obtain ⟨c₁,D₁,hc₁,hD₁,hstrip⟩ := strip_frequency
  obtain ⟨M₀,hM₀,hcell⟩ := cell_max
  obtain ⟨A₁,hA₁,hcomp⟩ := common_comparator
  obtain ⟨c₂,hc₂,hmean⟩ := reward_mean
  obtain ⟨A₂,hA₂,hcharged⟩ := charged_bound c₂ hc₂
  obtain ⟨A₃,hA₃,hvis⟩ := visited_grid
  let κ := c₁/8
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨k₀,hk₀⟩ : ∃ k₀ : ℕ, 16*A₂*A₃*(3/4:ℝ)^k₀ ≤ δ*κ/8 := by
    have h1 : Tendsto (fun k : ℕ => 16*A₂*A₃*(3/4:ℝ)^k) atTop (nhds (16*A₂*A₃*0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at h1
    exact (h1.eventually_le_const (show (0:ℝ) < δ*κ/8 by positivity)).exists
  let C₄ := 112*M₀ + 66*A₁ + 6*A₂ + 24*A₂*A₃
  have hC₄ : 0 < C₄ := by unfold C₄; positivity
  let lam := max 3 (max D₁ (8*C₄/(δ*κ)))
  have hl3 : 3 ≤ lam := le_max_left _ _
  have hlD : D₁ ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
  have hlC : C₄ ≤ δ*κ/8*lam := by
    have : 8*C₄/(δ*κ) ≤ lam := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  let L := 3*lam^2
  have hL : 27 ≤ L := by unfold L; nlinarith
  have hLl : lam ≤ L := by unfold L; nlinarith
  let b₀ := 2*A₂+8+4*A₂*k₀
  have hb₀ : 0 < b₀ := by unfold b₀; positivity
  refine ⟨κ/(8*b₀),L^4,by positivity,one_le_pow₀ (by linarith),?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hstrip (δ/2) (by positivity),ht.eventually_ge_atTop (max 16 (16*b₀/κ))] with n hstr hn' G hG hGn
  obtain ⟨E,_,hEp,hE⟩ := hstr
  obtain ⟨hT,hTb⟩ := max_le_iff.mp hn'
  obtain ⟨_,hn,_⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ)
  have hT' : 0 < T := by linarith
  have hL4 : L ≤ L^4 := by
    calc L = L^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hTG : T ≤ G := by nlinarith
  have hD₁G : D₁*T ≤ G := by
    refine le_trans ?_ hG
    exact mul_le_mul_of_nonneg_right (hlD.trans (hLl.trans hL4)) hT'.le
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hqL : L^2 ≤ criticalSize n G := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (criticalSize_pos hn1 hG0).le ?_
    rw [criticalSize_pow,le_div_iff₀ hn0,hn]
    calc (L^2)^5*T^3 = L^10*T^3 := by ring
      _ ≤ L^12*T^3 := by gcongr <;> first | linarith | norm_num
      _ = (L^4*T)^3 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨Q,w⟩ := walk_scale hT hn hTG hGn hl3 hqL
  have hQ : 0 < Q := w.pos
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hGn4 := w.fine
  let d : WalkData := ⟨n,G,Q,√((n:ℝ)/G)*√(Q:ℝ),(n:ℝ)/G^2*(Q:ℝ)^2,ENNReal.ofReal c₂⟩
  have hd : d.Good := ⟨hn1,hG0,hQ,ENNReal.one_le_ofReal.mpr hc₂.le,fun dir o y z U v h1 h2 =>
    hmean n G Q dir o y z U _ _ v hn1 hG0 hQ h1 h2 rfl w.low w.high w.long w.big le_rfl⟩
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
  obtain ⟨Kc,hKi,hK0,hKm,hKa⟩ := hcell n G (by
    have : (3:ℝ) ≤ G := by linarith
    exact_mod_cast this) (by omega)
  obtain ⟨D₀,_,hD0,hDi,hDm,hDa⟩ := hcomp n T hT hn
  obtain ⟨Z,hZi,hZ0,hZm,hZa⟩ := hcharged d hd rfl rfl (show G ≤ n by omega) K hKG w.sum
  have hv (k : ℕ) := hvis n T hT hn G w.coarse hGn4 (Q*2^k) (by positivity)
  choose V hVi hV0 hVm hVa using hv
  set R := √(T*G/Q)
  have hR : 0 < R := by unfold R; positivity
  let Φ (X : Fin n → ℝ) := 112*(∑ e ∈ Finset.range G, Kc e X)/Q^2 + 64*D₀ X/Q^2 + 2*Z X/Q + 2*D₀ X +
      4*A₂*∑ k ∈ Finset.Ico k₀ K, V k X
  have i1 : Integrable (fun X => 112*(∑ e ∈ Finset.range G, Kc e X)/(Q:ℝ)^2) (iidLaw linearLaw n) :=
    ((integrable_finsetSum _ fun e _ => hKi e).const_mul 112).div_const _
  have i2 : Integrable (fun X => 64*D₀ X/(Q:ℝ)^2) (iidLaw linearLaw n) := (hDi.const_mul 64).div_const _
  have i3 : Integrable (fun X => 2*Z X/(Q:ℝ)) (iidLaw linearLaw n) := (hZi.const_mul 2).div_const _
  have i4 : Integrable (fun X => 2*D₀ X) (iidLaw linearLaw n) := hDi.const_mul 2
  have i5 : Integrable (fun X => 4*A₂*∑ k ∈ Finset.Ico k₀ K, V k X) (iidLaw linearLaw n) :=
    (integrable_finsetSum _ fun k _ => hVi k).const_mul _
  have hΦi : Integrable Φ (iidLaw linearLaw n) := (((i1.add i2).add i3).add i4).add i5
  have hΦ0 (X) : 0 ≤ Φ X := by
    have h1 := Finset.sum_nonneg fun e (_ : e ∈ Finset.range G) => hK0 e X
    have h2 := Finset.sum_nonneg fun k (_ : k ∈ Finset.Ico k₀ K) => hV0 k X
    have h3 := hD0 X
    have h4 := hZ0 X
    unfold Φ; positivity
  have hΦe : ∫ X, Φ X ∂iidLaw linearLaw n =
      112*(∑ e ∈ Finset.range G, ∫ X, Kc e X ∂iidLaw linearLaw n)/Q^2 + 64*(∫ X, D₀ X ∂iidLaw linearLaw n)/Q^2 +
      2*(∫ X, Z X ∂iidLaw linearLaw n)/Q + 2*(∫ X, D₀ X ∂iidLaw linearLaw n) +
      4*A₂*∑ k ∈ Finset.Ico k₀ K, ∫ X, V k X ∂iidLaw linearLaw n := by
    have e1 := integral_add (((i1.add i2).add i3).add i4) i5
    have e2 := integral_add ((i1.add i2).add i3) i4
    have e3 := integral_add (i1.add i2) i3
    have e4 := integral_add i1 i2
    refine e1.trans ?_
    refine (congrArg (· + _) (e2.trans (congrArg (· + _) (e3.trans (congrArg (· + _) e4))))).trans ?_
    rw [integral_div,integral_div,integral_div,integral_const_mul,integral_const_mul,integral_const_mul,
      integral_const_mul,integral_const_mul,integral_finsetSum _ fun e _ => hKi e,
      integral_finsetSum _ fun k _ => hVi k]
  have hΦm : ∫ X, Φ X ∂iidLaw linearLaw n ≤ δ/2*(κ*R/2) := by
    rw [hΦe]
    have h1 : ∑ e ∈ Finset.range G, ∫ X, Kc e X ∂iidLaw linearLaw n ≤ G*M₀ := by
      refine (Finset.sum_le_sum fun e _ => hKm e).trans ?_
      simp
    have a1 : 112*(∑ e ∈ Finset.range G, ∫ X, Kc e X ∂iidLaw linearLaw n)/(Q:ℝ)^2 ≤ 112*M₀*((G:ℝ)/Q^2) := by
      calc _ ≤ 112*(G*M₀)/(Q:ℝ)^2 := by gcongr
        _ = _ := by ring
    have hDn : 0 ≤ ∫ X, D₀ X ∂iidLaw linearLaw n := integral_nonneg hD0
    have a2 : 64*(∫ X, D₀ X ∂iidLaw linearLaw n)/(Q:ℝ)^2 ≤ 64*A₁*T := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : (1:ℝ) ≤ (Q:ℝ)^2 := one_le_pow₀ hQ'
      have h3 : 0 ≤ 64*A₁*T := by positivity
      nlinarith
    have hlog : 1+log n ≤ 3*T := by
      have : log n ≤ 3*(T-1) := by
        rw [hn,log_pow]
        push_cast
        linarith [log_le_sub_one_of_pos hT']
      linarith
    have a3 : 2*(∫ X, Z X ∂iidLaw linearLaw n)/(Q:ℝ) ≤ 6*A₂*T := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : ∫ X, Z X ∂iidLaw linearLaw n ≤ A₂*Q*(1+log n) := hZm
      have h3 : A₂*Q*(1+log n) ≤ A₂*Q*(3*T) := by gcongr
      linarith
    have a4 : 2*(∫ X, D₀ X ∂iidLaw linearLaw n) ≤ 2*A₁*T := by linarith
    have a5 : ∑ k ∈ Finset.Ico k₀ K, ∫ X, V k X ∂iidLaw linearLaw n ≤ A₃*(R*(4*(3/4:ℝ)^k₀)+6*T) := by
      calc _ ≤ ∑ k ∈ Finset.Ico k₀ K, A₃*(R*(1/√((2:ℝ)^k))+1) := by
            refine Finset.sum_le_sum fun k _ => (hVm k).trans (le_of_eq ?_)
            push_cast
            rw [← div_div,sqrt_div (by positivity),mul_one_div]
        _ = A₃*(R*∑ k ∈ Finset.Ico k₀ K, 1/√((2:ℝ)^k)+(K-k₀:ℕ)) := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
          simp
        _ ≤ _ := by
          have h2 := root_tail k₀ K
          have h3 : ((K-k₀:ℕ):ℝ) ≤ K := by exact_mod_cast Nat.sub_le _ _
          have h4 : ((K-k₀:ℕ):ℝ) ≤ 6*T := h3.trans hK1
          gcongr
    have a6 : 4*A₂*∑ k ∈ Finset.Ico k₀ K, ∫ X, V k X ∂iidLaw linearLaw n ≤ δ*κ/8*R + 24*A₂*A₃*T := by
      calc _ ≤ 4*A₂*(A₃*(R*(4*(3/4:ℝ)^k₀)+6*T)) := by gcongr
        _ = 16*A₂*A₃*(3/4:ℝ)^k₀*R + 24*A₂*A₃*T := by ring
        _ ≤ _ := by gcongr
    have hl0 : 0 < lam := by linarith
    have h7 : C₄*(R/lam) ≤ δ*κ/8*R := by
      calc C₄*(R/lam) ≤ (δ*κ/8*lam)*(R/lam) := by gcongr
        _ = _ := by field_simp
    have h8 : T ≤ R/lam := by rw [le_div_iff₀ hl0]; linarith [w.time]
    have h9 : (G:ℝ)/Q^2 ≤ R/lam := by rw [le_div_iff₀ hl0]; linarith [w.cells]
    have h10 : 112*M₀*((G:ℝ)/Q^2) ≤ 112*M₀*(R/lam) := by gcongr
    have h11 : (66*A₁+6*A₂+24*A₂*A₃)*T ≤ (66*A₁+6*A₂+24*A₂*A₃)*(R/lam) := by gcongr
    have h12 : C₄*(R/lam) = 112*M₀*(R/lam) + (66*A₁+6*A₂+24*A₂*A₃)*(R/lam) := by unfold C₄; ring
    linarith
  refine lower_of_markov hEp hΦi hΦ0 (by positivity : 0 < κ*R/2) hΦm ?_
  filter_upwards [hKa,hDa,hZa,ae_all_iff.mpr hVa,linearLaw_pi_interior n] with X hK hD hZX hV hX hXE hΦX
  obtain ⟨B,hB,hcount,hstrict⟩ := gridMin_strict X hG0
  obtain ⟨m,g,s⟩ := hB.valid.gridSeq hG0
  have hm := s.le_occupied hn1 hG0 hstrict
  have hm' : (m:ℝ) ≤ gridMinCount G X + 1 := by rw [hcount]; exact_mod_cast hm
  obtain ⟨C,hC,hCl⟩ := hD G w.coarse
  have hloss : (n:ℝ)*totalLoss X B ≤ D₀ X := by
    have := hB.bound C hC
    rw [add_zero] at this
    exact (mul_le_mul_of_nonneg_left this hn0.le).trans hCl
  have hst := hE X hXE G hD₁G B hB (√((n:ℝ)/G)*√(Q:ℝ)/4) (by linarith [w.height]) (by linarith [w.height'])
  have hp := lower_path (k₀ := k₀) (K := K) w hd rfl rfl rfl rfl hA₂ hX hB.valid s hst (Kc := fun e => Kc e X) hK
    (fun e => hK0 e X) hloss (fun dir => hZX B hB m g s dir) (fun k => hV k B hB m g s)
  have hp' : κ*R ≤ Φ X + b₀*(m+1) := hp
  have h1 : κ*R/2 ≤ b₀*(gridMinCount G X + 2) := by
    have : b₀*((m:ℝ)+1) ≤ b₀*(gridMinCount G X + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hb₀.le
    linarith
  have h2 := w.order
  have hTJ := le_gridOrder hn1 hG0 hT' hn hTG
  have h3 : 16*b₀ ≤ κ*gridOrder n G := by
    rw [div_le_iff₀ hκ] at hTb
    nlinarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h4 : κ*gridOrder n G ≤ κ*(2*R) := by gcongr
  linarith

end OracleCount
