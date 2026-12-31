module
public import RegularSecond.AIC.LogCalm

/-! # Both divergences and the classical score away from the menu
See oracle/notes/regular-ranking.md sections 13.1 and 15.15. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n : ℕ} {c C F A : ℝ} {X : Fin n → ℝ}

/-- Up to this fraction of n/log n the empirical masses are relatively accurate. -/
def cut (c : ℝ) := min 1 (c/655360)
def heavy (c : ℝ) := 3/cut c + 100/c
/-- Off the menu the realized divergence is at least this constant over log n. -/
def price (c : ℝ) := 1/(32*heavy c)

theorem cut_pos (hc : 0 < c) : 0 < cut c := lt_min one_pos (by positivity)
theorem heavy_pos (hc : 0 < c) : 0 < heavy c := by
  have := cut_pos hc
  unfold heavy; positivity
theorem price_pos (hc : 0 < c) : 0 < price c := by
  have := heavy_pos hc
  unfold price; positivity

/-- Sample sizes that are large enough for the comparison with level A. -/
structure Regime (f f' : ℝ → ℝ) (c C F A : ℝ) (n : ℕ) : Prop where
  two : 2 ≤ n
  one : 1 ≤ log (n:ℝ)
  scale : 0 < unitScale f f' n
  rate : 0 < tiltRate f f' n
  small : C*unitScale f f' n ≤ order n
  tiny : C*tiltRate f f' n ≤ 1/64
  share : C*tiltRate f f' n*(4*F^2/c) ≤ 1/2
  slow : C*tiltRate f f' n*log n ≤ cut c/8
  large : A ≤ log (n:ℝ)
  gone : A*(order n*log n^2) ≤ 1
  atom : 1/(n:ℝ) ≤ c

theorem regime (hf : UnitH1 f f') (hc : 0 < c) (hC : 0 < C) (hF : 1 ≤ F) (hA : 0 < A) :
    ∀ᶠ n in atTop, Regime f f' c C F A n := by
  have k := cut_pos hc
  filter_upwards [eventually_ge_atTop 2,log_ge 1,unitScale_pos hf,rate_small hf one_pos,
    scale_order hf (inv_pos.mpr hC),
    rate_small hf (show 0 < 1/(64*C) by positivity),
    rate_small hf (show 0 < 1/(2*(C*(4*F^2/c))) by positivity),
    rate_log hf (show 0 < cut c/(8*C) by positivity),log_ge A,
    order_log 2 (inv_pos.mpr hA),
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_le_const hc]
    with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine ⟨h1,h2,h3,h4.1,?_,?_,?_,?_,h9,?_,h11⟩
  · exact (mul_le_mul_of_nonneg_left h5 hC.le).trans_eq (by field_simp)
  · exact (mul_le_mul_of_nonneg_left h6.2 hC.le).trans_eq (by field_simp)
  · refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left h7.2
      (show 0 ≤ C*(4*F^2/c) by positivity)).trans_eq (by field_simp))
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h8 hC.le).trans_eq (by field_simp)
  · exact (mul_le_mul_of_nonneg_left h10 hA.le).trans_eq (by field_simp)

theorem inv_order (hn : 1 ≤ n) : 1/(n:ℝ) ≤ order n := by
  unfold order
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact one_le_rpow (by exact_mod_cast hn) (by norm_num)

/-- What the event gives at one count. -/
structure Level (f : ℝ → ℝ) (c : ℝ) (n m : ℕ) (X : Fin n → ℝ) : Prop where
  facts : MassFacts f c n m (masses (data m X))
  bias0 : 0 ≤ bias f m
  drift : -order n - bias f m/2 ≤ slant f m X
  spread : |chi f m X - m/n| ≤ order n + m/n/64
  train0 : 0 ≤ gapTrain f m X
  train : gapTrain f m X ≤ log (1+chi f m X)
  test0 : 0 ≤ gapTest f m X

theorem Calm.level (h : Calm f f' C n X) (r : Regime f f' c C F A n) (hf : UnitH1 f f')
    (hc : 0 < c) (hC : 0 < C) (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hF : 1 ≤ F)
    (hB : ∀ y, f y ≤ F) (hm : 0 < m) (hm' : m ≤ n^4) : Level f c n m X := by
  have n0 : 0 < n := by have := r.two; omega
  have n1 : 1 < n := by have := r.two; omega
  have M := mass_facts hf hc hb hm n0 h.inside
  have b := bias_compare hf hc hb hF hB hm
  have b2 := bias_nonneg f (1/m) 0
  refine ⟨M,(mean_bias hf hc hb hm).2.1,?_,?_,gapTrain_nonneg hm M,gapTrain_le hf hm M,
    gapTest_nonneg hc hm n1 r.atom M⟩
  · have s := (abs_le.mp (h.drift m hm hm')).1
    have e : C*(tiltRate f f' n*OracleCount.RegularSecond.bias f (1/m) 0) ≤ bias f m/2 := by
      calc
        _ = (C*tiltRate f f' n*(4*F^2/c))*
            (c/(4*F^2)*OracleCount.RegularSecond.bias f (1/m) 0) := by field_simp
        _ ≤ 1/2*bias f m := mul_le_mul r.share b (by positivity) (by norm_num)
        _ = _ := by ring
    rw [mul_add] at s
    linarith [r.small]
  · refine (h.spread m hm hm').trans ?_
    have := mul_le_mul_of_nonneg_right r.tiny (show 0 ≤ (m:ℝ)/n by positivity)
    rw [mul_add]
    linarith [r.small]

theorem Level.classical_ge (h : Level f c n m X) (hn : 1 ≤ n) :
    bias f m/2 - 2*order n + m/n - gapTrain f m X ≤ classical m X + entropic f X := by
  rw [classical_split,sub_div]
  linarith [h.drift,inv_order hn]

theorem Level.kl_ge (h : Level f c n m X) : bias f m ≤ kl f m X ∧ gapTest f m X ≤ kl f m X := by
  rw [kl_split]
  exact ⟨by linarith [h.test0],by linarith [h.bias0]⟩

theorem Level.chi_le (h : Level f c n m X) :
    gapTrain f m X ≤ chi f m X ∧ chi f m X ≤ order n + 65/64*(m/n) ∧
      63/64*(m/n) - order n ≤ chi f m X := by
  have a := abs_le.mp h.spread
  have n0 : (0:ℝ) ≤ m/n := by positivity
  have c0 : 0 ≤ chi f m X := by
    rw [chi_sum h.facts]
    exact sum_nonneg fun j hj => div_nonneg (sq_nonneg _) (h.facts.pos j hj).le
  have l := h.train.trans (log_le_sub_one_of_pos (by linarith : 0 < 1+chi f m X))
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Relative accuracy gives both divergences as half of chi. -/
theorem Calm.half (h : Calm f f' C n X) (L : Level f c n m X) (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hn : 2 ≤ n) (hm : 0 < m) (hm' : m ≤ n^4)
    (hs : m/n*log n ≤ cut c) :
    gapTrain f m X ≤ 37/64*(m/n) + order n ∧ 27/64*(m/n) - order n ≤ gapTrain f m X ∧
      27/64*(m/n) - order n ≤ gapTest f m X := by
  have g := gap_local (δ := 1/64) hm L.facts (by norm_num)
    (h.small hf hc hb hn hm hm' (hs.trans (min_le_right _ _)))
  obtain ⟨_,a,b⟩ := L.chi_le
  have x := abs_le.mp g.1
  have y := abs_le.mp g.2
  have r : (0:ℝ) ≤ m/n := by positivity
  have := order_pos (n := n) (by omega)
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem Calm.coarse (h : Calm f f' C n X) (r : Regime f f' c C F A n)
    (L : Level f c n m X) (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) (hm' : m ≤ n^2)
    (hA : 4/cut c + 8*heavy c^2*(1+1/c)^2 ≤ A) (hs : cut c ≤ m/n*log n) :
    price c/log n ≤ gapTest f m X := by
  have n1 : 1 < n := by have := r.two; omega
  have np : (0:ℝ) < n := by positivity
  have n1' : (1:ℝ) < n := by exact_mod_cast n1
  have k := cut_pos hc
  have H := heavy_pos hc
  have l1 := r.one
  have lp : 0 < log (n:ℝ) := by linarith
  have J := order_pos (n := n) (by omega)
  set ρ := (m:ℝ)/n
  have ρ0 : 0 ≤ ρ := by unfold ρ; positivity
  set K := 2+100/c*(ρ*log n)
  have K1 : 1 ≤ K := by have : 0 ≤ 100/c*(ρ*log n) := by positivity
                        unfold K; linarith
  have w := gapTest_lower hc hm n1 r.atom L.facts K1
    (h.ratio hf hc hb r.two hm (hm'.trans (Nat.pow_le_pow_right (by omega) (by norm_num))))
  have Ku : K+1 ≤ heavy c*(ρ*log n) := by
    have : 3 ≤ 3/cut c*(ρ*log n) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ k]; linarith
    unfold K heavy
    linarith
  have A0 : 0 ≤ 8*heavy c^2*(1+1/c)^2 := by positivity
  have gone := r.gone
  have J2 : 0 ≤ order n*log n^2 := by positivity
  have small1 : 4*order n ≤ ρ := by
    have a : 4/cut c*(order n*log n^2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith) J2).trans gone
    rw [div_mul_eq_mul_div,div_le_one k] at a
    have : 4*order n*log n^2 ≤ ρ*log n := by linarith
    have : (4*order n*log n)*log n ≤ ρ*log n := by linarith
    have := le_of_mul_le_mul_right this lp
    nlinarith
  have small2 : 8*heavy c^2*(1+1/c)^2*(log n^2/n) ≤ 1 := by
    have a : 8*heavy c^2*(1+1/c)^2*(order n*log n^2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 4/cut c by positivity]) J2).trans gone
    refine le_trans (mul_le_mul_of_nonneg_left ?_ A0) a
    rw [div_eq_mul_one_div,mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_order (by omega)) (sq_nonneg _)
  have y : ρ/2 ≤ chi f m X := by linarith [L.chi_le.2.2]
  have ρn : ρ ≤ n := by
    unfold ρ
    rw [div_le_iff₀ np]
    calc (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hm'
      _ = _ := by ring
  have ρp : 0 < ρ := by linarith
  have Kp : 0 < K+1 := by linarith
  have Kc : K+1/c ≤ (1+1/c)*(K+1) := by
    have : 0 < 1/c := by positivity
    nlinarith
  refine le_trans ?_ w
  have t1 : 1/(16*heavy c*log n) ≤ (ρ/4)/(4*(K+1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have t2 : ((K+1/c)/n)^2/(4*(K+1)) ≤ 1/(32*heavy c*log n) := by
    calc
      _ ≤ (((1+1/c)*(K+1))/n)^2/(4*(K+1)) := by gcongr
      _ = (1+1/c)^2*(K+1)/(4*n^2) := by field_simp
      _ ≤ (1+1/c)^2*(heavy c*(n*log n))/(4*n^2) := by
        gcongr
        exact Ku.trans (by gcongr)
      _ = (8*heavy c^2*(1+1/c)^2*(log n^2/n))*(1/(32*heavy c*log n)) := by
        field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) small2
  have e : price c/log n =
      1/(16*heavy c*log n) - 1/(32*heavy c*log n) := by
    unfold price; field_simp; norm_num
  rw [e]
  refine (sub_le_sub t1 t2).trans ?_
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem classical_heavy {y ρ J a k l : ℝ} (hJ : 0 ≤ J) (hk : 0 < k) (hk1 : k ≤ 1)
    (hl : 1 ≤ l) (hρ : k ≤ ρ*l) (hal : a*l ≤ k/8) (hy0 : 0 ≤ y) (hy : y ≤ ρ + J + a*ρ) :
    k^2/(12*l^2) - J ≤ ρ - log (1+y) := by
  have lp : 0 < l := by linarith
  set r := k/l
  have rp : 0 < r := by unfold r; positivity
  have r1 : r ≤ 1 := (div_le_one lp).mpr (by linarith)
  have rr : r ≤ ρ := (div_le_iff₀ lp).mpr hρ
  have ρp : 0 < ρ := by linarith
  have ar : a ≤ ρ/8 := by
    have : a ≤ r/8 := by unfold r; rw [div_div,le_div_iff₀ (by positivity)]; linarith
    linarith
  have t := log_gain (show 0 < 1+ρ by linarith)
  have u := log_le_sub_one_of_pos (div_pos (show 0 < 1+y by linarith) (show 0 < 1+ρ by linarith))
  rw [log_div (by linarith) (by linarith),div_sub_one (by linarith)] at u
  have v : (1+y-(1+ρ))/(1+ρ) ≤ J + ρ^2/(4*(ρ+2)) := by
    rw [div_le_iff₀ (by linarith),add_mul,div_mul_eq_mul_div]
    have e : a*ρ ≤ ρ^2*(1+ρ)/(4*(ρ+2)) := by
      rw [le_div_iff₀ (by positivity)]
      have : a*ρ*(4*(ρ+2)) ≤ ρ/8*ρ*(4*(ρ+2)) := by gcongr
      nlinarith [mul_pos (sq_pos_of_pos ρp) ρp]
    nlinarith [mul_nonneg hJ ρp.le]
  have w : r^2/3 ≤ ρ^2/(ρ+2) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    rcases le_total ρ 1 with h|h
    · have : r^2 ≤ ρ^2 := by gcongr
      nlinarith [sq_nonneg r]
    · have : r^2 ≤ 1 := by nlinarith
      nlinarith
  have q : k^2/(12*l^2) = r^2/3/4 := by unfold r; field_simp; norm_num
  have q1 : ρ^2/(4*(ρ+2)) = ρ^2/(ρ+2)/4 := by field_simp
  have q2 : (1+ρ-1)^2/(2*(1+ρ+1)) = ρ^2/(ρ+2)/2 := by
    rw [show 1+ρ-1 = ρ by ring,show 1+ρ+1 = ρ+2 by ring]; field_simp
  rw [q]; rw [q1] at v; rw [q2] at t
  linarith

/-- The realized loss is of order log n once the count exceeds n^2. -/
theorem kl_fine (hf : UnitH1 f f') (hc : 0 < c) (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x)
    (hF : 1 ≤ F) (hB : ∀ y, f y ≤ F) (hn : 2 ≤ n) (hm : n^2 < m) (hx : Inside X) :
    (∫ x in (0:ℝ)..1, f x * log (f x)) + log n - 5*F/√n ≤ kl f m X := by
  have n0 : 0 < n := by omega
  have np : (1:ℝ) ≤ n := by exact_mod_cast n0
  have nm : n < m := by nlinarith
  have m0 : 0 < m := by omega
  have mp : (0:ℝ) < m := by exact_mod_cast m0
  have mn : (n:ℝ)^2 ≤ m := by exact_mod_cast hm.le
  have t := test_fine (F := F) nm (by omega) (fun j _ => hf.pr_le m0 hB j)
    (mass_facts hf hc hb m0 n0 hx)
  set s := √(√(m:ℝ))
  have sp : 0 < s := by unfold s; positivity
  have se : s^4 = m := by
    unfold s
    rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,sq_sqrt (by positivity),sq_sqrt mp.le]
  have rn : √(n:ℝ) ≤ s := by
    unfold s
    exact sqrt_le_sqrt (le_sqrt_of_sq_le mn)
  have lm := log_quarter (show (1:ℝ) ≤ m by exact_mod_cast m0)
  have ln : log (n:ℝ) ≤ s := by
    have a := log_quarter np
    have rp : (0:ℝ) < √n := by positivity
    have : log (n:ℝ) ≤ √n := by
      have := log_le_sub_one_of_pos (show (0:ℝ) < √n/2 by positivity)
      rw [log_div rp.ne' two_ne_zero] at this
      have e : log (√(n:ℝ)) = log n/2 := log_sqrt (by positivity)
      rw [e] at this
      linarith [log_two_lt_d9]
    linarith
  have key : F*n/m*(log m + log n) ≤ 5*F/√n := by
    have r2 : √(n:ℝ)^2 = n := sq_sqrt (by positivity)
    have rp : (0:ℝ) < √n := by positivity
    calc
      _ ≤ F*n/m*(5*s) := by gcongr; linarith
      _ = 5*F*(n*s/s^4) := by rw [se]; ring
      _ = 5*F*(√(n:ℝ)^2/s^3) := by rw [r2]; field_simp
      _ ≤ 5*F*(√(n:ℝ)^2/√(n:ℝ)^3) := by gcongr
      _ = _ := by field_simp
  unfold kl
  linarith

theorem classical_fine (hf : UnitH1 f f') (hc : 0 < c) (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x)
    (hn : 2 ≤ n) (h4 : 4 ≤ √(n:ℝ)) (hm : n^2 < m) (hx : Inside X) :
    √(n:ℝ)*(√n-4) - 1 ≤ classical m X := by
  have n0 : 0 < n := by omega
  have m0 : 0 < m := by omega
  have np : (1:ℝ) ≤ n := by exact_mod_cast n0
  have mp : (0:ℝ) < m := by exact_mod_cast m0
  have mn : (n:ℝ)^2 ≤ m := by exact_mod_cast hm.le
  have t := (train_bounds m0 n0 (mass_facts hf hc hb m0 n0 hx)).1
  have lm := log_quarter (show (1:ℝ) ≤ m by exact_mod_cast m0)
  have nr : (n:ℝ) ≤ √m := le_sqrt_of_sq_le mn
  set s := √(√(m:ℝ))
  have s2 : s^2 = √(m:ℝ) := sq_sqrt (sqrt_nonneg _)
  have rn : √(n:ℝ) ≤ s := sqrt_le_sqrt nr
  have q : √(m:ℝ) ≤ m/n := by
    rw [le_div_iff₀ (by linarith)]
    calc _ ≤ √(m:ℝ)*√m := by gcongr
      _ = _ := mul_self_sqrt mp.le
  have i : 1/(n:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr np
  have r0 : 0 ≤ √(n:ℝ) := sqrt_nonneg _
  unfold classical
  rw [sub_div]
  have : √(n:ℝ)*(√n-4) ≤ s*(s-4) := mul_le_mul rn (by linarith) (by linarith) (by linarith)
  nlinarith

end OracleCount.RegularSecond.AIC.LogScore
