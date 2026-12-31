module
public import RegularSecond.AIC.LogNoise

/-! # Global bounds on the two discrete divergences
See oracle/notes/regular-ranking.md sections 13.1 and 15.15. -/
open MeasureTheory Real Finset Filter
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n : ℕ} {c F δ K : ℝ} {X : Fin n → ℝ}

/-- Training divergence of the empirical from the true cell masses. -/
def gapTrain (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) := linear f m X - train false m X

/-- Test divergence of the true from the evaluated cell masses. -/
def gapTest (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) := test f m X - base f m

theorem classical_split (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) :
    classical m X + entropic f X =
      bias f m + slant f m X - gapTrain f m X + (m-1:ℝ)/n := by
  unfold classical slant gapTrain; ring

theorem kl_split (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) :
    kl f m X = bias f m + gapTest f m X := by
  unfold kl bias gapTest; ring

structure MassFacts (f : ℝ → ℝ) (c : ℝ) (n m : ℕ) (u : ℕ → ℝ) : Prop where
  low : ∀ j ∈ range m, c/m ≤ pr f m j
  pos : ∀ j ∈ range m, 0 < pr f m j
  one : ∑ j ∈ range m, pr f m j = 1
  nonneg : ∀ j ∈ range m, 0 ≤ u j
  sum : ∑ j ∈ range m, u j = 1
  le_one : ∀ j ∈ range m, u j ≤ 1
  atom : ∀ j ∈ range m, u j = 0 ∨ 1/(n:ℝ) ≤ u j

theorem mass_facts (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) (hn : 0 < n) (hx : Inside X) :
    MassFacts f c n m (masses (data m X)) := by
  have low (j) (hj : j ∈ range m) := pr_lower hf hb hm hj
  have non (j) (hj : j ∈ range m) : 0 ≤ masses (data m X) j := by
    simp only [masses,dite_eq_left (mem_range.mp hj)]; positivity
  have one := normalized hm hn hx
  refine ⟨low,fun j hj => lt_of_lt_of_le (by positivity) (low j hj),hf.sum_pr hm,non,one,
    fun j hj => (single_le_sum non hj).trans_eq one,fun j hj => ?_⟩
  simp only [masses,dite_eq_left (mem_range.mp hj)]
  by_cases z : (data m X ⟨j,mem_range.mp hj⟩).val = 0
  · left; rw [z]; simp
  · right
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr z

theorem log_gain {t : ℝ} (ht : 0 < t) : log t ≤ t - 1 - (t-1)^2/(2*(t+1)) := by
  set y := √t
  have hy : 0 < y := sqrt_pos.mpr ht
  have e : y^2 = t := sq_sqrt ht.le
  have a := log_le_sub_one_of_pos hy
  have b : log t = 2*log y := by rw [← e,log_pow]; norm_num
  have d : (t-1)^2/(2*(t+1)) ≤ (y-1)^2 := by
    rw [div_le_iff₀ (by positivity),← e]
    nlinarith [mul_nonneg (sq_nonneg (y-1)) (sq_nonneg (y-1))]
  nlinarith

theorem forward_lower {p v L : ℝ} (hp : 0 < p) (hv : 0 < v) (hL : 1 ≤ L) (h : v ≤ L*p) :
    (v-p)^2/(4*L*p) ≤ forward p v := by
  have g := log_gain (div_pos hv hp)
  have t : v/p ≤ L := (div_le_iff₀ hp).mpr h
  have e : forward p v = p*(v/p - 1 - log (v/p)) := by
    unfold forward
    rw [show p/v = (v/p)⁻¹ by rw [inv_div],log_inv]
    field_simp
    ring
  have e' : (v-p)^2/(4*L*p) = p*((v/p-1)^2/(4*L)) := by field_simp
  rw [e,e']
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  have : (v/p-1)^2/(4*L) ≤ (v/p-1)^2/(2*(v/p+1)) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  linarith

theorem chi_sum (hF : MassFacts f c n m (masses (data m X))) :
    chi f m X = ∑ j ∈ range m, (masses (data m X) j - pr f m j)^2/pr f m j := by
  rw [chi,quadratic,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have := hF.pos j hj
  unfold pearson; field_simp

theorem chi_second (hF : MassFacts f c n m (masses (data m X))) :
    ∑ j ∈ range m, masses (data m X) j ^ 2/pr f m j = 1 + chi f m X := by
  rw [chi_sum hF]
  have e : ∑ j ∈ range m, (masses (data m X) j - pr f m j)^2/pr f m j =
      ∑ j ∈ range m, (masses (data m X) j ^ 2/pr f m j -
        2*masses (data m X) j + pr f m j) := by
    refine sum_congr rfl fun j hj => ?_
    have := hF.pos j hj
    field_simp; ring
  rw [e,sum_add_distrib,sum_sub_distrib,← mul_sum,hF.sum,hF.one]
  ring

theorem gapTrain_sum (hm : 0 < m) (hF : MassFacts f c n m (masses (data m X))) :
    gapTrain f m X = ∑ j ∈ range m, reverse (pr f m j) (masses (data m X) j) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  simp only [gapTrain,linear,train,empirical,reverse,Bool.false_eq_true,ite_false]
  rw [sum_sub_distrib,sum_add_distrib,hF.one,hF.sum,sub_neg_eq_add,neg_add_eq_sub,
    ← sum_sub_distrib,add_sub_cancel_right]
  refine sum_congr rfl fun j hj => ?_
  have hp := hF.pos j hj
  rcases (hF.nonneg j hj).eq_or_lt with h|h
  · rw [← h]; ring
  · rw [log_div h.ne' hp.ne',log_mul hm'.ne' h.ne',log_mul hm'.ne' hp.ne']; ring

theorem gapTrain_nonneg (hm : 0 < m) (hF : MassFacts f c n m (masses (data m X))) :
    0 ≤ gapTrain f m X := by
  rw [gapTrain_sum hm hF]
  refine sum_nonneg fun j hj => ?_
  have hp := hF.pos j hj
  unfold reverse
  rcases (hF.nonneg j hj).eq_or_lt with h|h
  · rw [← h]; simp [hp.le]
  · have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp h)) h.le
    rw [mul_sub,mul_div_cancel₀ _ h.ne',mul_one,← inv_div,log_inv] at a
    linarith

theorem gapTrain_le (hf : UnitH1 f f') (hm : 0 < m)
    (hF : MassFacts f c n m (masses (data m X))) :
    gapTrain f m X ≤ log (1 + chi f m X) := by
  have s0 : 0 < 1 + chi f m X := by linarith [chi_nonneg hf m X]
  rw [gapTrain_sum hm hF]
  set s := 1 + chi f m X
  have b (j) (hj : j ∈ range m) : reverse (pr f m j) (masses (data m X) j) ≤
      (masses (data m X) j ^ 2/pr f m j)/s - masses (data m X) j +
        masses (data m X) j*log s + pr f m j - masses (data m X) j := by
    have hp := hF.pos j hj
    unfold reverse
    rcases (hF.nonneg j hj).eq_or_lt with h|h
    · rw [← h]; simp
    · set u := masses (data m X) j
      have a := log_le_sub_one_of_pos (div_pos (div_pos h hp) s0)
      rw [log_div (div_pos h hp).ne' s0.ne'] at a
      have w := mul_le_mul_of_nonneg_left a h.le
      have e : u*(u/pr f m j/s-1) = (u^2/pr f m j)/s - u := by ring
      rw [e] at w
      linarith
  refine (sum_le_sum b).trans (le_of_eq ?_)
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_sub_distrib,← sum_div,
    chi_second hF,← sum_mul,hF.sum,hF.one,div_self s0.ne']
  ring

theorem evaluated_facts (hc : 0 < c) (hm : 0 < m) (hn : 1 < n) (hn' : 1/(n:ℝ) ≤ c)
    {u : ℕ → ℝ} (hF : MassFacts f c n m u) (hK : 1 ≤ K) (hu : ∀ j ∈ range m, u j ≤ K*pr f m j) :
    ∑ j ∈ range m, evaluated n m u j = 1 ∧ ∀ j ∈ range m,
      1/((n:ℝ)*m) ≤ evaluated n m u j ∧ evaluated n m u j ≤ (K+1)*pr f m j ∧
      |evaluated n m u j - u j| ≤ (K+1/c)/n*pr f m j := by
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have mp' : (0:ℝ) < m := by linarith
  by_cases he : ∃ i ∈ range m, u i = 0
  · have e (j) : evaluated n m u j = mixed n m (u j) := by simp only [evaluated,ite_eq_left he]
    have w : 0 ≤ 1-1/(n:ℝ) := sub_nonneg.mpr ((div_le_one np).mpr h1.le)
    constructor
    · simp only [e,mixed]
      rw [sum_add_distrib,← mul_sum,hF.sum,sum_const,card_range,nsmul_eq_mul]
      field_simp; ring
    · intro j hj
      have hp := hF.pos j hj
      have l := (div_le_iff₀ mp').mp (hF.low j hj)
      have z : 1/((n:ℝ)*m) ≤ (1/c)/n*pr f m j := by
        rw [div_div,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have z' : (1/c)/n ≤ 1 := by
        rw [div_div,div_le_one (by positivity),mul_comm]
        exact (div_le_iff₀ hc).mp (by rw [div_le_iff₀ np] at hn'; rw [div_le_iff₀ hc]; linarith)
      have u0 := hF.nonneg j hj
      have un : u j/n ≤ K*pr f m j/n := div_le_div_of_nonneg_right (hu j hj) np.le
      rw [e,mixed]
      refine ⟨le_add_of_nonneg_left (mul_nonneg w u0),?_,?_⟩
      · have a : (1-1/(n:ℝ))*u j ≤ u j := mul_le_of_le_one_left u0 (by
          have : 0 ≤ 1/(n:ℝ) := by positivity
          linarith)
        linarith [hu j hj,mul_le_mul_of_nonneg_right z' hp.le]
      · have e2 : (1-1/(n:ℝ))*u j + 1/((n:ℝ)*m) - u j = 1/((n:ℝ)*m) - u j/n := by ring
        have e3 : (K+1/c)/n*pr f m j = K*pr f m j/n + (1/c)/n*pr f m j := by ring
        have : 0 ≤ u j/n := by positivity
        have : 0 ≤ 1/((n:ℝ)*m) := by positivity
        rw [e2,e3,abs_le]
        constructor <;> linarith
  · have e (j) : evaluated n m u j = u j := by simp only [evaluated,ite_eq_right he]
    simp only [e]
    refine ⟨hF.sum,fun j hj => ?_⟩
    have hp := hF.pos j hj
    refine ⟨?_,by linarith [hu j hj],?_⟩
    · refine le_trans ?_ ((hF.atom j hj).resolve_left fun z => he ⟨j,hj,z⟩)
      exact one_div_le_one_div_of_le np (le_mul_of_one_le_right np.le mp)
    · rw [sub_self,abs_zero]; positivity

theorem gapTest_sum (hm : 0 < m) (hF : MassFacts f c n m (masses (data m X)))
    (h1 : ∑ j ∈ range m, evaluated n m (masses (data m X)) j = 1)
    (h0 : ∀ j ∈ range m, 0 < evaluated n m (masses (data m X)) j) :
    gapTest f m X = ∑ j ∈ range m, forward (pr f m j) (evaluated n m (masses (data m X)) j) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  simp only [gapTest,test,base,empirical,forward]
  rw [sum_sub_distrib,sum_add_distrib,hF.one,h1,sub_neg_eq_add,neg_add_eq_sub,
    ← sum_sub_distrib,add_sub_cancel_right]
  refine sum_congr rfl fun j hj => ?_
  have hp := hF.pos j hj
  have h := h0 j hj
  rw [log_div hp.ne' h.ne',log_mul hm'.ne' h.ne',log_mul hm'.ne' hp.ne']; ring

theorem gapTest_lower (hc : 0 < c) (hm : 0 < m) (hn : 1 < n) (hn' : 1/(n:ℝ) ≤ c)
    (hF : MassFacts f c n m (masses (data m X))) (hK : 1 ≤ K)
    (hu : ∀ j ∈ range m, masses (data m X) j ≤ K*pr f m j) :
    (chi f m X/2 - ((K+1/c)/n)^2)/(4*(K+1)) ≤ gapTest f m X := by
  have np : (0:ℝ) < n := by positivity
  have mp : (0:ℝ) < m := by positivity
  obtain ⟨s,h⟩ := evaluated_facts hc hm hn hn' hF hK hu
  have pos (j) (hj : j ∈ range m) : 0 < evaluated n m (masses (data m X)) j :=
    lt_of_lt_of_le (by positivity) (h j hj).1
  rw [gapTest_sum hm hF s pos,chi_sum hF]
  have b (j) (hj : j ∈ range m) :
      ((masses (data m X) j - pr f m j)^2/pr f m j/2 - ((K+1/c)/n)^2*pr f m j)/(4*(K+1)) ≤
      forward (pr f m j) (evaluated n m (masses (data m X)) j) := by
    have hp := hF.pos j hj
    obtain ⟨_,b,d⟩ := h j hj
    refine le_trans ?_ (forward_lower hp (pos j hj) (by linarith : 1 ≤ K+1) b)
    set u := masses (data m X) j
    set v := evaluated n m (masses (data m X)) j
    set p := pr f m j
    have q : (v-u)^2 ≤ ((K+1/c)/n)^2*p^2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) d 2
      rwa [sq_abs,mul_pow] at this
    rw [show (v-p)^2/(4*(K+1)*p) = ((v-p)^2/p)/(4*(K+1)) by field_simp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ hp]
    have e : ((u-p)^2/p/2 - ((K+1/c)/n)^2*p)*p = (u-p)^2/2 - ((K+1/c)/n)^2*p^2 := by
      field_simp
    rw [e]
    nlinarith [sq_nonneg ((v-p)-(u-v)),sq_nonneg (u-p-2*(v-p))]
  refine le_trans (le_of_eq ?_) (sum_le_sum b)
  rw [← sum_div,sum_sub_distrib,← sum_div,← mul_sum,hF.one,mul_one]

theorem gap_local (hm : 0 < m) (hF : MassFacts f c n m (masses (data m X)))
    (hd : δ ≤ 1/2) (h : ∀ j ∈ range m, |masses (data m X) j - pr f m j| ≤ δ*pr f m j) :
    |gapTrain f m X - chi f m X/2| ≤ 4*δ*chi f m X ∧
    |gapTest f m X - chi f m X/2| ≤ 4*δ*chi f m X := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have half (j) (hj : j ∈ range m) : |masses (data m X) j - pr f m j| ≤ pr f m j/2 :=
    (h j hj).trans (by nlinarith [hF.pos j hj])
  have pos (j) (hj : j ∈ range m) : 0 < masses (data m X) j := by
    linarith [hF.pos j hj,(abs_le.mp (half j hj)).1]
  have ev : evaluated n m (masses (data m X)) = masses (data m X) := by
    have z : ¬ ∃ j ∈ range m, masses (data m X) j = 0 := by
      rintro ⟨j,hj,w⟩
      exact (pos j hj).ne' w
    funext j; simp only [evaluated,ite_eq_right z]
  have cu (j) (hj : j ∈ range m) : cubic (pr f m j) (masses (data m X) j) ≤
      δ*((masses (data m X) j - pr f m j)^2/pr f m j) := by
    have hp := hF.pos j hj
    unfold cubic
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hp,pow_succ,sq_abs]
    calc
      _ ≤ (masses (data m X) j - pr f m j)^2*(δ*pr f m j)*pr f m j := by
        gcongr; exact h j hj
      _ = _ := by ring
  have cb (j) (hj : j ∈ range m) := cell_bounds hm' (hF.pos j hj) (half j hj)
  have q : chi f m X/2 = ∑ j ∈ range m, pearson (pr f m j) (masses (data m X) j) := by
    unfold chi quadratic; ring
  have cp (j) (hj : j ∈ range m) : 0 ≤ cubic (pr f m j) (masses (data m X) j) := by
    unfold cubic; positivity
  constructor
  · rw [gapTrain_sum hm hF,q,← sum_sub_distrib,chi_sum hF,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    linarith [(cb j hj).2.1,cu j hj]
  · rw [gapTest_sum hm hF (by rw [ev]; exact hF.sum) (by rw [ev]; exact pos),ev,q,
      ← sum_sub_distrib,chi_sum hF,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    linarith [(cb j hj).1,cu j hj,cp j hj]

theorem gapTest_nonneg (hc : 0 < c) (hm : 0 < m) (hn : 1 < n) (hn' : 1/(n:ℝ) ≤ c)
    (hF : MassFacts f c n m (masses (data m X))) : 0 ≤ gapTest f m X := by
  have mp : (0:ℝ) < m := by positivity
  have np : (0:ℝ) < n := by positivity
  have hK : 1 ≤ max 1 (m/c) := le_max_left _ _
  obtain ⟨s,h⟩ := evaluated_facts hc hm hn hn' hF hK (fun j hj => by
    refine (hF.le_one j hj).trans ?_
    have := hF.low j hj
    calc (1:ℝ) = m/c*(c/m) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _)
  have pos (j) (hj : j ∈ range m) : 0 < evaluated n m (masses (data m X)) j :=
    lt_of_lt_of_le (by positivity) (h j hj).1
  rw [gapTest_sum hm hF s pos]
  refine sum_nonneg fun j hj => ?_
  have hp := hF.pos j hj
  exact (div_nonneg (sq_nonneg _) (by positivity)).trans
    (forward_lower hp (pos j hj) (by linarith) (h j hj).2.1)

/-- Training contrast up to the entropy of the empirical cell masses. -/
theorem train_bounds (hm : 0 < m) (hn : 0 < n) (hF : MassFacts f c n m (masses (data m X))) :
    -log m ≤ train false m X ∧ train false m X ≤ log n - log m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have b (j) (hj : j ∈ range m) :
      masses (data m X) j * (log m - log n) ≤
        masses (data m X) j * log (m*masses (data m X) j) ∧
      masses (data m X) j * log (m*masses (data m X) j) ≤ masses (data m X) j * log m := by
    rcases hF.atom j hj with h|h
    · simp [h]
    · have p : 0 < masses (data m X) j := lt_of_lt_of_le (by positivity) h
      have l := log_le_log (by positivity) h
      rw [log_div one_ne_zero np.ne',log_one] at l
      have l' := log_nonpos p.le (hF.le_one j hj)
      rw [log_mul hm'.ne' p.ne']
      constructor <;> exact mul_le_mul_of_nonneg_left (by linarith) p.le
  have a := sum_le_sum fun j hj => (b j hj).1
  have a' := sum_le_sum fun j hj => (b j hj).2
  rw [← sum_mul,hF.sum,one_mul] at a a'
  simp only [train,Bool.false_eq_true,ite_false,empirical]
  constructor <;> linarith

theorem evaluated_low (hm : 0 < m) (hn : 1 < n) {u : ℕ → ℝ} (hF : MassFacts f c n m u) :
    ∀ j ∈ range m, 1/((n:ℝ)*m) ≤ evaluated n m u j ∧ evaluated n m u j ≤ 1 := by
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have sm : 1/((n:ℝ)*m) ≤ 1/n := one_div_le_one_div_of_le np (le_mul_of_one_le_right np.le mp)
  intro j hj
  by_cases he : ∃ i ∈ range m, u i = 0
  · have w : 0 ≤ 1-1/(n:ℝ) := sub_nonneg.mpr ((div_le_one np).mpr h1.le)
    simp only [evaluated,ite_eq_left he,mixed]
    refine ⟨le_add_of_nonneg_left (mul_nonneg w (hF.nonneg j hj)),?_⟩
    linarith [mul_le_of_le_one_right w (hF.le_one j hj)]
  · simp only [evaluated,ite_eq_right he]
    exact ⟨sm.trans ((hF.atom j hj).resolve_left fun z => he ⟨j,hj,z⟩),hF.le_one j hj⟩

theorem test_le (hm : 0 < m) (hn : 1 < n) (hF : MassFacts f c n m (masses (data m X))) :
    test f m X ≤ log n := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have np : (0:ℝ) < n := by positivity
  have b (j) (hj : j ∈ range m) : pr f m j * (-log n) ≤
      pr f m j * log (m*evaluated n m (masses (data m X)) j) := by
    refine mul_le_mul_of_nonneg_left ?_ (hF.pos j hj).le
    have h := (evaluated_low hm hn hF j hj).1
    have := mul_le_mul_of_nonneg_left h hm'.le
    rw [show (m:ℝ)*(1/(n*m)) = 1/n by field_simp] at this
    have l := log_le_log (by positivity) this
    rwa [log_div one_ne_zero np.ne',log_one,zero_sub] at l
  have a := sum_le_sum b
  rw [← sum_mul,hF.one,one_mul] at a
  unfold test empirical
  linarith

theorem test_fine (hm : n < m) (hn : 1 < n) (hB : ∀ j ∈ range m, pr f m j ≤ F/m)
    (hF : MassFacts f c n m (masses (data m X))) :
    log n - F*n/m*(log m + log n) ≤ test f m X := by
  have mz : 0 < m := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast mz
  have np : (0:ℝ) < n := by positivity
  set u := masses (data m X)
  have occ : (((range m).filter fun j => u j ≠ 0).card:ℝ) ≤ n := by
    have a : ∑ j ∈ (range m).filter (fun j => u j ≠ 0), 1/(n:ℝ) ≤ 1 := by
      refine le_trans ?_ hF.sum.le
      refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun j hj _ => hF.nonneg j hj)
      obtain ⟨h,h'⟩ := mem_filter.mp hj
      exact (hF.atom j h).resolve_left h'
    rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_one np] at a
    exact a
  have he : ∃ i ∈ range m, u i = 0 := by
    by_contra! h
    rw [filter_eq_self.mpr h,card_range] at occ
    have : (n:ℝ) < m := by exact_mod_cast hm
    linarith
  have lm : 0 ≤ log (m:ℝ) := log_natCast_nonneg m
  have ln : 0 ≤ log (n:ℝ) := log_natCast_nonneg n
  have b (j) (hj : j ∈ range m) : pr f m j * log (m*evaluated n m u j) ≤
      pr f m j*(-log n) + if u j ≠ 0 then F/m*(log m+log n) else 0 := by
    have hp := hF.pos j hj
    by_cases z : u j = 0
    · have e : (m:ℝ)*evaluated n m u j = 1/n := by
        simp only [evaluated,ite_eq_left he,z,mixed]
        field_simp; ring
      simp only [z,ne_eq,not_true_eq_false,ite_false,add_zero]
      rw [e,log_div one_ne_zero np.ne',log_one,zero_sub]
    · simp only [z,ne_eq,not_false_eq_true,ite_true]
      obtain ⟨q,q'⟩ := evaluated_low mz hn hF j hj
      have p : 0 < evaluated n m u j := lt_of_lt_of_le (by positivity) q
      have l : log (m*evaluated n m u j) ≤ log m :=
        log_le_log (by positivity) (mul_le_of_le_one_right hm'.le q')
      have r := mul_le_mul_of_nonneg_left l hp.le
      have r' := mul_le_mul_of_nonneg_right (hB j hj) (add_nonneg lm ln)
      linarith
  have a := sum_le_sum b
  rw [sum_add_distrib,← sum_mul,hF.one,one_mul,← sum_filter,sum_const,nsmul_eq_mul] at a
  have q : (((range m).filter fun j => u j ≠ 0).card:ℝ)*(F/m*(log m+log n)) ≤
      n*(F/m*(log m+log n)) := by
    refine mul_le_mul_of_nonneg_right occ (mul_nonneg ?_ (add_nonneg lm ln))
    have h0 : 0 ∈ range m := mem_range.mpr mz
    exact (hF.pos 0 h0).le.trans (hB 0 h0)
  unfold test empirical
  have : F*n/m*(log m+log n) = n*(F/m*(log m+log n)) := by ring
  rw [this]
  linarith

end OracleCount.RegularSecond.AIC.LogScore
