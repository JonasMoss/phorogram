module
public import GridH1.LargestBand
public import GridH1.ArithmeticScale

/-! Simultaneous scale bounds for the arithmetic walk at the critical grid. -/
open Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

private theorem root_power (n m : ℕ) :
    bandRoot n ^ m = (n:ℝ)^((1/240:ℝ)*m) :=
  (Real.rpow_mul_natCast (Nat.cast_nonneg _) _ _).symm

private theorem fifth_bounds {x M q G : ℝ} (hx : 0 < x) (hm : 1 ≤ M)
    (gl : x^320/M ≤ G) (gu : G ≤ M*x^320)
    (hq : 0 < q) (eq : q^5 = G^3/x^240) :
    x^144/M ≤ q ∧ q ≤ M*x^144 := by
  have mp : 0 < M := by linarith
  have gp := (by positivity : 0 < x^320/M).trans_le gl
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) hq.le
    rw [eq]
    calc
      _ ≤ (x^320/M)^3/x^240 := by field_simp; exact one_le_pow₀ hm
      _ ≤ _ := by gcongr
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
  rw [eq]
  calc
    _ ≤ (M*x^320)^3/x^240 := by gcongr
    _ ≤ _ := by field_simp; exact one_le_pow₀ hm

private theorem square_bounds {x F u v t : ℝ} {i j k : ℕ} (hx : 0 < x) (hf : 0 < F)
    (hu : 0 ≤ u) (ul : x^i/F ≤ u) (uu : u ≤ F*x^i)
    (vl : x^j/F ≤ v) (vu : v ≤ F*x^j) (ht : 0 ≤ t)
    (eq : t^2 = u/v) (ex : 2*k+j = i) :
    x^k/F ≤ t ∧ t ≤ F*x^k := by
  have vp := lt_of_lt_of_le (by positivity : 0 < x^j/F) vl
  have e : x^i = (x^k)^2*x^j := by rw [← pow_mul,← pow_add,mul_comm k,ex]
  constructor
  · apply le_of_sq_le_sq _ ht
    rw [eq]
    calc
      _ = (x^i/F)/(F*x^j) := by rw [e]; field_simp
      _ ≤ _ := by gcongr
  apply le_of_sq_le_sq _ (by positivity)
  rw [eq]
  calc
    _ ≤ (F*x^i)/(x^j/F) := by gcongr
    _ = _ := by rw [e]; field_simp

theorem powers_at {K B : ℝ} (hk : 1 ≤ K) (hb : 1 ≤ B) {n G : ℕ}
    (bound : (B+1)*K ≤ bandRoot n)
    (gl : (n:ℝ)^(4/3:ℝ)/K ≤ G) (gu : (G:ℝ) ≤ K*(n:ℝ)^(4/3:ℝ)) :
      let F := (B+1)*K
      let x := bandRoot n
      let Q := ⌈B*criticalSize n G⌉₊
      let H := √((n:ℝ)/G)*√(Q:ℝ)
      x^320/F ≤ G ∧ (G:ℝ) ≤ F*x^320 ∧ x^144/F ≤ Q ∧ (Q:ℝ) ≤ F*x^144 ∧
      x^32/F ≤ H ∧ H ≤ F*x^32 ∧ x^128/F ≤ gridOrder n G ∧ gridOrder n G ≤ F*x^128 ∧
      n^3 ≤ G^4 ∧ G ≤ n^2 := by
  have mp : 0 < K := by linarith
  intro F x Q H
  have mf : K ≤ F := le_mul_of_one_le_left mp.le (by linarith)
  have fp := mp.trans_le mf
  have xl : F ≤ x := bound
  have xo := hk.trans (mf.trans xl)
  have xp := fp.trans_le xl
  have size : (n:ℝ) = x^240 := by unfold x; rw [root_power]; norm_num
  have eg : (n:ℝ)^(4/3:ℝ) = x^320 := by unfold x; rw [root_power]; norm_num
  rw [eg] at gl gu
  have gp := (by positivity : 0 < x^320/K).trans_le gl
  have np : (0:ℝ) < n := by rw [size]; positivity
  have gn : 0 < G := by exact_mod_cast gp
  have nn : 0 < n := by exact_mod_cast np
  have g₁ : x^320/F ≤ G := le_trans (by gcongr) gl
  have g₂ : (G:ℝ) ≤ F*x^320 := gu.trans (by gcongr)
  have qp := criticalSize_pos nn gn
  obtain ⟨ql,qu⟩ := fifth_bounds xp hk gl gu qp
    (by rw [criticalSize_pow,size])
  have cl : x^144/F ≤ criticalSize n G := le_trans (by gcongr) ql
  have cu : criticalSize n G ≤ F*x^144 := qu.trans (by gcongr)
  have q1 : x^144/F ≤ Q := cl.trans ((le_mul_of_one_le_left qp.le hb).trans (Nat.le_ceil _))
  have bp : 0 < B := by linarith
  have q2 : (Q:ℝ) ≤ F*x^144 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ B*criticalSize n G)).le.trans ?_
    unfold F
    linarith only [mul_le_mul_of_nonneg_left qu bp.le,
      one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ (n := 144) xo)]
  have rad : H^2 = (x^240*(Q:ℝ))/G := by
    unfold H
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),size,div_mul_eq_mul_div]
  have a1 : x^384/F ≤ x^240*(Q:ℝ) := by
    rw [show x^384/F = x^240*(x^144/F) by ring]
    gcongr
  have a2 : x^240*(Q:ℝ) ≤ F*x^384 := by
    rw [show F*x^384 = x^240*(F*x^144) by ring]
    gcongr
  obtain ⟨h1,h2⟩ := square_bounds (k := 32) xp fp (by positivity) a1 a2 g₁ g₂
    (by unfold H; positivity) rad (by decide)
  have eq : gridOrder n G^2 = x^80*G/criticalSize n G := by
    rw [eq_div_iff qp.ne']
    exact gridOrder_sq nn gn (by positivity) (size.trans (by ring))
  have a3 : x^400/F ≤ x^80*(G:ℝ) := by
    rw [show x^400/F = x^80*(x^320/F) by ring]
    gcongr
  have a4 : x^80*(G:ℝ) ≤ F*x^400 := by
    rw [show F*x^400 = x^80*(F*x^320) by ring]
    gcongr
  obtain ⟨o1,o2⟩ := square_bounds (k := 128) xp fp (by positivity) a3 a4 cl cu
    gridOrder_nonneg eq (by decide)
  refine ⟨g₁,g₂,q1,q2,h1,h2,o1,o2,?_,?_⟩
  · have l : x^319 ≤ G := le_trans (by field_simp; exact xl) g₁
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow,Nat.cast_pow,size,← pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) l 4)
    rw [← pow_mul]
    exact pow_le_pow_right₀ xo (by decide)
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow,size,← pow_mul]
    refine g₂.trans ((mul_le_mul_of_nonneg_right xl (by positivity)).trans ?_)
    rw [← pow_succ']
    exact pow_le_pow_right₀ xo (by decide)

theorem critical_powers {K B : ℝ} (hk : 0 < K) (hb : 1 ≤ B) :
    ∃ F : ℝ, 1 ≤ F ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(4/3:ℝ)/K ≤ G → (G:ℝ) ≤ K*(n:ℝ)^(4/3:ℝ) →
      let x := bandRoot n
      let Q := ⌈B*criticalSize n G⌉₊
      let H := √((n:ℝ)/G)*√(Q:ℝ)
      x^320/F ≤ G ∧ (G:ℝ) ≤ F*x^320 ∧ x^144/F ≤ Q ∧ (Q:ℝ) ≤ F*x^144 ∧
      x^32/F ≤ H ∧ H ≤ F*x^32 ∧ x^128/F ≤ gridOrder n G ∧ gridOrder n G ≤ F*x^128 ∧
      n^3 ≤ G^4 ∧ G ≤ n^2 := by
  let M := max 1 K
  have hm : 1 ≤ M := le_max_left _ _
  have mp : 0 < M := by linarith
  have km : K ≤ M := le_max_right _ _
  let F := (B+1)*M
  have mf : M ≤ F := le_mul_of_one_le_left mp.le (by linarith)
  have fp := mp.trans_le mf
  have kf := km.trans mf
  refine ⟨F,hm.trans mf,?_⟩
  filter_upwards [bandRoot_atTop.eventually (eventually_ge_atTop F)] with n bound G gl gu
  exact powers_at hm hb bound (le_trans (by gcongr) gl) (gu.trans (by gcongr))

/-- The strip at radius H/4 supplies order x^272 sites. The charge for
trimming the ends of one bin is at most a constant times x^144. -/
theorem supply_costs_at {F D c : ℝ} (hf : 1 ≤ F) (hd : 1 ≤ D) (hc : 0 < c) :
    ∀ n : ℕ, 4*D*F ≤ bandRoot n → 96/c ≤ bandRoot n → ∀ (G Q : ℕ) (H : ℝ),
      let x := bandRoot n
      let T := (n:ℝ)^(1/3:ℝ)
      let w : ℝ := 1/x^150
      x^320/F ≤ G → (G:ℝ) ≤ F*x^320 → (Q:ℝ) ≤ F*x^144 →
      x^32/F ≤ H → H ≤ F*x^32 →
      D ≤ H/4 ∧ D*((n:ℝ)/G) ≤ H/4 ∧ H/4 ≤ T ∧ 4 ≤ w*G ∧ 96 ≤ w*(c*T^2) ∧
      c/(4*F^2)*x^272 ≤ c*(H/4)*G/T ∧ 16*(H/4)*G/n+2*Q ≤ (4*F^2+2*F)*x^144 ∧
      D*T ≤ G := by
  have fp : 0 < F := by linarith
  have dp : 0 < D := by linarith
  intro n h₁ h₂ G Q H x T w gl gu qu hl hu
  have large : 4*D*F ≤ x := h₁
  have xl : F ≤ x := by linarith [le_mul_of_one_le_left fp.le hd]
  have xo := hf.trans xl
  have xp := fp.trans_le xl
  have hp := (by positivity : 0 < x^32/F).trans_le hl
  have gp := (by positivity : 0 < x^320/F).trans_le gl
  have sz : (n:ℝ) = x^240 := by unfold x; rw [root_power]; norm_num
  have tm : T = x^80 := by unfold T x; rw [root_power]; norm_num
  have pow (m : ℕ) (hm : 1 ≤ m) : x ≤ x^m := by simpa using pow_le_pow_right₀ xo hm
  have bh : D ≤ H/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
    refine le_trans ?_ hl
    rw [le_div_iff₀ fp]
    linarith [pow 32 (by decide)]
  have ge : (n:ℝ) ≤ G := by
    rw [sz]
    refine le_trans ?_ gl
    field_simp
    exact xl.trans (pow 80 (by decide))
  refine ⟨bh,(mul_le_of_le_one_right dp.le ((div_le_one gp).mpr ge)).trans bh,?_,?_,?_,?_,?_,?_⟩
  · rw [tm]
    refine (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    field_simp
    linarith [pow 48 (by decide)]
  · unfold w
    refine le_trans ?_ (mul_le_mul_of_nonneg_left gl (by positivity))
    field_simp
    linarith [pow 170 (by decide),le_mul_of_one_le_left fp.le hd]
  · unfold w
    rw [tm]
    field_simp
    linarith [(div_le_iff₀ hc).mp (show 96/c ≤ x from h₂),
      mul_le_mul_of_nonneg_right (pow 10 (by decide)) hc.le]
  · rw [tm]
    calc
      _ = c*(x^32/F/4)*(x^320/F)/x^80 := by field_simp
      _ ≤ _ := by gcongr
  · rw [sz]
    calc
      _ ≤ 16*(F*x^32/4)*(F*x^320)/x^240+2*(F*x^144) := by gcongr
      _ = 4*F^2*x^112+2*F*x^144 := by field_simp; ring
      _ ≤ 4*F^2*x^144+2*F*x^144 := by gcongr; norm_num
      _ = _ := by ring
  · rw [tm]
    refine le_trans ?_ gl
    field_simp
    linarith [pow 240 (by decide),mul_pos dp fp]

theorem critical_supply_costs {F D c : ℝ} (hf : 1 ≤ F) (hd : 1 ≤ D) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (G Q : ℕ) (H : ℝ),
      let x := bandRoot n
      let T := (n:ℝ)^(1/3:ℝ)
      let w : ℝ := 1/x^150
      x^320/F ≤ G → (G:ℝ) ≤ F*x^320 → (Q:ℝ) ≤ F*x^144 →
      x^32/F ≤ H → H ≤ F*x^32 →
      D ≤ H/4 ∧ D*((n:ℝ)/G) ≤ H/4 ∧ H/4 ≤ T ∧ 4 ≤ w*G ∧ 96 ≤ w*(c*T^2) ∧
      c/(4*F^2)*x^272 ≤ c*(H/4)*G/T ∧ 16*(H/4)*G/n+2*Q ≤ (4*F^2+2*F)*x^144 ∧
      D*T ≤ G := by
  filter_upwards [bandRoot_atTop.eventually (eventually_ge_atTop (4*D*F)),
    bandRoot_atTop.eventually (eventually_ge_atTop (96/c))] with n h₁ h₂
  exact supply_costs_at hf hd hc n h₁ h₂

end OracleCount.GridH1
