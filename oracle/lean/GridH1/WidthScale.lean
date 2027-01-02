module
public import GridCounts.Order

/-! # Uniform width bounds for the critical walk

Below a sufficiently small fixed fraction of n² the critical walk is tall
and Q²/G is small. The cap b/T also leaves enough room for the walk, and
a cap active at the first band forces H to dominate the logarithmic cost. -/

open Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {n G Q : ℕ} {H B K b z x : ℝ}

private theorem walk_height (np : 0 < n) (gp : 0 < G) (hp : 0 < H)
    (ql : criticalSize n G ≤ Q) (eq : H^2 = (n:ℝ)/G*Q) :
    (n:ℝ)^2 ≤ H^5*G := by
  have qp := criticalSize_pos np gp
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ = ((n:ℝ)/G*criticalSize n G)^5*G^2 := by rw [mul_pow,criticalSize_pow]; field_simp
    _ ≤ ((n:ℝ)/G*Q)^5*G^2 := by gcongr
    _ = _ := by rw [← eq]; ring

private theorem walk_ceiling (np : 0 < n) (gp : 0 < G) (bp : 0 < B)
    (xp : 0 < x) (sz : (n:ℝ) = x^12) (gl : x^9 ≤ G)
    (qu : (Q:ℝ) ≤ B*criticalSize n G) (eq : H^2 = (n:ℝ)/G*Q) :
    H^2 ≤ B*x^6 := by
  have rate : (n:ℝ)/G*criticalSize n G ≤ x^6 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity) ?_
    rw [mul_pow,criticalSize_pow]
    calc
      _ = (n:ℝ)^4/G^2 := by field_simp
      _ ≤ (n:ℝ)^4/(x^9)^2 := by gcongr
      _ = _ := by rw [sz]; field_simp
  rw [eq]
  exact (mul_le_mul_of_nonneg_left qu (by positivity : 0 ≤ (n:ℝ)/G)).trans
    ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left rate bp.le))

private theorem walk_width (np : 0 < n) (gp : 0 < G) (hK : 1 ≤ K) (bp : 0 < B)
    (gu : (G:ℝ)*(256*K^3*B^2)^5 ≤ (n:ℝ)^2)
    (qu : (Q:ℝ) ≤ B*criticalSize n G) (qp : (0:ℝ) < Q) (eq : H^2 = (n:ℝ)/G*Q) :
    K ≤ G*(1/(16*K)/(Q:ℝ))^2 ∧ K*H^2 ≤ n*(1/(16*K)/(Q:ℝ)) := by
  have kp := zero_lt_one.trans_le hK
  have big : 256*K^3*(Q:ℝ)^2 ≤ G := by
    calc
      _ ≤ 256*K^3*(B*criticalSize n G)^2 := by gcongr
      _ = (256*K^3*B^2)*criticalSize n G^2 := by ring
      _ ≤ _ := by
        refine le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity) ?_
        rw [mul_pow,← pow_mul,Nat.mul_comm 2 5,pow_mul,criticalSize_pow]
        calc _ = (G:ℝ)*(256*K^3*B^2)^5*G^5/n^2 := by field_simp
          _ ≤ (n:ℝ)^2*G^5/n^2 := by gcongr
          _ = _ := by field_simp
  have small : 16*K^2*(Q:ℝ)^2 ≤ G := by
    refine le_trans ?_ big
    gcongr <;> norm_num
  constructor
  · field_simp
    linarith only [big]
  · rw [eq]
    field_simp
    linarith only [small]

private theorem cap_growth (np : 0 < n) (gp : 0 < G) (hp : 0 < H) (hb : 0 < b)
    (hz : 0 < z) (kp : 0 < K) (hx : 1 ≤ x) (sz : (n:ℝ) = x^12)
    (big : z*(13*K)^4 ≤ x*b) (lg : 1+log n ≤ 13*x)
    (h5 : (n:ℝ)^2 ≤ H^5*G) (cap : b/x^4 ≤ z*((n:ℝ)/G)/H) :
    K*(1+log n) ≤ H := by
  have xp := zero_lt_one.trans_le hx
  have rate : b*G*H ≤ z*n*x^4 := by field_simp at cap; linarith only [cap]
  have low : b*n ≤ z*x^4*H^4 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by positivity)
    calc
      _ = b*(n:ℝ)^2 := by ring
      _ ≤ b*(H^5*G) := by gcongr
      _ = b*G*H*H^4 := by ring
      _ ≤ z*n*x^4*H^4 := by gcongr
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left lg kp.le).trans ?_
  refine le_of_pow_le_pow_left₀ (n := 4) (by decide) hp.le ?_
  apply le_of_mul_le_mul_left _ (show 0 < z*x^4 by positivity)
  calc
    _ = z*(13*K)^4*x^8 := by ring
    _ ≤ x*b*x^8 := by gcongr
    _ = b*x^9 := by ring
    _ ≤ b*x^12 := by gcongr; norm_num
    _ ≤ _ := by rwa [← sz]

/-- The same constants work for every deterministic walk width Q in the
critical range. The implication at the end applies when the first band
needs the cap b/T. -/
theorem width_scale (hB : 1 ≤ B) (hK : 1 ≤ K) (hb : 0 < b) (hz : 0 < z) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ (G Q : ℕ) (T H : ℝ),
      (n:ℝ) = T^3 → (n:ℝ)^(3/4:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^2/D →
      criticalSize n G ≤ Q → (Q:ℝ) ≤ B*criticalSize n G → 0 < H → H^2 = (n:ℝ)/G*Q →
      let w := min (1/(16*K)/(Q:ℝ)) (b/T)
      0 < T ∧ 2*T ≤ G ∧ K ≤ H ∧ H ≤ T ∧ (n:ℝ)^2 ≤ H^5*G ∧ K ≤ gridOrder n G ∧
      1+log n ≤ b*T ∧ K ≤ G*w^2 ∧ K*H^2 ≤ n*w ∧
      (b/T ≤ z*((n:ℝ)/G)/H → K*(1+log n) ≤ H) := by
  let D := max (K^5) ((256*K^3*B^2)^5)
  have hd : 1 ≤ D := (one_le_pow₀ hK).trans (le_max_left _ _)
  have kp := zero_lt_one.trans_le hK
  have bp := zero_lt_one.trans_le hB
  refine ⟨D,hd,?_⟩
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^(1/12:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually_ge_atTop 2, grow.eventually_ge_atTop B,
    grow.eventually_ge_atTop (13/b), grow.eventually_ge_atTop (K/b^2),
    grow.eventually_ge_atTop (K*B/b), grow.eventually_ge_atTop (z*(13*K)^4/b)]
    with n h2 hxb hlog mesh rad active G Q T H hn gl gu ql qu hp eq
  let x := (n:ℝ)^(1/12:ℝ)
  change 2 ≤ x at h2
  have hx : 1 ≤ x := by linarith
  have xp := zero_lt_one.trans_le hx
  have sz : (n:ℝ) = x^12 := by
    unfold x
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  have tx : T = x^4 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    change T^3 = (x^4)^3
    rw [← hn,sz]; ring
  have low : x^9 ≤ G := by
    unfold x
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
    exact gl
  have np : 0 < n := by
    have : (0:ℝ) < n := by rw [sz]; positivity
    exact_mod_cast this
  have gg : (0:ℝ) < G := lt_of_lt_of_le (by positivity) low
  have gp : 0 < G := by exact_mod_cast gg
  have qp := (criticalSize_pos np gp).trans_le ql
  have tp : 0 < T := by rw [tx]; positivity
  have tg : 2*T ≤ G := by
    rw [tx]
    calc _ ≤ x*x^4 := by gcongr
      _ = x^5 := by ring
      _ ≤ x^9 := by gcongr; norm_num
      _ ≤ _ := low
  have h5 := walk_height np gp hp ql eq
  have bound := (le_div_iff₀ (zero_lt_one.trans_le hd)).mp gu
  have kh : K ≤ H := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by decide) hp.le ?_
    apply le_of_mul_le_mul_left _ gg
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) gg.le).trans
      (bound.trans (h5.trans_eq (mul_comm _ _)))
  have hu := walk_ceiling np gp bp xp sz low qu eq
  have ht : H ≤ T := by
    refine le_of_sq_le_sq (hu.trans ?_) tp.le
    rw [tx]
    calc _ ≤ x*x^6 := mul_le_mul_of_nonneg_right hxb (by positivity)
      _ = x^7 := by ring
      _ ≤ x^8 := by gcongr; norm_num
      _ = _ := by ring
  have lg : 1+log n ≤ 13*x := by
    have h := log_le_rpow_div (Nat.cast_nonneg n) (by norm_num : (0:ℝ)<1/12)
    change log n ≤ x/(1/12) at h
    linarith
  have logT : 1+log n ≤ b*T := by
    have h : 13 ≤ x*b := (div_le_iff₀ hb).mp hlog
    rw [tx]
    calc _ ≤ 13*x := lg
      _ ≤ x*b*x := by gcongr
      _ = b*x^2 := by ring
      _ ≤ _ := by gcongr; norm_num
  have coarse : K ≤ G*(b/T)^2 := by
    have h : K ≤ x*b^2 := (div_le_iff₀ (by positivity)).mp mesh
    rw [tx]
    calc _ ≤ x*b^2 := h
      _ = x^9*(b/x^4)^2 := by field_simp
      _ ≤ _ := by gcongr
  have enough : K*H^2 ≤ n*(b/T) := by
    have h : K*B ≤ x*b := (div_le_iff₀ hb).mp rad
    rw [sz,tx]
    calc _ ≤ K*(B*x^6) := by gcongr
      _ = K*B*x^6 := by ring
      _ ≤ x*b*x^6 := by gcongr
      _ = b*x^7 := by ring
      _ ≤ b*x^8 := by gcongr; norm_num
      _ = _ := by field_simp
  have fine := walk_width np gp hK bp
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) gg.le).trans bound) qu qp eq
  refine ⟨tp,tg,kh,ht,h5,(kh.trans ht).trans (le_gridOrder np gp tp hn (by linarith)),
    logT,?_,?_,?_⟩
  · rcases min_choice (1/(16*K)/(Q:ℝ)) (b/T) with h | h
    · rw [h]; exact fine.1
    · rw [h]; exact coarse
  · rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
    exact le_min fine.2 enough
  · rw [tx]
    exact cap_growth np gp hp hb hz kp hx sz ((div_le_iff₀ hb).mp active) lg h5

end OracleCount.GridH1
