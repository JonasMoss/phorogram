import Greedy.GrownScales

/-!
# Sizes that fit

`sizes`: for large n and large M = 1/(n^(1/3) w), with w at least (log n)^3/n, there are cells, peaks and
scales as in `Scales`. Here r = n^(1/3) and l = log M. The tree stops at width (α log l)^(1/3)/r.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace GrownTree
open GrownNoise

/-- What the sums need to know about the sizes. -/
structure Fits (n u J J' m : ℕ) (b β D l M r ρ H₁ θ q w₀ : ℝ) : Prop where
  u1 : (n:ℝ) ≤ 2*(r*M*u)
  J1 : M/l^4 < 2^(J+1)
  J2 : J+2 ≤ J'
  J3 : (J':ℝ)+1 ≤ 4*l
  q0 : (2:ℝ)^J'*u+u ≤ n*b*q
  D1 : D*Real.log n ≤ √u/2
  t1 : 8*Real.log n/n*((2:ℝ)^J'*u) ≤ 1
  t2 : (θ+√(8*Real.log n/n))*√(4*(2^J*u) : ℕ)*(4*√l+5) ≤ 1
  t3 : ((4*(2^J*u) : ℕ):ℝ)*Real.exp (-((4*√l+5)*√u)^2/2) ≤ tiny (4*√l+5)
  m1 : ∀ i < m, 2^i*H₁ ≤ 1
  m2 : m ≤ n
  ρ1 : ρ ≤ 1
  ρw : ρ ≤ w₀
  ρn : 1 ≤ n*(β*ρ)
  lr : l ≤ r
  Mn : M ≤ n

set_option maxHeartbeats 1000000 in
theorem sizes {b B a β Λ α δ D w₀ : ℝ} (hb : 0 < b) (hB : 1 ≤ B) (_ha : 0 < a) (hβ : 0 < β)
    (hΛ : 0 < Λ) (hα : 0 < α) (hδ : 0 < δ) (_hD : 0 < D) (hw₀ : 0 < w₀)
    (hαa : a*α = 5120*(B+6)^2) (hδa : a*δ = 1536*(B+6)^2) :
    ∃ l₀ L₀ : ℝ, 3 ≤ l₀ ∧ 3 ≤ L₀ ∧ ∀ (n : ℕ) (r M l w : ℝ), 0 < n → 0 < r → r^3 = n → M = Real.exp l →
      w*(r*M) = 1 → l₀ ≤ l → L₀ ≤ Real.log n → Real.log n^3 ≤ n*w → ∃ u J J' m : ℕ,
        Scales n u J J' m b B a β Λ w ((α*Real.log l)^(1/3:ℝ)/r) ((δ*l)^(1/3:ℝ)/r) (δ*l/r)
          (Λ*(δ*l/r)/b) (√(5120*Real.log l)) (fun i => √(1536*l*8^i)) ∧
        Fits n u J J' m b β D l M r ((α*Real.log l)^(1/3:ℝ)/r) ((δ*l)^(1/3:ℝ)/r) (Λ*(δ*l/r)/b)
          ((6*B+6)/b*((δ*l)^(1/3:ℝ)/r)) w₀ := by
  set C := 10368 + Λ*δ/b + α + α/w₀ + 1/β + 32*(B+1)*δ with hC
  clear_value C
  have hCb : 0 < Λ*δ/b := by positivity
  have hCw : 0 < α/w₀ := by positivity
  have hCβ : 0 < 1/β := by positivity
  have hCB : 0 < 32*(B+1)*δ := by positivity
  have ev : ∀ᶠ L : ℝ in atTop, C*L^2 ≤ Real.exp (L/3) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.atTop_div_const (show (0:ℝ) < 3 by norm_num))).const_mul (9*C)
    simp only [mul_zero] at h1
    filter_upwards [h1.eventually_le_const one_pos] with L h2
    simp only [Function.comp, id, Real.exp_neg] at h2
    rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_one (Real.exp_pos _)] at h2
    refine le_trans (le_of_eq ?_) h2; ring
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp ev
  refine ⟨max (max 120 (max (Real.exp (1/α)) (1/δ))) (max (max (2/β) (10/(b*β)))
      (max ((36*Λ*δ/b)^2) (8*B*δ))), max (max 3 L₁) (8*D^2), (by
      refine le_trans (by norm_num) ((le_max_left (120:ℝ) _).trans (le_max_left _ _))),
    (le_max_left _ _).trans (le_max_left _ _), fun n r M l w hn0 hr0 hrn hM hwM hl hL hnw => ?_⟩
  simp only [max_le_iff] at hl hL
  obtain ⟨⟨l3, lα, lδ⟩, ⟨lβ, lbβ⟩, lΛ, lB⟩ := hl
  obtain ⟨⟨L3, L1⟩, LD⟩ := hL
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hl0 : 0 < l := by linarith
  have hM0 : 0 < M := by rw [hM]; exact Real.exp_pos _
  have hlM : l ≤ M := by rw [hM]; linarith [Real.add_one_le_exp l]
  have hM1 : 1 ≤ M := by linarith
  set L := Real.log n with hLd
  have hrL : Real.exp (L/3) = r := by
    have : L = 3*Real.log r := by simp only [L]; rw [← hrn, Real.log_pow]; norm_num
    rw [this, mul_div_cancel_left₀ _ (by norm_num), Real.exp_log hr0]
  have hCr := hL₁ L L1
  rw [hrL] at hCr
  have hw0 : 0 < w := by
    by_contra hneg
    have := mul_nonneg (neg_nonneg.mpr (not_lt.mp hneg)) (mul_pos hr0 hM0).le
    linarith
  -- n w = r^2/M
  have nwM : n*w*M = r^2 := by
    calc n*w*M = r^2*(w*(r*M)) := by rw [← hrn]; ring
      _ = _ := by rw [hwM, mul_one]
  have hL27 : 27 ≤ L^3 := by
    calc (27:ℝ) = 3^3 := by norm_num
      _ ≤ _ := by gcongr
  have nw27 : 27 ≤ n*w := hL27.trans hnw
  have hMr : M ≤ r^2 := by
    rw [← nwM]; exact le_mul_of_one_le_left hM0.le (by linarith)
  have hr1 : 1 ≤ r := by
    by_contra hneg
    have : r^2 < 1 := pow_lt_one₀ hr0.le (not_le.mp hneg) two_ne_zero
    linarith
  have hMn : M ≤ n := hMr.trans (by rw [← hrn]; exact pow_le_pow_right₀ hr1 (by norm_num))
  have hlL : l ≤ L := (Real.le_log_iff_exp_le hn').mpr (hM ▸ hMn)
  clear_value L
  have hL2 : L ≤ L^2 := le_self_pow₀ (by linarith) two_ne_zero
  have hL21 : 1 ≤ L^2 := by linarith
  -- consequences of C L^2 ≤ r
  have big {c : ℝ} (hc : c ≤ C) : c*L^2 ≤ r := (by gcongr : c*L^2 ≤ C*L^2).trans hCr
  have r1 : 10368*L^2 ≤ r := big (by linarith)
  have r2 : (Λ*δ/b+1)*L^2 ≤ r := big (by linarith)
  have r3 : α*L^2 ≤ r := big (by linarith)
  have r4 : α/w₀*L^2 ≤ r := big (by linarith)
  have r5 : 1/β*L^2 ≤ r := big (by linarith)
  have r6 : 32*(B+1)*δ*L^2 ≤ r := big (by linarith)
  have hlr : l ≤ r := by linarith
  -- the cube roots
  have hll1 : 1 ≤ Real.log l := by
    rw [Real.le_log_iff_exp_le hl0]; linarith [Real.exp_one_lt_three]
  have hll2 : Real.log l ≤ l := by linarith [Real.log_le_sub_one_of_pos hl0]
  have hαl : 1 ≤ α*Real.log l := by
    have := (Real.le_log_iff_exp_le hl0).mpr lα
    rwa [div_le_iff₀' hα] at this
  have hδl : 1 ≤ δ*l := by rwa [div_le_iff₀' hδ] at lδ
  obtain ⟨g1, g2, g3⟩ := cube_rt (show 0 ≤ α*Real.log l by linarith)
  obtain ⟨G1, G2, G3⟩ := cube_rt (show 0 ≤ δ*l by linarith)
  obtain ⟨g4, g5⟩ := g2 hαl
  obtain ⟨G4, G5⟩ := G2 hδl
  set g := (α*Real.log l)^(1/3:ℝ)
  set G := (δ*l)^(1/3:ℝ)
  clear_value g G
  -- the cells
  set u := ⌊n*w⌋₊
  have u1 : (u:ℝ) ≤ n*w := Nat.floor_le (by positivity)
  have u2 : n*w < u+1 := Nat.lt_floor_add_one _
  have u26' : 26 ≤ u := Nat.le_floor (by push_cast; linarith)
  clear_value u
  have u26 : (26:ℝ) ≤ u := by exact_mod_cast u26'
  have u0 : 0 < u := by exact_mod_cast (show (0:ℝ) < u by linarith)
  have u3 : n*w ≤ 2*u := by linarith
  have uM : r^2 ≤ 2*u*M := by rw [← nwM]; gcongr
  have uM2 : u*M ≤ r^2 := by rw [← nwM]; gcongr
  have hu5 : 5 ≤ √(u:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  -- the peak
  have hlp : l^4 ≤ M := by
    have := Real.pow_div_factorial_le_exp l hl0.le 5
    rw [← hM, div_le_iff₀ (by positivity)] at this
    norm_num [Nat.factorial] at this
    have h2 : l^4*120 ≤ l^4*l := by gcongr
    linarith [show l^4*l = l^5 by ring]
  have hl41 : 1 ≤ l^4 := one_le_pow₀ (by linarith)
  obtain ⟨J, J1, J2⟩ := exists_nat_pow_near (show 1 ≤ M/l^4 by rwa [one_le_div (by positivity)])
    one_lt_two
  have J3 : (2:ℝ)^J*l^4 ≤ M := by rwa [le_div_iff₀ (by positivity)] at J1
  have J0 : (1:ℝ) ≤ 2^J := one_le_pow₀ one_le_two
  have Ju : 2^J*u*l^4 ≤ r^2 := by
    calc 2^J*u*l^4 = u*(2^J*l^4) := by ring
      _ ≤ u*M := by gcongr
      _ ≤ _ := uM2
  have hl2 : 1 ≤ l^2 := one_le_pow₀ (by linarith)
  have sJ : √(4*(2^J*u) : ℕ)*l^2 ≤ 2*r := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    calc 4*(2^J*u)*(l^2)^2 = 4*(2^J*u*l^4) := by ring
      _ ≤ 4*r^2 := by gcongr
      _ = _ := by ring
  -- the slope
  set s := √l with hsd
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith)
  have hs0 : 0 < s := by linarith
  have hss : s*s = l := Real.mul_self_sqrt hl0.le
  have hsl : s ≤ l := by
    rw [← hss]; exact le_mul_of_one_le_left hs0.le hs1
  have hsΛ : 36*Λ*δ/b ≤ s := Real.le_sqrt_of_sq_le lΛ
  clear_value s
  set S := √(4*(2^J*u) : ℕ) with hSd
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have huS : √(u:ℝ) ≤ S := Real.sqrt_le_sqrt (by
    push_cast
    have : 1*(u:ℝ) ≤ 2^J*u := by gcongr
    linarith)
  have x9 : 4*s+5 ≤ 9*s := by linarith
  clear_value S
  set θ := Λ*(δ*l/r)/b with hθ
  have hθ0 : 0 ≤ θ := by positivity
  clear_value θ
  have slope1 : θ*S*(4*s+5) ≤ 1/2 := by
    have h1 : S*l^2 ≤ 2*r := sJ
    have h2 : 36*Λ*δ ≤ s*b := by rwa [div_le_iff₀ hb] at hsΛ
    have h3 : θ*S*(9*s)*(l^2*(2*b)) ≤ l^2*b := by
      calc θ*S*(9*s)*(l^2*(2*b)) = 18*Λ*δ*l*s*(S*l^2)/r := by rw [hθ]; field_simp; ring
        _ ≤ 18*Λ*δ*l*s*(2*r)/r := by gcongr
        _ = 36*Λ*δ*s*l := by field_simp; norm_num
        _ ≤ s*b*s*l := by gcongr
        _ = b*l*(s*s) := by ring
        _ = _ := by rw [hss]; ring
    have h4 : 0 < l^2*(2*b) := by positivity
    calc θ*S*(4*s+5) ≤ θ*S*(9*s) := by gcongr
      _ ≤ l^2*b/(l^2*(2*b)) := by rwa [le_div_iff₀ h4]
      _ = _ := by field_simp
  set θ₁ := √(8*L/n) with hθ₁
  have hθ₁0 : 0 ≤ θ₁ := Real.sqrt_nonneg _
  have hL0 : 0 < L := by linarith
  have θr : θ₁*r ≤ 1/36 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by positivity), ← hrn]
    have : 8*L/r^3*r^2 = 8*L/r := by field_simp
    rw [this, div_le_iff₀ hr0]
    linarith
  clear_value θ₁
  have slope2 : θ₁*S*(4*s+5) ≤ 1/2 := by
    have h3 : S*s ≤ 2*r := by
      refine le_trans ?_ sJ
      gcongr; exact hsl.trans (le_self_pow₀ (by linarith) two_ne_zero)
    calc θ₁*S*(4*s+5) ≤ θ₁*S*(9*s) := by gcongr
      _ = 9*θ₁*(S*s) := by ring
      _ ≤ 9*θ₁*(2*r) := by gcongr
      _ = 18*(θ₁*r) := by ring
      _ ≤ _ := by linarith
  -- the largest scale of a jump
  set Q := 2*M*B*G+2 with hQ
  have hBG : 1 ≤ B*G := one_le_mul_of_one_le_of_one_le hB G4
  clear_value Q
  have hQ1 : 1 ≤ Q := by
    have : 0 ≤ 2*M*B*G := by positivity
    linarith
  obtain ⟨J', j1, j2⟩ := two_pow_near hQ1
  have hMQ : M ≤ Q := by
    have : M*1 ≤ M*(B*G) := by gcongr
    linarith
  have jJ : J+2 ≤ J' := by
    by_contra hneg
    have h1 : (2:ℝ)^(J'+1) ≤ 2^(J+2) := pow_le_pow_right₀ one_le_two (by omega)
    have h2 : (2:ℝ)^(J'+1) = 2*2^J' := by ring
    have h3 : (2:ℝ)^(J+2) = 4*2^J := by ring
    have h4 : (2:ℝ)^J*4 ≤ 2^J*l^4 := by
      gcongr
      calc (4:ℝ) ≤ l := by linarith
        _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have jl : (J':ℝ)+1 ≤ 4*l := by
    have h1 : 4*(B*G)+4 ≤ M := by
      have a1 := Real.quadratic_le_exp_of_nonneg hl0.le
      rw [← hM] at a1
      have a2 : 4*(B*G) ≤ 4*(B*(δ*l)) := by gcongr
      have a3 : 8*B*δ*l ≤ l*l := by gcongr
      linarith
    have h2 : (2:ℝ)^J' ≤ M*M := by
      calc (2:ℝ)^J' ≤ 2*Q := j2
        _ = M*(4*(B*G)) + 4*1 := by rw [hQ]; ring
        _ ≤ M*(4*(B*G)) + 4*M := by gcongr
        _ = M*(4*(B*G)+4) := by ring
        _ ≤ _ := by gcongr
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul hM0.ne' hM0.ne', hM, Real.log_exp] at h3
    have h4 := Real.log_two_gt_d9
    have h5 : (J':ℝ)*(2/3) ≤ J'*Real.log 2 := by gcongr; linarith
    linarith
  have hfar : n*B*(G/r)+u+1 ≤ 2^J'*u := by
    have h1 : n*B*(G/r) = B*G*r^2 := by rw [← hrn]; field_simp
    calc n*B*(G/r)+u+1 ≤ B*G*(2*u*M)+u+u := by rw [h1]; gcongr; linarith
      _ = Q*u := by rw [hQ]; ring
      _ ≤ _ := by gcongr
  have hup : (2:ℝ)^J'*u ≤ (4*B*G+4)*r^2 := by
    calc (2:ℝ)^J'*u ≤ 2*Q*u := by gcongr
      _ = 4*B*G*(u*M)+4*(u*1) := by rw [hQ]; ring
      _ ≤ 4*B*G*(u*M)+4*(u*M) := by gcongr
      _ = (4*B*G+4)*(u*M) := by ring
      _ ≤ _ := by gcongr
  -- the number of scales
  have hG0 : 0 < G := by linarith
  have hH0 : 0 < G/r := by positivity
  have hGr : G ≤ r := by
    have a1 : δ*l ≤ δ*L^2 := by gcongr; exact hlL.trans hL2
    have a2 : 1*(δ*L^2) ≤ 32*(B+1)*(δ*L^2) := by gcongr; linarith
    linarith
  obtain ⟨i₀, i1, i2⟩ := exists_nat_pow_near (show 1 ≤ r/G by rwa [one_le_div hG0]) one_lt_two
  have hrn1 : r ≤ n := by rw [← hrn]; exact le_self_pow₀ hr1 (by norm_num)
  have him : ∀ i < i₀+1, (2:ℝ)^i*(G/r) ≤ 1 := fun i hi => by
    have : (2:ℝ)^i ≤ 2^i₀ := pow_le_pow_right₀ one_le_two (by omega)
    calc (2:ℝ)^i*(G/r) ≤ r/G*(G/r) := by gcongr; exact this.trans i1
      _ = 1 := by field_simp
  have hmn : i₀+1 ≤ n := by
    have h1 : ((2^i₀ : ℕ):ℝ) ≤ n := by
      push_cast
      exact i1.trans ((div_le_self hr0.le G4).trans hrn1)
    have h2 : 2^i₀ ≤ n := by exact_mod_cast h1
    exact (Nat.lt_two_pow_self (n := i₀)).trans_le h2
  have hθu : θ*√u ≤ 1 := by
    calc θ*√u ≤ θ*S*1 := by rw [mul_one]; gcongr
      _ ≤ θ*S*(4*s+5) := by gcongr; linarith
      _ ≤ _ := by linarith
  have hV0 : 1 ≤ 5120*Real.log l := by linarith
  have hVi (i : ℕ) : 1 ≤ 1536*l*8^i := by
    have : (1:ℝ) ≤ 8^i := one_le_pow₀ (by norm_num)
    have : 1536*l*1 ≤ 1536*l*8^i := by gcongr
    linarith
  have hg0 : 0 < g := by linarith
  have hgr : g ≤ α*L^2 := by
    refine g5.trans ?_
    gcongr; exact hll2.trans (hlL.trans hL2)
  refine ⟨u, J, J', i₀+1, ⟨hn0, u0, hw0, hH0, by positivity, u1, by linarith, ?_, ?_, hfar, ?_, hθu, ?_,
    Real.one_le_sqrt.mpr hV0, ?_, fun i => Real.one_le_sqrt.mpr (hVi i), fun i => ?_, ?_⟩,
    ⟨?_, ?_, jJ, jl, ?_, ?_, ?_, ?_, ?_, him, hmn, ?_, ?_, ?_, hlr, hMn⟩⟩
  · -- the least width is small
    have h1 : 2 ≤ β*M := by
      rw [div_le_iff₀' hβ] at lβ
      exact lβ.trans (by gcongr)
    rw [mul_div_assoc', le_div_iff₀ hr0]
    refine le_of_mul_le_mul_right ?_ hM0
    calc 2*w*r*M = 2*(w*(r*M)) := by ring
      _ = 2*1 := by rw [hwM]
      _ ≤ β*M*1 := by linarith
      _ ≤ β*M*g := by gcongr
      _ = _ := by ring
  · have h1 : 10 ≤ l^4*(b*β) := by
      rw [div_le_iff₀ (by positivity)] at lbβ
      refine lbβ.trans ?_
      gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
    have h2 : n*b*(β*(g/r)/2) = b*β*g*r^2/2 := by rw [← hrn]; field_simp
    rw [h2]
    have h3 : (u:ℝ) ≤ 2^J*u := le_mul_of_one_le_left (by linarith) J0
    have h4 : 10*(2^J*u) ≤ b*β*g*r^2 := by
      calc 10*(2^J*u) ≤ l^4*(b*β)*(2^J*u) := by gcongr
        _ = b*β*1*(2^J*u*l^4) := by ring
        _ ≤ _ := by gcongr
    linarith
  · rw [hθ, div_mul_cancel₀ _ hb.ne']
  · rw [mul_div_assoc', div_lt_iff₀ hr0]
    have h1 : b*((Λ*δ/b+1)*L^2) ≤ b*r := by gcongr
    have h2 : b*((Λ*δ/b+1)*L^2) = Λ*δ*L^2 + b*L^2 := by field_simp
    have h3 : Λ*(δ*l) ≤ Λ*δ*L^2 := by rw [mul_assoc]; gcongr; exact hlL.trans hL2
    have h4 : 0 < b*L^2 := by positivity
    linarith
  · rw [Real.sq_sqrt (by linarith), div_pow, g1, ← hrn]
    refine le_of_eq ?_
    field_simp
    linear_combination (-1)*hαa
  · rw [Real.sq_sqrt (by linarith [hVi i]), mul_pow, div_pow, G1, ← hrn,
      show ((2:ℝ)^i)^3 = 8^i by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    refine le_of_eq ?_
    field_simp
    linear_combination (-1)*hδa
  · have : r/G*(G/r) = 1 := by field_simp
    rw [← this]; gcongr
  · -- number of cells
    rw [← hrn]
    calc r^3 = r*r^2 := by ring
      _ ≤ r*(2*u*M) := by gcongr
      _ = _ := by ring
  · exact J2
  · have h1 : n*b*((6*B+6)/b*(G/r)) = (6*B+6)*G*r^2 := by rw [← hrn]; field_simp
    rw [h1]
    have h2 : (u:ℝ) ≤ r^2 := by
      calc (u:ℝ) ≤ u*M := le_mul_of_one_le_right (by linarith) hM1
        _ ≤ _ := uM2
    have h3 : (4*B*G+4)*r^2+r^2 ≤ (6*B+6)*G*r^2 := by
      have : 4*B*G+5 ≤ (6*B+6)*G := by linarith
      calc _ = (4*B*G+5)*r^2 := by ring
        _ ≤ _ := by gcongr
    linarith
  · rw [← hLd, le_div_iff₀ two_pos]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : L^3 ≤ 2*u := hnw.trans u3
    have h2 : 8*D^2*L^2 ≤ L*L^2 := by gcongr
    calc (D*L*2)^2 = 8*D^2*L^2/2 := by ring
      _ ≤ L*L^2/2 := by gcongr
      _ = L^3/2 := by ring
      _ ≤ _ := by linarith
  · rw [← hLd]
    have h1 : 8*L/n*((2:ℝ)^J'*u) ≤ 8*L/n*((4*B*G+4)*r^2) := by gcongr
    refine h1.trans ?_
    have h2 : 8*L/n*((4*B*G+4)*r^2) = 32*L*(B*G+1)/r := by rw [← hrn]; field_simp; ring
    rw [h2, div_le_one hr0]
    have h3 : B*G+1 ≤ (B+1)*(δ*L) := by
      calc B*G+1 ≤ B*G+G := by linarith
        _ = (B+1)*G := by ring
        _ ≤ (B+1)*(δ*L) := by gcongr; exact G5.trans (by gcongr)
    calc 32*L*(B*G+1) ≤ 32*L*((B+1)*(δ*L)) := by gcongr
      _ = 32*(B+1)*δ*L^2 := by ring
      _ ≤ r := r6
  · rw [← hLd, ← hθ₁, ← hSd, ← hsd]
    calc _ = θ*S*(4*s+5) + θ₁*S*(4*s+5) := by ring
      _ ≤ _ := by linarith
  · -- one step is short
    rw [← hsd]
    have h1 : ((4*(2^J*u) : ℕ):ℝ) ≤ Real.exp (2+L) := by
      have : ((4*(2^J*u) : ℕ):ℝ) ≤ 4*n := by
        push_cast
        have a1 : 2^J*(u:ℝ)*1 ≤ 2^J*u*l^4 := by gcongr
        have a2 : r^2 ≤ n := by rw [← hrn]; exact pow_le_pow_right₀ hr1 (by norm_num)
        linarith
      refine this.trans ?_
      rw [Real.exp_add, hLd, Real.exp_log hn']
      gcongr
      have := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)
      linarith
    unfold tiny
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have h2 : L^3 ≤ 2*u := hnw.trans u3
    have h3 : 9*L ≤ L^3 := by
      calc 9*L = 3^2*L := by norm_num
        _ ≤ L^2*L := by gcongr
        _ = _ := by ring
    have h4 : 25*((u:ℝ)-1) ≤ (4*s+5)^2*(u-1) := by
      have : 0 ≤ (u:ℝ)-1 := by linarith
      gcongr
      calc (25:ℝ) = 5^2 := by norm_num
        _ ≤ _ := by gcongr; linarith
    have h5 : (4*s+5)^2*(u-1) = (4*s+5)^2*u - (4*s+5)^2 := by ring
    have h6 : (4*s+5-1)^2 ≤ (4*s+5)^2 := by gcongr <;> linarith
    rw [neg_div, neg_div]
    linarith
  · rw [div_le_one hr0]; exact hgr.trans r3
  · rw [div_le_iff₀ hr0]
    refine hgr.trans ?_
    calc α*L^2 = w₀*(α/w₀*L^2) := by field_simp
      _ ≤ _ := by gcongr
  · have h1 : n*(β*(g/r)) = β*g*r^2 := by rw [← hrn]; field_simp
    rw [h1]
    have h2 : 1 ≤ β*r := by
      have a1 : 1/β*1 ≤ 1/β*L^2 := by gcongr
      have := a1.trans r5
      rwa [mul_one, div_le_iff₀' hβ] at this
    calc 1 ≤ β*r := h2
      _ = β*1*r := by ring
      _ ≤ β*g*r^2 := by gcongr; exact le_self_pow₀ hr1 two_ne_zero

end GrownTree
