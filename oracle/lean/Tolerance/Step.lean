module

public import Tolerance.Windows
import Mathlib.Tactic

/-! # Few bins and many up-crossings give a gain

`step_det` is the argument for one sample, with all random bounds as hypotheses. `window_step` is
the statement with high probability. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk SharpCount Threshold

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T lo hi l r η h s : ℝ} {m N : ℕ}
  {x : ℕ → ℝ}

open scoped Classical in
/-- The argument for one sample. -/
theorem step_det (hD : Dens f g) (hr : Reg f X) (hB : FreePartition B) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (sp : Spot f lo hi l r) (hhi : ∀ z, f z ≤ hi)
    (k : Threshold.Cuts f l r η N x) (hη : 0 < η) (hm : 0 < m) (hmh : (8*m:ℕ)*η = h)
    (hs : s = √(n*h)) (hnh : 1792^2 ≤ n*h)
    {b₁ Λ c c₃ p₀ ε θ κ Z R Y K ℓ : ℝ} (hsb : s ≤ b₁*T)
    (hloss : n*(∫ x in l..r, (histogram X B x - f x)^2) ≤ Λ*T)
    (hnη : n*η ≤ 1) (hfη : n*(Λ/lo*T*η) ≤ 1) (hsp : Spread f X η) (hc : 0 < c)
    (hℓ : ℓ = h/(8*hi)) (hsm : n*(c*ℓ^2/4) ≤ s) {G : Finset (ℝ × ℝ)} {a : ℝ × ℝ → ℝ}
    {O : ℝ × ℝ → Set ℝ} (ha : ∀ p ∈ G, p.1 < p.2 ∧ c ≤ |a p|)
    (hO : ∀ p ∈ G, Calm g (a p) p.1 p.2 (O p))
    (hosc : ∀ j, j + 8*m ≤ N → ∀ y ∈ Icc (x j) (x (j+8*m)), ∀ z ∈ Icc (x j) (x (j+8*m)),
      f y ≤ 6/5*f z) {b : Finset (ℝ × ℝ)} (hend : Icc (x N) r ⊆ pieces b)
    (hbad : ∀ j < N, ∀ z ∈ Icc (x j) (x (j+1)), z ∈ pieces G → z ∉ pieces b →
      GoodCell G O x (8*m) N j) (hc₃ : 0 < c₃)
    (htube : ∀ b', |b'| ≤ b₁ → (ups X B (pieces G ∩ Icc l r) : ℝ) ≤
      Set.ncard {i | X i ∈ (pieces G ∩ Icc l r) \ pieces b ∧
        gap X B (X i) ∈ Ioc (b'*T-1) (b'*T)} + R) (hR : R ≤ c₃/2*T^2)
    (hups : c₃*T^2 ≤ ups X B (pieces G ∩ Icc l r)) (hp : 0 < p₀) (hp1 : p₀ ≤ 1)
    (hε : ε = p₀*c₃/96) (hY : 0 < Y) (hY2 : s*T^2 = n*h*Y) (hκ : κ ≤ 2*ε*Y) (hZ : Z ≤ ε*Y)
    (hθ : 2*θ ≤ p₀*c₃/128) (hcard : B.card ≤ θ*Y) (hEY : Λ/lo*T ≤ p₀*c₃/128*Y)
    (hK : ∀ Q, FreePartition Q → K ≤ lossOf f X Q) {v : ℕ → ℝ}
    (hv : ∀ j < N, |fitAt f X B (x j) - v j| ≤ 3/2*s)
    (h1 : ((∑ j ∈ winSet n (prim f l) η (3*s) (GoodCell G O x (8*m) N) (8*m) N v (times f X),
        countIn (Ico (meshPt (prim f l) η j) (meshPt (prim f l) η j + (8*m:ℕ)*η)) (times f X)
          : ℕ):ℝ) ≤ 2*(n*((8*m:ℕ)*η))*(winSet n (prim f l) η (3*s) (GoodCell G O x (8*m) N)
          (8*m) N v (times f X)).card + κ + Z)
    (h2 : p₀/2*(winSet n (prim f l) η (3*s) (GoodCell G O x (8*m) N) (8*m) N v (times f X)).card ≤
      log 2 * ((winSet n (prim f l) η (3*s) (GoodCell G O x (8*m) N) (8*m) N v
        (times f X)).filter fun j =>
          times f X ∈ patternSet n (meshPt (prim f l) η j) ((8*m:ℕ)*η)).card + κ + Z) :
    p₀*c₃/64*(c^2*ℓ^3/8)*Y ≤ lossOf f X B - K := by
  have hs2 : 1792 ≤ s := by rw [hs]; exact Real.le_sqrt_of_sq_le hnh
  have hen := interval_energy (X := X) hD sp hB hT hn hloss
  have hfit (j) (hj : j < N) (y) (hy : y ∈ Icc (x j) (x (j+1))) :
      |fitAt f X B y - fitAt f X B (x j)| ≤ 1 := by
    have m0 := k.mem j hj.le
    have m1 := k.mem (j+1) hj
    refine fit_cell hD hB hT hn sp hen hfη m0 ⟨m0.1.trans hy.1, hy.2.trans m1.2⟩ hy.1 ?_
    have := hD.mono hy.2
    rw [k.time _ hj] at this
    rw [k.time _ hj.le]
    push_cast at this; linarith
  have n1 := near_count (B := B) hD hr sp k hη (M := 8*m) (by omega) hnη (by linarith) hsp hv hfit
    hend hbad
  have n2 := near_many (X := X) (B := B) (S := (pieces G ∩ Icc l r) \ pieces b)
    (N₀ := (ups X B (pieces G ∩ Icc l r) : ℝ)) (R := R) (by linarith) hT hsb
    (by have : 0 ≤ c₃/2*T^2 := by positivity
        linarith) htube
  have n3 : s*(c₃/2*T^2) ≤ s*((ups X B (pieces G ∩ Icc l r) : ℝ) - R) := by
    gcongr; linarith
  have n4 : c₃/2*(n*h*Y) ≤ ((∑ j ∈ winSet n (prim f l) η (3*s) (GoodCell G O x (8*m) N) (8*m) N v
      (times f X), countIn (Ico (meshPt (prim f l) η j) (meshPt (prim f l) η j + (8*m:ℕ)*η))
        (times f X) : ℕ):ℝ) := by
    have n5 : (Set.ncard {i | X i ∈ (pieces G ∩ Icc l r) \ pieces b ∧ |gap X B (X i)| ≤ s} : ℝ) ≤ _
      := Nat.cast_le.mpr n1
    refine le_trans ?_ n5
    rw [← hY2]; linarith
  have n6 := many_patterns hp hp1 hc₃ hε hY (by linarith : 1 ≤ n*h) (Nat.cast_nonneg _) hκ hZ n4
    (by rw [hmh] at h1 ⊢; exact h1) h2
  have hhi0 := sp.hi_pos
  have n7 := pattern_gain hD hr hB hT hn sp hhi k hη hm (s := s) (by rw [hs, hmh]) hc (ℓ := ℓ)
    (by rw [hℓ, ← hmh]; push_cast; field_simp) hsm ha hO hosc hen hK hv
  refine le_trans ?_ n7
  have hh : 0 < h := by
    rw [← hmh]
    have : (0:ℝ) < (8*m:ℕ) := by exact_mod_cast (by omega : 0 < 8*m)
    positivity
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have n8 : 0 ≤ c^2*ℓ^3/8 := by positivity
  have n9 := mul_le_mul_of_nonneg_right hθ hY.le
  calc p₀*c₃/64*(c^2*ℓ^3/8)*Y = (p₀*c₃/32*Y - p₀*c₃/128*Y - p₀*c₃/128*Y)*(c^2*ℓ^3/8) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ n8
      linarith

/-- The scales s = √(n h) and Y = √(T/h), for small T h. -/
theorem scales {T h n σ s Y : ℝ} (hT : 1 ≤ T) (hn : n = T^3) (hh : 0 < h) (hs : s = √(n*h))
    (hY : Y = √(T/h)) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hw : T*h ≤ σ^2) :
    s*T^2 = n*h*Y ∧ s ≤ σ*T ∧ T ≤ σ*Y ∧ h ≤ σ ∧ n*h^2 ≤ σ*s := by
  have hT0 : 0 < T := by linarith
  have hY0 : 0 < Y := by rw [hY]; exact Real.sqrt_pos.mpr (by positivity)
  have hY2 : Y^2 = T/h := by rw [hY, Real.sq_sqrt (by positivity)]
  have hY3 : h*Y^2 = T := by rw [hY2]; field_simp
  have e1 : s = T*h*Y := by
    rw [hs, hn, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    calc T^3*h = T^2*h*T := by ring
      _ = T^2*h*(h*Y^2) := by rw [hY3]
      _ = _ := by ring
  have e2 : T ≤ σ*Y := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc T^2 = T*h*Y^2 := by rw [mul_assoc, hY3]; ring
      _ ≤ σ^2*Y^2 := by gcongr
      _ = _ := by ring
  have e3 : s ≤ σ*T := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc s^2 = T*h*T^2 := by
          rw [e1, show (T*h*Y)^2 = T^2*h*(h*Y^2) by ring, hY3]; ring
      _ ≤ σ^2*T^2 := by gcongr
      _ = _ := by ring
  have hs0 : 0 < s := by rw [e1]; positivity
  have e4 : σ^2 ≤ σ := by nlinarith
  refine ⟨by rw [e1, hn]; ring, e3, e2, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hT hh.le
    linarith
  · have h1 : n*h^2 = T*h*T*(T*h) := by rw [hn]; ring
    have h2 : n*h = s^2 := by rw [hs, Real.sq_sqrt (by rw [hn]; positivity)]
    calc n*h^2 = s*(s*h) := by rw [show n*h^2 = n*h*h by ring, h2]; ring
      _ ≤ s*(σ*T*h) := by gcongr
      _ ≤ s*(1*σ) := by
          have : σ*T*h ≤ 1*σ := by
            calc σ*T*h = σ*(T*h) := by ring
              _ ≤ σ*1 := by gcongr; linarith
              _ = _ := by ring
          gcongr
      _ = _ := by ring

/-- A mesh with any small enough cell length that divides the window length H by 8m. -/
theorem exists_mesh (hD : Dens f g) (sp : Spot f lo hi l r) (hn : 0 < n) {H η₀ E : ℝ} (hH : 0 < H)
    (hη₀ : 0 < η₀) (hE : 0 ≤ E) : ∃ (m : ℕ) (η : ℝ) (N : ℕ) (x : ℕ → ℝ), 0 < m ∧ 0 < η ∧ η ≤ η₀ ∧
      n*η ≤ 1 ∧ n*(E*η) ≤ 1 ∧ (8*m:ℕ)*η = H ∧ prim f l + N*η ≤ prim f r ∧
      prim f r < prim f l + (N+1:ℕ)*η ∧ Threshold.Cuts f l r η N x := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨m, hm, hmη⟩ : ∃ m : ℕ, 0 < m ∧ H/(8*m) ≤ min η₀ (min (1/n) (1/(n*(E+1)))) := by
    have h1 : 0 < min η₀ (min (1/(n:ℝ)) (1/(n*(E+1)))) := by positivity
    obtain ⟨m, hm⟩ := exists_nat_gt (H/(min η₀ (min (1/(n:ℝ)) (1/(n*(E+1))))))
    have hm0 : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
    refine ⟨m, by exact_mod_cast hm0, ?_⟩
    rw [div_lt_iff₀ h1] at hm
    rw [div_le_iff₀ (by positivity)]
    have := mul_pos hm0 h1
    linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨η, hη⟩ : ∃ η, η = H/(8*m) := ⟨_, rfl⟩
  rw [← hη] at hmη
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη2 : n*η ≤ 1 := by
    have h1 : η ≤ 1/n := hmη.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀' hn0] at h1
  have hη3 : n*(E*η) ≤ 1 := by
    have h1 : η ≤ 1/(n*(E+1)) := hmη.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀' (by positivity)] at h1
    have : 0 < n*η := by positivity
    linarith
  have hlr := hD.mono sp.lt.le
  have hN1 : prim f l + (⌊(prim f r - prim f l)/η⌋₊:ℕ)*η ≤ prim f r := by
    have := Nat.floor_le (div_nonneg (sub_nonneg.mpr hlr) hη0.le)
    rw [le_div_iff₀ hη0] at this; linarith
  obtain ⟨x, k⟩ := Threshold.exists_cuts hD sp.lt.le hη0.le hN1
  refine ⟨m, η, _, x, hm, hη0, hmη.trans (min_le_left _ _), hη2, hη3,
    by rw [hη]; push_cast; field_simp, hN1, ?_, k⟩
  have := Nat.lt_floor_add_one ((prim f r - prim f l)/η)
  rw [div_lt_iff₀ hη0] at this; push_cast; linarith

/-- In a short window f changes by a small factor. -/
theorem window_osc (hD : Dens f g) (sp : Spot f lo hi l r) (k : Threshold.Cuts f l r η N x)
    (hη : 0 < η) {H d : ℝ} (hmh : (8*m:ℕ)*η = H) (hHd : H/lo < d)
    (hosc : ∀ y ∈ Icc l r, ∀ z ∈ Icc l r, dist y z < d → dist (f y) (f z) < lo/5) (j : ℕ)
    (hj : j + 8*m ≤ N) (y : ℝ) (hy : y ∈ Icc (x j) (x (j+8*m))) (z : ℝ)
    (hz : z ∈ Icc (x j) (x (j+8*m))) : f y ≤ 6/5*f z := by
  have m0 := k.mem j (by omega)
  have m1 := k.mem (j+8*m) hj
  have h1 := length_le hD sp m0.1 (k.mono hD sp hη (show j ≤ j+8*m by omega) hj) m1.2
  rw [k.time _ hj, k.time _ (by omega : j ≤ N)] at h1
  have h2 : (prim f l + (j+8*m:ℕ)*η - (prim f l + j*η))/lo = H/lo := by
    rw [← hmh]; push_cast; ring
  rw [h2] at h1
  have hy' : y ∈ Icc l r := ⟨m0.1.trans hy.1, hy.2.trans m1.2⟩
  have hz' : z ∈ Icc l r := ⟨m0.1.trans hz.1, hz.2.trans m1.2⟩
  have h4 := hosc y hy' z hz' (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hz.1, hz.2])
  rw [Real.dist_eq, abs_lt] at h4
  linarith [sp.lower z hz']

/-- **One interval, with high probability.** -/
theorem window_step {Λ c₃ c lo hi : ℝ} (hΛ : 0 ≤ Λ) (hc₃ : 0 < c₃) (hc : 0 < c) (hlo : 0 < lo)
    (hhi : 0 < hi) : ∃ c₅ θ : ℝ, 0 < c₅ ∧ 0 < θ ∧ ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (f g : ℝ → ℝ) (l r : ℝ), Dens f g → Spot f lo hi l r → (∀ z, f z ≤ hi) →
    ∀ (G : Finset (ℝ × ℝ)) (a : ℝ × ℝ → ℝ), (∀ p ∈ G, p.1 < p.2 ∧ c ≤ |a p|) →
      ∑ p ∈ G, (∫ x in p.1..p.2, |g x - a p|) ≤ ρ*c →
    ∀ h : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, 0 < h n ∧ 1792^2 ≤ n*h n) →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*h n) atTop (𝓝 0) →
    ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real Eᶜ ≤ δ ∧ ∀ X ∈ E, ∀ B, FreePartition B →
        n*(∫ x in l..r, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        c₃*(n:ℝ)^(2/3:ℝ) ≤ ups X B (pieces G ∩ Icc l r) →
        (B.card:ℝ) ≤ θ*√((n:ℝ)^(1/3:ℝ)/h n) →
        ∀ K, (∀ Q, FreePartition Q → K ≤ lossOf f X Q) →
          c₅*h n^3*√((n:ℝ)^(1/3:ℝ)/h n) ≤ lossOf f X B - K := by
  classical
  obtain ⟨p₀, hp, hp1, hpat⟩ := pattern_exists
  obtain ⟨ε, hε⟩ : ∃ ε, ε = p₀*c₃/96 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨θ₁, Y₀, hθ₁, hY₀, hnet⟩ := net_fit hΛ hlo hε0
  refine ⟨p₀*c₃/64*(c^2/(8*(8*hi)^3)), min θ₁ (p₀*c₃/256), by positivity, by positivity,
    fun δ hδ => ?_⟩
  obtain ⟨δ₀, b₁, hδ₀, hb₁, htube⟩ := tube_small (Λ := Λ) (δ := δ/3*(c₃/2)) hΛ (by positivity)
    hlo hhi
  obtain ⟨D, hD1, hunion⟩ := union_bound
  refine ⟨δ₀/64, by positivity, fun f g l r hD sp hfhi G a ha hsum h hh hw => ?_⟩
  obtain ⟨O, hO, hOf, hOm⟩ := exists_rough hD hc G a ha hsum
  obtain ⟨d, hd, hosc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc l r) hD.cont.continuousOn)
    (lo/5) (by positivity)
  obtain ⟨σ, hσ, hσ1, σ1, σ2, σ3, σ4, σ5⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ σ ≤ b₁ ∧
      σ ≤ 256*hi^2/c ∧ σ ≤ p₀*c₃/128/(Λ/lo+1) ∧ σ ≤ δ₀/2*lo/(4*G.card+2) ∧ σ ≤ d*lo/2 := by
    refine ⟨min (min 1 b₁) (min (min (256*hi^2/c) (p₀*c₃/128/(Λ/lo+1)))
      (min (δ₀/2*lo/(4*G.card+2)) (d*lo/2))), by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  filter_upwards [htube f g l r hD sp G, eventually_conditions hh hw (T₀ := Y₀)
    (show 0 < σ^2 by positivity) hε0 (show 0 < δ/3*ε by positivity) hD1]
    with n hn1 ⟨hn, hh0, hnh, hwn, hT1, hTY, hlog, hlogD⟩
  have hprob := hD.prob
  have hnT := root_cube n
  rw [root_sq n] at hn1 ⊢
  obtain ⟨T, hTd⟩ : ∃ T, T = (n:ℝ)^(1/3:ℝ) := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H, H = h n := ⟨_, rfl⟩
  rw [← hTd] at hn1 hwn hT1 hTY hlog hlogD hnT ⊢
  rw [← hHd] at hh0 hnh hwn ⊢
  have hT0 : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨s, hs⟩ : ∃ s, s = √(n*H) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = √(T/H) := ⟨_, rfl⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := scales hT1 hnT hh0 hs hY hσ hσ1 hwn
  have hY0 : 0 < Y := by rw [hY]; exact Real.sqrt_pos.mpr (by positivity)
  have hTY' : T ≤ Y := k3.trans (mul_le_of_le_one_left hY0.le hσ1)
  have hs1 : 1792 ≤ s := by rw [hs]; exact Real.le_sqrt_of_sq_le hnh
  obtain ⟨η₀, hη₀, E₁, e1, e2, e3⟩ := spread_event hD n (show 0 < δ/3 by positivity)
  obtain ⟨m, η, N, x, hm, hη0, hη1, hη2, hη3, hmh, hN1, hN2, k⟩ := exists_mesh hD sp hn hh0 hη₀
    (show 0 ≤ Λ/lo*T by positivity)
  have hl0 : 0 ≤ prim f l := by
    have := (hD.mono sp.left); rwa [prim_zero] at this
  have hr1 : prim f r ≤ 1 := by
    have : prim f r ∈ Icc (0:ℝ) 1 := by
      rw [← hD.image]; exact mem_image_of_mem _ ⟨sp.left.trans sp.lt.le, sp.right⟩
    exact this.2
  obtain ⟨b, b1, b2, b3⟩ := bad_set hD sp k hη0 (M := 8*m) (by omega) hN2 hOf hOm
  rw [hmh] at b1
  have hb : volume.real (pieces b ∩ Icc l r) ≤ δ₀ := by
    refine (measureReal_mono inter_subset_left ?_).trans (b1.trans ?_)
    · exact (measure_biUnion_lt_top b.finite_toSet fun _ _ => by simp).ne
    · have h1 : H ≤ δ₀/2*lo/(4*G.card+2) := k4.trans σ4
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : (4*(G.card:ℝ)+2)*(H/lo) ≤ δ₀/2 := by
        rw [← mul_div_assoc, div_le_iff₀ hlo]; linarith
      linarith
  -- the three events
  obtain ⟨R, r1, r2, r3, r4⟩ := hn1 b hb
  obtain ⟨E₂, f1, f2, f3⟩ := good_set (δ := δ/3) (a := c₃/2*T^2) r1 r2 (by linarith)
    (by positivity) r4
  obtain ⟨ι, hι, V, W, hW, hV⟩ := hnet hD sp n T H s hT0 hnT hh0 hs (by linarith)
    (by rw [← hY]; linarith)
  obtain ⟨Z, z1, z2, z3, z4⟩ := hunion n hn (prim f l) η (3*s) p₀ (8*m) N (GoodCell G O x (8*m) N)
    ι (fun i j => s*V i (prim f (x j))) W hl0 hη0 (by omega) (hN1.trans hr1) hW (fun j hj => hj.1)
    (fun a ha ha' => hpat n a _ ha (by rw [hmh]; exact hh0) ha' (by rw [hmh, ← hs]; exact hs1)) hD
  obtain ⟨E₃, g1, g2, g3⟩ := good_set (δ := δ/3) (a := ε*T) z2 z1 (by linarith) (by positivity)
    (z4.and (hD.reg n))
  refine ⟨E₁ ∩ (E₂ ∩ E₃), e1.inter (f1.inter g1), ?_, fun X hX B hB hloss hups hcard K hK => ?_⟩
  · rw [compl_inter, compl_inter]
    have h1 := measureReal_union_le (μ := iidLaw (densLaw f) n) E₁ᶜ (E₂ᶜ ∪ E₃ᶜ)
    have h2 := measureReal_union_le (μ := iidLaw (densLaw f) n) E₂ᶜ E₃ᶜ
    linarith
  obtain ⟨hX1, hX2, hX3⟩ := hX
  obtain ⟨q1, q2⟩ := f3 X hX2
  obtain ⟨⟨q3, hreg⟩, q4⟩ := g3 X hX3
  rw [← hY] at hcard hV ⊢
  obtain ⟨i, i1, i2⟩ := hV X B (fun i => (hreg.mem i).1.le) hB hloss
    (hcard.trans (by gcongr; exact min_le_left _ _))
  obtain ⟨q5, q6⟩ := q3 i _ i2
  have hℓ : H/(8*hi) = H/(8*hi) := rfl
  have hfin := step_det hD hreg hB hT0 hnT sp hfhi k hη0 hm hmh hs hnh (b₁ := b₁) (Λ := Λ) (c := c)
    (c₃ := c₃) (p₀ := p₀) (ε := ε) (θ := min θ₁ (p₀*c₃/256)) (R := R X) (Y := Y) (K := K)
    (k2.trans (by gcongr)) hloss hη2 hη3 (e3 X hX1 η hη1) hc hℓ ?_ ha hO ?_ b2 b3 hc₃
    (fun b' hb' => q1 B hB hloss b' hb') q2 hups hp hp1 hε hY0 k1 ?_ (q4.trans (by gcongr)) ?_ hcard
    ?_ hK (v := fun j => s*V i (prim f (x j))) ?_ q5 q6
  · refine le_trans (le_of_eq ?_) hfin
    field_simp
  · rw [le_div_iff₀ hc] at σ2
    have h1 : c*(n*H^2) ≤ c*(σ*s) := by gcongr
    have h2 : c*(σ*s) ≤ 256*hi^2*s := by
      rw [← mul_assoc, mul_comm c σ]; gcongr
    calc n*(c*(H/(8*hi))^2/4) = c*(n*H^2)/(256*hi^2) := by field_simp; ring
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith
  · refine window_osc hD sp k hη0 hmh ?_ hosc
    rw [div_lt_iff₀ hlo]
    have : 0 < d*lo := by positivity
    linarith
  · have := mul_le_mul_of_nonneg_left hTY' hε0.le
    linarith
  · have := min_le_right θ₁ (p₀*c₃/256)
    linarith
  · have h1 : σ*(Λ/lo+1) ≤ p₀*c₃/128 := by rwa [le_div_iff₀ (by positivity)] at σ3
    calc Λ/lo*T ≤ (Λ/lo+1)*(σ*Y) := by gcongr; linarith
      _ = σ*(Λ/lo+1)*Y := by ring
      _ ≤ _ := by gcongr
  · intro j hj
    refine i1 _ (k.mem j hj.le) ?_
    rw [k.time j hj.le]
    have h1 : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
    have h2 := mul_le_mul_of_nonneg_right h1 hη0.le
    linarith

end OracleCount.Tolerance
