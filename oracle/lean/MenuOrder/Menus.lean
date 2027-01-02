import MenuOrder.Coarse
import MenuOrder.Upper

/-! # Every menu of allowed knots

`menu_upper`: let S be a set of allowed knots, fixed before the data, that contains 0 and 1 and meets every
closed interval of length d in [0,1]. For d ≤ n^(-1/3) the best histogram with knots in S loses at most
C min((d/n)^(1/2), d) more than the best histogram with free knots, in mean. The constant depends only on the
density. The grid with G cells has d = 1/G (`grid_from_menu`). `menu_order` adds the lower bound for a
finite menu with at most G knots. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral GridH1
open GeneralPilot (sampleLaw oracleLoss oracleLoss_ext)

variable {f f' : ℝ → ℝ} {n N : ℕ} {S : Set ℝ} {d : ℝ}

/-- Knots with gaps of at most half a cell are near every grid point. -/
theorem fine_near (h : FineKnots S d) (hN : 0 < N) (hd : 2*d*N ≤ 1) (k : ℕ) (hk : 0 < k) (hkN : k < N) :
    ∃ p : ℝ, |p - k| ≤ 1/4 ∧ p/N ∈ S := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k:ℝ) + 1 ≤ N := by exact_mod_cast hkN
  obtain ⟨s, hs, h3, h4⟩ := h.meets ((k+1/4)/N) (by rw [le_div_iff₀ hN']; linarith)
    (by rw [div_le_one hN']; linarith)
  rw [le_div_iff₀ hN'] at h4
  rw [sub_le_iff_le_add, div_le_iff₀ hN'] at h3
  refine ⟨s*N, ?_, by rwa [mul_div_cancel_right₀ _ hN'.ne']⟩
  rw [abs_le]; constructor <;> nlinarith

/-- Knots with gaps of at most one cell meet every closed cell. -/
theorem fine_cells (h : FineKnots S d) (hN : 0 < N) (hd : d*N ≤ 1) (l : ℕ) (hl : l < N) :
    ∃ p : ℝ, (l:ℝ) ≤ p ∧ p ≤ l+1 ∧ p/N ∈ S := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h2 : (l:ℝ) + 1 ≤ N := by exact_mod_cast hl
  obtain ⟨s, hs, h3, h4⟩ := h.meets ((l+1)/N) (by rw [le_div_iff₀ hN']; linarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)])
    (by rw [div_le_one hN']; exact h2)
  rw [le_div_iff₀ hN'] at h4
  rw [sub_le_iff_le_add, div_le_iff₀ hN'] at h3
  exact ⟨s*N, by nlinarith, h4, by rwa [mul_div_cancel_right₀ _ hN'.ne']⟩

/-- Few knots: the loss itself is of the order of the bound. -/
theorem few_menu (hD : Dens f f') (hn : 1 ≤ n) (hd : 0 < d) {T : ℝ} (hT : 1 ≤ T) (hT3 : (n:ℝ) = T^3)
    (hdT : d*T ≤ 1) (hS : FineKnots S d) (hc : (⌊1/(2*d)⌋₊:ℝ) < 2^16*T) :
    ∫ X, knotLoss f X S ∂iidLaw (densLaw f) n - ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n ≤
      (48*top f' + 2^17)*2^9*√(d/n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have ht := top_ge f'
  set r := √(d/n) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r^2 = d/n := Real.sq_sqrt (by positivity)
  have f1 : (⌊1/(2*d)⌋₊:ℝ) ≤ 1/(2*d) := Nat.floor_le (by positivity)
  have f2 : 1/(2*d) < ⌊1/(2*d)⌋₊ + 1 := Nat.lt_floor_add_one _
  have hdN : 2*d*(⌊1/(2*d)⌋₊:ℝ) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at f1; linarith
  rw [div_lt_iff₀ (by positivity)] at f2
  set N := ⌊1/(2*d)⌋₊ with hNd
  set M := max N 1 with hM
  have hM0 : 0 < M := by omega
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM0
  have k1 : (M:ℝ) ≤ 2^16*T := by
    rw [hM, Nat.cast_max]; exact max_le hc.le (by push_cast; linarith)
  have k2 : 1 ≤ 4*d*M := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at f2; simp at f2; nlinarith
    · have h2 : (1:ℝ) ≤ N := by exact_mod_cast h
      have h3 : (N:ℝ) ≤ M := by exact_mod_cast le_max_left _ _
      nlinarith
  have g1 := coarse_menu hD hn hM0 hS.zero hS.one fun k hk hkM => by
    have : M = N := by omega
    rw [this] at hkM ⊢
    exact fine_near hS (by omega) hdN k hk hkM
  have k3 : T ≤ 4*M := by nlinarith
  have g2 : (n:ℝ)/(M:ℝ)^2 ≤ 16*T := by
    rw [div_le_iff₀ (by positivity), hT3]
    have : T^2 ≤ (4*(M:ℝ))^2 := by gcongr
    nlinarith
  have g3 : T ≤ 2^9*(n*r) := by
    refine (sq_le_sq₀ (by linarith) (by positivity)).1 ?_
    have e : (2^9*(n*r))^2 = 2^18*(n*d) := by
      rw [mul_pow, mul_pow, hr2]; field_simp
    rw [e]
    have k4 : 1 ≤ 2^18*(d*T) := by nlinarith
    rw [hT3]
    calc T^2 = T^2*1 := (mul_one _).symm
      _ ≤ T^2*(2^18*(d*T)) := by gcongr
      _ = _ := by ring
  have g4 : 0 ≤ ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n :=
    integral_nonneg fun X => GeneralPilot.oracleLoss_nonneg f X
  have g5 : n * (∫ X, knotLoss f X S ∂iidLaw (densLaw f) n - ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n) ≤
      n*((48*top f' + 2^17)*2^9*r) := by
    have a1 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ 3*top f' by positivity)
    have a2 := mul_le_mul_of_nonneg_left g3 (show 0 ≤ 48*top f' + 2^17 by positivity)
    have a3 := mul_nonneg hn0.le g4
    have e : n*((48*top f' + 2^17)*2^9*r) = (48*top f'+2^17)*(2^9*(n*r)) := by ring
    rw [e, mul_sub]; linarith
  exact le_of_mul_le_mul_left g5 hn0

theorem dens_menu (hD : Dens f f') (h1 : ∀ x, 1 < x → f' x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ d : ℝ, 0 < d → d * (n:ℝ)^(1/3:ℝ) ≤ 1 → ∀ S : Set ℝ, FineKnots S d →
      ∫ X, knotLoss f X S ∂iidLaw (densLaw f) n - ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n ≤
        C * min (√(d/n)) d := by
  obtain ⟨C₁, hC₁, hm⟩ := many_step
  obtain ⟨C₂, hC₂, hg⟩ := dens_upper hD h1
  have ht := top_ge f'
  have hκ := thk_ge f'
  set K := 1218 * top f' with hK
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨C₃, hC₃, hs⟩ := near_step hD h1 (√K)
  have hw : K ≤ wid (√K) := by unfold wid; rw [Real.sq_sqrt (by positivity)]; linarith
  set C₄ := (48*top f' + 2^17)*2^9 with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  set a := C₁*thk f'^2 + C₂ with ha
  have ha0 : 0 < a := by positivity
  set b := 2*(C₃+C₂) + C₄ with hb
  have hb0 : 0 < b := by positivity
  refine ⟨2*a + b*(2*K), by positivity, fun n hn d hd hdT S hS => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hprob := hD.prob
  set T := (n:ℝ)^(1/3:ℝ) with hTd
  have hT : 1 ≤ T := Real.one_le_rpow hn' (by norm_num)
  have hT3 : (n:ℝ) = T^3 := by
    rw [hTd, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hTn : T ≤ n := by rw [hT3]; exact le_self_pow₀ hT (by norm_num)
  set r := √(d/n) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r^2 = d/n := Real.sq_sqrt (by positivity)
  set E := ∫ X, knotLoss f X S ∂iidLaw (densLaw f) n - ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n with hE
  have hmin : 0 < min r d := lt_min hr0 hd
  rcases le_or_gt (K*n) (⌊1/d⌋₊:ℝ) with hc | hc
  · -- more than n allowed knots
    set N := ⌊1/d⌋₊ with hNd
    have hN' : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hc
    have hN : 0 < N := by exact_mod_cast hN'
    have f1 : (N:ℝ) ≤ 1/d := Nat.floor_le (by positivity)
    have f2 : 1/d < N + 1 := Nat.lt_floor_add_one _
    have hdN : d*N ≤ 1 := by rw [le_div_iff₀ hd] at f1; linarith
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hTN : T ≤ N := hTn.trans (le_trans (le_mul_of_one_le_left hn0.le hK1) hc)
    have g1 := hm f f' n N S hD h1 hn hc hS.zero hS.one (fine_cells hS hN hdN)
    have g2 := (hg n hn N hTN).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₂.le)
    have g3 : 1/(N:ℝ) ≤ 2*d := by
      rw [div_lt_iff₀ hd] at f2
      rw [div_le_iff₀ hN']; nlinarith
    have g4 : d ≤ r := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hn0]
      have : d*n ≤ 1 := by
        have : (n:ℝ) ≤ N := (le_mul_of_one_le_left hn0.le hK1).trans hc
        nlinarith
      nlinarith
    have g5 : E ≤ a*(1/N) := by
      have e : C₁*thk f'^2/N = C₁*thk f'^2*(1/N) := by ring
      rw [e] at g1; rw [hE, ha]; linarith
    rw [min_eq_right g4]
    have g6 := mul_le_mul_of_nonneg_left g3 ha0.le
    have : 0 ≤ b*(2*K)*d := by positivity
    linarith
  · -- up to a multiple of n
    have hnd : r ≤ 2*K*d := by
      have f2 : 1/d < ⌊1/d⌋₊ + 1 := Nat.lt_floor_add_one _
      have f3 : 1/d < 2*K*n := by nlinarith
      rw [div_lt_iff₀ hd] at f3
      refine (sq_le_sq₀ hr0.le (by positivity)).1 ?_
      rw [hr2, div_le_iff₀ hn0]
      have : 0 < K*d := by positivity
      nlinarith
    suffices h : E ≤ b*r by
      have h2 : r ≤ 2*K*min r d := by
        rw [mul_min_of_nonneg _ _ (by positivity)]
        exact le_min (le_mul_of_one_le_left hr0.le (by linarith)) hnd
      have h3 := mul_le_mul_of_nonneg_left h2 hb0.le
      have : 0 ≤ 2*a*min r d := by positivity
      linarith
    have hfl : (⌊1/(2*d)⌋₊:ℝ) ≤ K*n := by
      refine le_trans ?_ hc.le
      have : 1/(2*d) ≤ 1/d := one_div_le_one_div_of_le hd (by linarith)
      exact_mod_cast Nat.floor_mono this
    have f1 : (⌊1/(2*d)⌋₊:ℝ) ≤ 1/(2*d) := Nat.floor_le (by positivity)
    have f2 : 1/(2*d) < ⌊1/(2*d)⌋₊ + 1 := Nat.lt_floor_add_one _
    have hdN : 2*d*(⌊1/(2*d)⌋₊:ℝ) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at f1; linarith
    rw [div_lt_iff₀ (by positivity)] at f2
    set N := ⌊1/(2*d)⌋₊ with hNd
    rcases le_or_gt (2^16*T) (N:ℝ) with hc2 | hc2
    · have hN' : (0:ℝ) < N := by linarith
      have hN : 0 < N := by exact_mod_cast hN'
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      have g1 := hs n N T S hN (hfl.trans (mul_le_mul_of_nonneg_right hw hn0.le)) hT hT3 hc2 hS.zero hS.one
        (fine_near hS hN hdN)
      have g2 := (hg n hn N (by linarith)).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC₂.le)
      have hq : 0 < √((n:ℝ)*N) := Real.sqrt_pos.2 (by positivity)
      have e : nu n N = n * (1/√(n*N)) := by
        unfold nu
        rw [mul_one_div, eq_div_iff hq.ne', ← Real.sqrt_mul (by positivity)]
        rw [show (n:ℝ)/N*(n*N) = n^2 by field_simp, Real.sqrt_sq hn0.le]
      rw [e, ← mul_sub, mul_left_comm] at g1
      have g3 := le_of_mul_le_mul_left g1 hn0
      have g4 : 1/√((n:ℝ)*N) ≤ 2*r := by
        rw [div_le_iff₀ hq]
        refine (one_le_sq_iff₀ (by positivity)).1 ?_
        rw [mul_pow, mul_pow, hr2, Real.sq_sqrt (by positivity)]
        have : (2:ℝ)^2*(d/n)*(n*N) = 4*d*N := by field_simp; ring
        rw [this]; nlinarith
      have g5 := mul_le_mul_of_nonneg_left g4 (show 0 ≤ C₃+C₂ by positivity)
      have : 0 ≤ C₄*r := by positivity
      rw [hE, hb]; linarith
    · have g6 := few_menu hD hn hd hT hT3 hdT hS hc2
      have : 0 ≤ 2*(C₃+C₂)*r := by positivity
      rw [hb]; linarith

/-- **Every menu, upper bound.** `knotLoss f X S` is the least integrated squared error of the histograms of X
with knots in S, and `oracleLoss f X` that of all histograms. `FineKnots S d` says that S contains 0 and 1 and
meets every closed interval of length d in [0,1]. -/
theorem menu_upper (h : H1Density f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ d : ℝ, 0 < d → d * (n:ℝ)^(1/3:ℝ) ≤ 1 → ∀ S : Set ℝ, FineKnots S d →
      ∫ X, knotLoss f X S ∂sampleLaw f n - ∫ X, oracleLoss f X ∂sampleLaw f n ≤ C * min (√(d/n)) d := by
  have h1 := dens_menu h.dens fun x hx =>
    indicator_of_notMem (fun h2 : x ∈ Ioc (0:ℝ) 1 => not_lt.2 h2.2 hx) _
  simpa only [h.law_ext, knotLoss_ext, oracleLoss_ext] using h1

/-- **Every finite menu.** With at most G allowed knots and gaps of at most d, the excess lies between
c min((nG)^(-1/2), 1/G) and C min((d/n)^(1/2), d). If d ≤ a/G these are the same up to a constant. -/
theorem menu_order (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 → M.card ≤ G →
      ∀ d : ℝ, 0 < d → d * (n:ℝ)^(1/3:ℝ) ≤ 1 → FineKnots (M ∪ {0,1} : Set ℝ) d →
      c * min (1/√(n*G)) (1/G) ≤
        ∫ X, knotLoss f X (M ∪ {0,1}) ∂sampleLaw f n - ∫ X, oracleLoss f X ∂sampleLaw f n ∧
      ∫ X, knotLoss f X (M ∪ {0,1}) ∂sampleLaw f n - ∫ X, oracleLoss f X ∂sampleLaw f n ≤
        C * min (√(d/n)) d := by
  obtain ⟨c, hc, h1⟩ := menu_excess h hne
  obtain ⟨C, hC, h2⟩ := menu_upper h
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1 G hG M hM hcard d hd hdT hS
  exact ⟨hn G hG M hM hcard, h2 n hn1 d hd hdT _ hS⟩

/-- The grid with G cells has gaps 1/G. -/
theorem grid_gaps {G : ℕ} (hG : 0 < G) : FineKnots {x | OnGrid G x} (1/G) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  refine ⟨⟨0, hG.le, by simp⟩, ⟨G, le_rfl, (div_self hG'.ne').symm⟩, fun z h1 h2 => ?_⟩
  have h0 : 0 ≤ z*G := by have : 0 < 1/(G:ℝ) := by positivity
                          have : 0 ≤ z := by linarith
                          positivity
  have a1 := Nat.floor_le h0
  have a2 := Nat.lt_floor_add_one (z*G)
  refine ⟨(⌊z*G⌋₊:ℝ)/G, ⟨⌊z*G⌋₊, ?_, rfl⟩, ?_, ?_⟩
  · have : (⌊z*G⌋₊:ℝ) ≤ G := a1.trans (mul_le_of_le_one_left hG'.le h2)
    exact_mod_cast this
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hG']; exact a2.le
  · rw [div_le_iff₀ hG']; exact a1

/-- The regular grid as a case of `menu_upper`. The bound is that of `grid_upper`. -/
theorem grid_from_menu (h : H1Density f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      ∫ X, gridLoss f X G ∂sampleLaw f n - ∫ X, oracleLoss f X ∂sampleLaw f n ≤
        C * min (1/√(n*G)) (1/G) := by
  obtain ⟨C, hC, h1⟩ := menu_upper h
  refine ⟨C, hC, fun n hn G hG => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := (Real.rpow_pos_of_pos hn0 _).trans_le hG
  have h2 := h1 n hn (1/G) (by positivity) (by rw [one_div_mul_eq_div, div_le_one hG']; exact hG) _
    (grid_gaps (by exact_mod_cast hG'))
  simp only [← gridLoss_knot] at h2
  have e : √(1/G/n) = 1/√((n:ℝ)*G) := by
    rw [div_div, mul_comm (G:ℝ), Real.sqrt_div zero_le_one, Real.sqrt_one]
  rwa [e] at h2

/-- The hypotheses hold for the density 1/2 + x. -/
example : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 → M.card ≤ G →
      ∀ d : ℝ, 0 < d → d * (n:ℝ)^(1/3:ℝ) ≤ 1 → FineKnots (M ∪ {0,1} : Set ℝ) d →
      c * min (1/√(n*G)) (1/G) ≤
        ∫ X, knotLoss density X (M ∪ {0,1}) ∂sampleLaw density n - ∫ X, oracleLoss density X ∂sampleLaw density n ∧
      ∫ X, knotLoss density X (M ∪ {0,1}) ∂sampleLaw density n - ∫ X, oracleLoss density X ∂sampleLaw density n ≤
        C * min (√(d/n)) d :=
  menu_order density_h1 fun h => by
    have := h 0 (by norm_num)
    norm_num [density] at this

end OracleCount.MenuOrder
