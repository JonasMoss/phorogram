module

public import GridH1.UpperBound
public import PilotFine.LevelPilot
public import PilotFine.Stopped
public import PilotFine.Profile

/-! # The upper bound for all pilots at once

`upper_majorant` of `GridH1` for best fits to targets with slope bound φ + a, where φ is fixed and
the step function a may depend on the sample. The union bound over rounded step functions costs
O(n^(1/3)) bins only. -/

open MeasureTheory Set Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open SharpRisk GridGeneral GridH1
variable {f g φ : ℝ → ℝ} {lam : ℝ} {n G : ℕ}

/-- On grids G ≤ E n^(3/4) the critical bin size is at most E² n/G. -/
theorem critical_tie_mul {E : ℝ} (hE : 1 ≤ E) (hn : 0 < n) (hG : 0 < G)
    (h : (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ)) : criticalSize n G ≤ E^2*((n:ℝ)/G) := by
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < G := by exact_mod_cast hG
  have h4 : (G:ℝ)^4 ≤ E^4*(n:ℝ)^3 := by
    calc _ ≤ (E*(n:ℝ)^(3/4:ℝ))^4 := by gcongr
      _ = _ := by rw [mul_pow, ← rpow_mul_natCast (by positivity), ← rpow_natCast]; norm_num
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
  rw [criticalSize_pow, mul_pow, div_pow, mul_div_assoc', div_le_div_iff₀ h1 (by positivity)]
  calc _ = ((G:ℝ)^4)^2 := by ring
    _ ≤ (E^4*(n:ℝ)^3)^2 := by gcongr
    _ = E^8*(n:ℝ)^6 := by ring
    _ ≤ E^10*(n:ℝ)^6 := by gcongr; norm_num
    _ = _ := by ring

/-- `cellLen_allowed` of `GridH1` on these grids. -/
theorem cellLen_allowed_mul {c c₀ D : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hD : 1 ≤ D)
    (hcl : c*D ≤ c₀*lam) (hn : 0 < n) (hG : 0 < G) (htie : criticalSize n G ≤ D*((n:ℝ)/G))
    (k : ℕ) : 0 < cellLen c n G k ∧
      cellLen c n G k^5 ≤ c₀*lam/(G^2*n)*32^k ∧ cellLen c n G k ≤ c₀*n*lam/G^2*2^k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hq := criticalSize_pos hn hG
  have hq5 := criticalSize_pow (n := n) (G := G)
  have h0 : 0 < cellLen c n G k := lt_min one_pos (by positivity)
  have h1 : cellLen c n G k ≤ c*criticalSize n G/G*2^k := min_le_right _ _
  have hcl' : c ≤ c₀*lam := (le_mul_of_one_le_right hc.le hD).trans hcl
  set q := criticalSize n G
  refine ⟨h0, ?_, ?_⟩
  · have h3 : c^5 ≤ c₀*lam := by
      calc c^5 = c^4*c := by ring
        _ ≤ 1*c := mul_le_mul_of_nonneg_right (pow_le_one₀ hc.le hc1) hc.le
        _ ≤ _ := by linarith
    calc _ ≤ (c*q/G*2^k)^5 := pow_le_pow_left₀ h0.le h1 5
      _ = c^5*(q^5*32^k/G^5) := by
        rw [show (32:ℝ) = 2^5 by norm_num, ← pow_mul, mul_comm 5 k, pow_mul]; ring
      _ ≤ c₀*lam*(q^5*32^k/G^5) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by rw [hq5]; field_simp
  · calc _ ≤ c*q/G*2^k := h1
      _ ≤ c*(D*(n/G))/G*2^k := by gcongr
      _ = c*D*(n/G)/G*2^k := by ring
      _ ≤ c₀*lam*(n/G)/G*2^k := by gcongr
      _ = _ := by field_simp

/-- The sum of the levels is bounded by the visited stopped cells of all scales. -/
theorem lev_sum_sq {B : Bins} {m : ℕ} {t : ℕ → ℕ} (hφ : SqInt φ) (s : GridSeq B G m t)
    {c c₀ D : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hD : 1 ≤ D) (hcD : c*D ≤ c₀*lam) (hn : 0 < n)
    (hG : 0 < G) (htie : criticalSize n G ≤ D*((n:ℝ)/G)) (hcq : 1 ≤ c*criticalSize n G) {K : ℕ}
    (hK : (1 + ∫ x in (0:ℝ)..1, φ x ^ 2)*G ≤ 2^K) :
    ∑ j ∈ Finset.range (m-1), lev φ lam c₀ n G (t j) (t (j+2)) ≤
      ∑ k ∈ Finset.range K, (2*((posKnots B).image (stopCell φ (cellLen c n G k))).card + 1) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hΓ : 0 ≤ ∫ x in (0:ℝ)..1, φ x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hcl : c ≤ c₀*lam := (le_mul_of_one_le_right hc.le hD).trans hcD
  have hcl' : 0 < c₀*lam := by linarith
  have hbig : 1 + ∫ x in (0:ℝ)..1, φ x ^ 2 ≤ c*criticalSize n G/G*2^K := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hG']
    refine hK.trans ?_
    nlinarith [show (0:ℝ) < 2^K by positivity]
  have hfit (a b : ℕ) (hab : a ≤ b) (hb : b ≤ G) :
      Fits φ (c₀*lam/(G^2*n)) (c₀*n*lam/G^2) G K a b := by
    have hx : (0:ℝ) ≤ (a:ℝ)/G := by positivity
    have hy : (b:ℝ)/G ≤ 1 := (div_le_one hG').mpr (by exact_mod_cast hb)
    obtain ⟨h1, h2⟩ := sq_mono hφ.sq hx (grid_le G hab) hy
    have h3 := gridLen_nonneg (G := G) hab
    have h4 : gridLen G a b ≤ 1 := by rw [gridLen, sub_div]; linarith
    have hq := criticalSize_pos hn hG
    have hq5 := criticalSize_pow (n := n) (G := G)
    set q := criticalSize n G
    set Γ := ∫ x in (0:ℝ)..1, φ x ^ 2
    have h5 : c^5 ≤ c₀*lam := by
      calc c^5 = c^4*c := by ring
        _ ≤ 1*c := mul_le_mul_of_nonneg_right (pow_le_one₀ hc.le hc1) hc.le
        _ ≤ _ := by linarith
    constructor
    · calc _ ≤ 1*Γ := mul_le_mul (pow_le_one₀ h3 h4) h2 h1 zero_le_one
        _ ≤ 1+Γ := by linarith
        _ ≤ (1+Γ)^5 := le_self_pow₀ (by linarith) (by norm_num)
        _ ≤ (c*q/G*2^K)^5 := pow_le_pow_left₀ (by linarith) hbig 5
        _ = c^5*(q^5*32^K/G^5) := by
          rw [show (32:ℝ) = 2^5 by norm_num, ← pow_mul, mul_comm 5 K, pow_mul]; ring
        _ ≤ c₀*lam*(q^5*32^K/G^5) := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = _ := by rw [hq5]; field_simp
    · calc _ ≤ 1+Γ := by linarith
        _ ≤ c*q/G*2^K := hbig
        _ ≤ c*(D*(n/G))/G*2^K := by gcongr
        _ = c*D*(n/G)/G*2^K := by ring
        _ ≤ c₀*lam*(n/G)/G*2^K := by gcongr
        _ = _ := by field_simp
  calc _ ≤ ∑ j ∈ Finset.range (m-1), ((Finset.range K).filter fun k =>
        ¬ Fits φ (c₀*lam/(G^2*n)) (c₀*n*lam/G^2) G k (t j) (t (j+2))).card := by
        refine Finset.sum_le_sum fun j hj => level_card (hfit _ _ ?_ ?_)
        all_goals have hj' := Finset.mem_range.mp hj
        · exact s.le_of_le (by omega) (by omega)
        · have h4 := s.le_of_le (show j+2 ≤ m by omega) le_rfl
          rwa [s.last] at h4
    _ = ∑ k ∈ Finset.range K, ((Finset.range (m-1)).filter fun j =>
        ¬ Fits φ (c₀*lam/(G^2*n)) (c₀*n*lam/G^2) G k (t j) (t (j+2))).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k _ => ?_
        obtain ⟨h1, h2, h3⟩ := cellLen_allowed_mul hc hc1 hD hcD hn hG htie k
        exact unfit_le s hG hφ.sq h1 h2 h3

/-- The level bound for all step functions of mean square at most R at once, by a union bound over
the rounded ones. -/
theorem level_bound_profile : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ {f g : ℝ → ℝ} {lam : ℝ},
    PosDens f g lam → ∀ G n : ℕ, 0 < G → 0 < n → G ≤ n → ∀ (d : ℕ) (T : ℝ), 1 ≤ T →
    (2:ℝ)^d ≤ 2*T → ∀ R : ℝ, 0 ≤ R → ∀ φ, SqInt φ →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) n ≤ A*(1+log n) + (2*(1+4*R)+3)*T ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ a : ℕ → ℝ, ∑ i ∈ Finset.range (2^d), a i ^ 2 ≤ R*2^d →
        ∀ p, Continuous p → SlopeBound (fun x => φ x + blockFun d a x) p →
        ∀ B, GridFit p X G B → ∀ m k, GridSeq B G m k →
        ∃ b : ℕ → ℝ, ∑ i ∈ Finset.range (2^d), b i ^ 2 ≤ (1+4*R)*2^d ∧
          SlopeBound (fun x => φ x + blockFun d b x) p ∧
          (m:ℝ) ≤ Z X + 3*(∑ j ∈ Finset.range (m-1),
            lev (fun x => φ x + blockFun d b x) lam c n G (k j) (k (j+2)) : ℕ) := by
  obtain ⟨c, A, hc, hA, hlev⟩ := level_bound_pilot
  refine ⟨c, A, hc, hA, ?_⟩
  intro f g lam hf G n hG hn hGn d T hT hd R hR φ hφ
  let K := ⌈(1+4*R)*2^d⌉₊
  have hK : (1+4*R)*2^d ≤ K := Nat.le_ceil _
  have hK' : (K:ℝ) ≤ 2*(1+4*R)*T+1 := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ (1+4*R)*2^d by positivity)).le
    have h2 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1+4*R by positivity)
    linarith
  obtain ⟨Z, hZ, _, hZm, hZa⟩ := hlev hf G n hG hn hGn
    (profiles (Fin (2^d)) K) (fun κ x => φ x + profileFun d κ x)
    ⟨fun _ => 0, mem_profiles.mpr (by simp)⟩ fun _ _ => hφ.add (blockFun_sqInt d _)
  refine ⟨Z, hZ, hZm.trans ?_, ?_⟩
  · have h1 := profiles_card (Fin (2^d)) K
    have h2 : (0:ℝ) < (profiles (Fin (2^d)) K).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨fun _ => 0, mem_profiles.mpr (by simp)⟩
    have h3 := log_le_log h2 h1
    rw [log_pow, Fintype.card_fin] at h3
    push_cast at h3
    have h4 : (0:ℝ) ≤ K+2^d := by positivity
    have h5 := log_two_lt_d9
    have h6 : ((K:ℝ)+2^d)*log 2 ≤ K+2^d := mul_le_of_le_one_right h4 (by linarith)
    linarith
  · filter_upwards [hZa] with X hX a ha p hp hs B hB m k s
    obtain ⟨κ, hκ, hle, hsq⟩ := exists_profile d ha hK
    have hs' := hs.mono (hφ.add (blockFun_sqInt d a)) (hφ.add (blockFun_sqInt d _))
      fun x hx => add_le_add le_rfl (hle x hx)
    exact ⟨_, hsq, hs', hX κ hκ p hp hs' B hB m k s⟩

set_option maxHeartbeats 800000 in
/-- **Upper bound for all best fits to all pilots at once**, for a density on the line. The slope of
the pilot is bounded by φ + a. Here φ is deterministic with ∫φ² ≤ R, and may depend on n. The step
function a on blocks of length between 1/2 n^(-1/3) and n^(-1/3) has mean square at most R, and may
depend on the sample. -/
theorem pilot_majorant (hf : PosDens f g lam) {E R : ℝ} (hE : 1 ≤ E) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (n:ℝ)^(1/3:ℝ) ≤ 2^d →
    (2:ℝ)^d ≤ 2*(n:ℝ)^(1/3:ℝ) → ∀ G : ℕ,
    (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
    ∀ φ, SqInt φ → ∫ x in (0:ℝ)..1, φ x ^ 2 ≤ R →
    ∃ M : (Fin n → ℝ) → ℝ, Integrable M (iidLaw (densLaw f) n) ∧
      ∫ X, M X ∂iidLaw (densLaw f) n ≤ C*gridOrder n G ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ a : ℕ → ℝ,
        ∑ i ∈ Finset.range (2^d), a i ^ 2 ≤ R*2^d →
        ∀ p, Continuous p → SlopeBound (fun x => φ x + blockFun d a x) p →
        ∀ B, GridFit p X G B → ∀ m k, GridSeq B G m k → (m:ℝ) ≤ M X := by
  have := hf.prob
  have hlam := hf.pos
  obtain ⟨c₀, A₀, hc₀, hA₀, hlev⟩ := level_bound_profile
  obtain ⟨A, hA, hvis⟩ := pilot_visit hf E
    (show 0 ≤ 1+4*R by positivity)
  let R' := 1+4*R
  have hR' : 0 ≤ R' := by positivity
  let Γ := 4*R'
  have hΓ : 0 ≤ Γ := by positivity
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1+Γ) (show (1:ℝ) < 2 by norm_num)
  let c : ℝ := min 1 (c₀*lam/E^2)
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hE0 : 0 < E := by linarith
  have hD : 1 ≤ E^2 := one_le_pow₀ hE
  have hcD : c*E^2 ≤ c₀*lam := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have hbig : ∀ᶠ n : ℕ in atTop, E ≤ (n:ℝ)^(1/4:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ⟨1/c^2+3*A₀+6*A*(4/c+(L+13))+3*(L+13)+(2*R'+3), by positivity, ?_⟩
  filter_upwards [hvis, eventually_ge_atTop 1, hbig] with n hvis hn1 hnE d hd hd' G hG hGn φ hφ hφR
  obtain ⟨hT0, hn, _⟩ := cube_scale n
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hT1 : 1 ≤ (n:ℝ)^(1/3:ℝ) := one_le_rpow hn1' (by norm_num)
  set T := (n:ℝ)^(1/3:ℝ)
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hn2 : 0 < n := hn1
  have hG' : (0:ℝ) < G := by linarith
  have hG1 : (1:ℝ) ≤ G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hvis := hvis d hd hd' G hG0 hGn φ hφ (hφR.trans (by linarith))
  have htie := critical_tie_mul hE hn2 hG0 hGn
  have hGle : (G:ℝ) ≤ n := by
    calc (G:ℝ) ≤ (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(3/4:ℝ) := hGn.trans (by gcongr)
      _ = n := by rw [← rpow_add hn0]; norm_num
  have hq := criticalSize_pos hn2 hG0
  have hq5 := criticalSize_pow (n := n) (G := G)
  have hJT := le_gridOrder hn2 hG0 hT' hn hG
  have hJsq := gridOrder_sq hn2 hG0 hT' hn
  have hG3 : (G:ℝ)^3 = criticalSize n G^5*n := by rw [hq5]; field_simp
  by_cases hcq : c*criticalSize n G < 1
  · set q := criticalSize n G
    set Jt := gridOrder n G
    have hJ0 : 0 < Jt := by linarith
    refine ⟨fun _ => G, integrable_const _, ?_, ae_of_all _ fun X a _ p _ _ B _ m k s =>
      Nat.cast_le.mpr s.le⟩
    rw [integral_const, probReal_univ, one_smul]
    have h1 : (G:ℝ) ≤ T/c^2 := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      have h3 : c^6*q^5 ≤ 1 := by
        have h4 : (c*q)^5 ≤ 1 := pow_le_one₀ (by positivity) hcq.le
        calc c^6*q^5 = c*(c*q)^5 := by ring
          _ ≤ 1*1 := mul_le_mul (by linarith) h4 (by positivity) (by norm_num)
          _ = 1 := one_mul _
      rw [hG3, hn, div_pow, le_div_iff₀ (by positivity)]
      calc q^5*T^3*(c^2)^3 = (c^6*q^5)*T^3 := by ring
        _ ≤ 1*T^3 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = T^3 := one_mul _
    calc (G:ℝ) ≤ 1/c^2*T := by rw [one_div_mul_eq_div]; exact h1
      _ ≤ 1/c^2*Jt := mul_le_mul_of_nonneg_left hJT (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hJ0.le
        have : 0 ≤ 6*A*(4/c+(L+13)) := by positivity
        have : (0:ℝ) ≤ 3*(L+13) := by positivity
        have : (0:ℝ) ≤ 2*R'+3 := by positivity
        linarith
  push Not at hcq
  obtain ⟨p, hp1, hp2⟩ := log_power hG1
  let K := L+p
  have hK : (1+Γ)*G ≤ 2^K := by
    unfold K; rw [pow_add]; gcongr
  have hw (k : ℕ) := cellLen_allowed_mul hc hc1 hD hcD hn2 hG0 htie k
  have hv (k : ℕ) := hvis (cellLen c n G k) (hw k).1 (min_le_left _ _)
  choose V hV hV0 hVm hVa using hv
  have hterm (k : ℕ) : √(T/cellLen c n G k) ≤ gridOrder n G/c*(1/√((2:ℝ)^k)) + √T := by
    have hJ := gridOrder_nonneg (n := n) (G := G)
    unfold cellLen
    rcases min_choice 1 (c*criticalSize n G/G*2^k) with h | h
    · rw [h, div_one]
      have : 0 ≤ gridOrder n G/c*(1/√((2:ℝ)^k)) := by positivity
      linarith
    · rw [h]
      have e : T/(c*criticalSize n G/G*2^k) = gridOrder n G^2/c/2^k := by
        have : T*G = gridOrder n G^2*criticalSize n G := hJsq.symm
        field_simp
        linarith
      have h2 : √(gridOrder n G^2/c) ≤ gridOrder n G/c := by
        rw [sqrt_le_left (by positivity), div_pow]
        have : c^2 ≤ c := by nlinarith
        gcongr
      rw [e, sqrt_div (by positivity), mul_one_div]
      have := div_le_div_of_nonneg_right h2 (sqrt_nonneg ((2:ℝ)^k))
      have := sqrt_nonneg T
      linarith
  set Jt := gridOrder n G
  have hJ0 : 0 < Jt := by linarith
  obtain ⟨Z, hZ, hZm, hZa⟩ := hlev hf G n hG0 hn2 (by exact_mod_cast hGle) d T hT1 hd' R hR φ hφ
  have hVs := (integrable_finsetSum (Finset.range K) fun k _ => hV k).const_mul 6
  have hKT : (K:ℝ) ≤ (L+13)*√T := by
    have h1 : log G ≤ log n := log_le_log hG' hGle
    have h2 : 1 ≤ √T := one_le_sqrt.mpr hT1
    have h3 : log n = 6*log √T := by
      rw [log_sqrt hT'.le, hn, log_pow]; push_cast; ring
    have h4 := log_le_sub_one_of_pos (show 0 < √T by linarith)
    have h5 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    unfold K; push_cast
    nlinarith
  have hsT := mul_self_sqrt hT'.le
  have hKT' : (K:ℝ)*√T ≤ (L+13)*T := by
    calc _ ≤ (L+13)*√T*√T := by gcongr
      _ = _ := by rw [mul_assoc, hsT]
  have hKT'' : (K:ℝ) ≤ (L+13)*T := by
    refine le_trans ?_ hKT'
    exact le_mul_of_one_le_right (Nat.cast_nonneg K) (one_le_sqrt.mpr hT1)
  refine ⟨fun X => Z X + 6*∑ k ∈ Finset.range K, V k X + 3*K,
    (hZ.add hVs).add (integrable_const _), ?_, ?_⟩
  · have e1 : ∫ X, (Z X + 6*∑ k ∈ Finset.range K, V k X + 3*K) ∂iidLaw (densLaw f) n =
        (∫ X, (Z X + 6*∑ k ∈ Finset.range K, V k X) ∂iidLaw (densLaw f) n) + 3*K := by
      refine (integral_add (hZ.add hVs) (integrable_const (3*(K:ℝ)))).trans ?_
      rw [integral_const, probReal_univ, one_smul]; rfl
    rw [e1, integral_add hZ hVs, integral_const_mul, integral_finsetSum _ fun k _ => hV k]
    have h1 : A₀*(1+log n) ≤ 3*A₀*T := by
      have : log n ≤ 3*(T-1) := by
        rw [hn, log_pow]
        push_cast
        linarith [log_le_sub_one_of_pos hT']
      nlinarith
    have h3 : ∑ k ∈ Finset.range K, ∫ X, V k X ∂iidLaw (densLaw f) n ≤
        A*(Jt/c*4+(L+13)*T) := by
      calc _ ≤ ∑ k ∈ Finset.range K, A*(Jt/c*(1/√((2:ℝ)^k))+√T) :=
            Finset.sum_le_sum fun k _ => (hVm k).trans (mul_le_mul_of_nonneg_left (hterm k) hA)
        _ = A*(Jt/c*∑ k ∈ Finset.range K, 1/√((2:ℝ)^k)+K*√T) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
        _ ≤ _ := by
          have := geometric_root K
          gcongr
    have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    have h4 : A*(Jt/c*4+(L+13)*T) ≤ A*(4/c+(L+13))*Jt := by
      calc _ ≤ A*(Jt/c*4+(L+13)*Jt) := by gcongr
        _ = _ := by ring
    have h5 : 3*A₀*T ≤ 3*A₀*Jt := by gcongr
    have h8 : (2*R'+3)*T ≤ (2*R'+3)*Jt := by gcongr
    have h6 : 0 ≤ 1/c^2*Jt := by positivity
    have h7 : (K:ℝ) ≤ (L+13)*Jt := hKT''.trans (by gcongr)
    linarith
  · filter_upwards [hZa, ae_all_iff.mpr hVa] with X hX hXV a ha p hp hs B hB m k s
    obtain ⟨b, hsq, hs, h1⟩ := hX a ha p hp hs B hB m k s
    have hKψ : (1 + ∫ x in (0:ℝ)..1, (φ x + blockFun d b x)^2)*G ≤ 2^K := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hG'.le) hK
      have h1 := sq_add_le hφ (blockFun_sqInt d b) (zero_le_one (α := ℝ))
      have h2 := blockFun_mean hsq
      change 1 + ∫ x in (0:ℝ)..1, (φ x + blockFun d b x)^2 ≤ 1 + 4*(1+4*R)
      linarith
    have h2 : ((∑ j ∈ Finset.range (m-1),
        lev (fun x => φ x + blockFun d b x) lam c₀ n G (k j) (k (j+2)) : ℕ):ℝ) ≤
        2*∑ i ∈ Finset.range K, V i X + K := by
      refine le_trans (Nat.cast_le.mpr (lev_sum_sq (hφ.add (blockFun_sqInt d b)) s hc hc1
        hD hcD hn2 hG0 htie hcq hKψ)) ?_
      push_cast
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range K) => hXV i _ hsq p hp hs B hB
      linarith
    linarith

end OracleCount.PilotFine
