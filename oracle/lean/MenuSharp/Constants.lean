module

public import MenuSharp.FarProb
public import MenuSharp.WindowGain
import Mathlib.Tactic

/-! # The constants for one window can be chosen

`sizes_exist`: the inequalities in `Sizes` hold together for all fine meshes, and the far event and the
bad knots then have a small probability. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

/-- What the sizes give for the means. -/
structure SizesGood (d e ρ Y x η η₁ Λ w T s Kw C A' ϑ ε : ℝ) (k N H J₁ : ℕ) (R z L n : ℕ) (A B : ℝ) :
    Prop where
  sizes : Sizes d e ρ Y x η η₁ Λ w T A B s k N H R z J₁ L n
  R_pos : 0 < R
  long : 2*(R*d) ≤ Λ
  far : ∀ τ : ℕ, 2*L ≤ τ → gaussLaw {f | FarEv (3*Kw) (T+4*A) (2*Kw*√(k*d)+2*A) (2*Kw*√(k*d))
    (2*k) L J₁ n (τ/2) (k*τ) (groupSum (2*k) f) (noise (2*k) f)} ≤ ENNReal.ofReal (ε*(k*d))
  bad : H*d/η₁*ϑ + 12/(R*d*Λ^2)*A' + C*(H*d)/η^4 ≤ ε
  cut : B*((2*J₁+6:ℕ)*(k*d)) ≤ ε*√(k*d)

theorem far_size {Kf w₁ δ T Kw a₀ ζ ε D : ℝ} {L n J₁ : ℕ} (hKf : 0 < Kf) (hw₁ : 0 < w₁) (hδ : 0 < δ)
    (hT : 0 ≤ T) (hKw : 0 < Kw) (ha₀ : 0 < a₀) (hε : 0 < ε) (hL : w₁ ≤ 2*(L*δ))
    (hn : n*δ ≤ 5*ζ) (ha : a₀*√δ ≤ 1) (hD : D = 2*Kf/w₁*(5+T+3*Kw)^4)
    (hJ : (J₁:ℝ)^(-(1/8):ℝ) ≤ ε/(2*D)) (hζ : (2*Kw+2*a₀)*√(5*ζ) ≤ ε/(2*D)) :
    Kf/L*(1+(T+4*(a₀*√δ))+3*Kw)^4*((J₁:ℝ)^(-(1/8):ℝ) + (2*Kw*√δ+2*(a₀*√δ))*√n) ≤ ε*δ := by
  have hL0 : 0 < (L:ℝ) := by
    by_contra h
    have : L*δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hδ.le
    linarith
  have hD0 : 0 < D := by rw [hD]; positivity
  have hsq := Real.sqrt_nonneg δ
  have h1 : Kf/L ≤ 2*Kf/w₁*δ := by
    rw [div_le_iff₀ hL0]
    have : 2*Kf/w₁*δ*L = Kf*(2*(L*δ)/w₁) := by field_simp
    rw [this]
    exact le_mul_of_one_le_right hKf.le ((one_le_div hw₁).2 hL)
  have h2 : (2*Kw*√δ+2*(a₀*√δ))*√n ≤ ε/(2*D) := by
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn)
      (by positivity : 0 ≤ 2*Kw+2*a₀)) hζ)
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]; ring
  have h3 : (1+(T+4*(a₀*√δ))+3*Kw)^4 ≤ (5+T+3*Kw)^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h4 : 0 ≤ (J₁:ℝ)^(-(1/8):ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc _ ≤ 2*Kf/w₁*δ*(5+T+3*Kw)^4*(ε/(2*D) + ε/(2*D)) := by gcongr
    _ = (2*Kf/w₁*(5+T+3*Kw)^4)*δ*(ε/D) := by field_simp; ring
    _ = D*δ*(ε/D) := by rw [← hD]
    _ = _ := by field_simp

/-- **The constants exist.** -/
theorem sizes_exist (C A' : ℝ) (hC : 0 < C) : ∀ e ρ Y s x Kw w T ε : ℝ, 0 < e → e ≤ 1 →
    0 < ρ → ρ ≤ 1 → 1 ≤ Y → 0 < x → x < s → x ≤ 2 → 0 < Kw → 0 < w → 0 ≤ T → 0 < ε →
    ∃ (J₁ : ℕ) (Λ η η₁ ϑ r₁ : ℝ), 0 < Λ ∧ 0 < η ∧ 0 < η₁ ∧ 0 < ϑ ∧ 0 < r₁ ∧ r₁ ≤ 1 ∧
      ∀ N : ℕ, 0 < N → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (k H : ℕ) (d : ℝ), 0 < k → 0 < d → k*d ≤ δ₀ →
        r₁/2 ≤ H*d → H*d ≤ r₁ → ∃ (R z L n : ℕ) (A B : ℝ),
          SizesGood d e ρ Y x η η₁ Λ w T s Kw C A' ϑ ε k N H J₁ R z L n A B := by
  intro e ρ Y s x Kw w T ε he he1 hρ hρ1 hY hx hxs hx2 hKw hw hT hε
  obtain ⟨Kf, hKf, far⟩ := far_prob
  have hs : 0 < s := hx.trans hxs
  -- Λ
  obtain ⟨Λ, hΛ1, hΛ2⟩ : ∃ Λ : ℝ, 1 ≤ Λ ∧ 288*A'/(ρ*ε) ≤ Λ^2 := by
    refine ⟨max 1 (288*A'/(ρ*ε)), le_max_left _ _, ?_⟩
    have h1 := le_max_left 1 (288*A'/(ρ*ε)); have h2 := le_max_right 1 (288*A'/(ρ*ε))
    nlinarith
  have hΛ : 0 < Λ := by linarith
  set B₀ := 2*(Y+1)^2 + 2*(Λ+ρ)^2 with hB₀
  have hB₀0 : 0 < B₀ := by positivity
  set a₀ := B₀/(2*(s-x)) with ha₀
  have hsx : 0 < s-x := by linarith
  have ha0 : 0 < a₀ := by positivity
  set w₁ := min (w/4) (min 1 (1/(4*Kw^2))) with hw₁
  have hw0 : 0 < w₁ := by positivity
  have w1 : w₁ ≤ w/4 := min_le_left _ _
  have w3 : w₁ ≤ 1/(4*Kw^2) := (min_le_right _ _).trans (min_le_right _ _)
  set D := 2*Kf/w₁*(5+T+3*Kw)^4 with hD
  have hD0 : 0 < D := by positivity
  -- J₁
  obtain ⟨J₁, hJ1, hJ⟩ : ∃ J₁ : ℕ, 1 ≤ J₁ ∧ (J₁:ℝ)^(-(1/8):ℝ) ≤ ε/(2*D) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/8):ℝ)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    obtain ⟨n, h2, h3⟩ := ((eventually_ge_atTop 1).and
      (h1.eventually (gt_mem_nhds (by positivity : 0 < ε/(2*D))))).exists
    exact ⟨n, h2, h3.le⟩
  -- ζ
  set v := ε/(2*D)/(2*Kw+2*a₀) with hv
  have hv0 : 0 < v := by positivity
  set ζ := min (min (w₁/40) (ρ/128)) (min (x*ρ/(128*Y)) (v^2/5)) with hζ
  have hζ0 : 0 < ζ := by positivity
  have z1 : ζ ≤ w₁/40 := (min_le_left _ _).trans (min_le_left _ _)
  have z2 : ζ ≤ ρ/128 := (min_le_left _ _).trans (min_le_right _ _)
  have z3 : ζ ≤ x*ρ/(128*Y) := (min_le_right _ _).trans (min_le_left _ _)
  have z4 : ζ ≤ v^2/5 := (min_le_right _ _).trans (min_le_right _ _)
  have z3' : Y*(2*ζ) ≤ x*ρ/64 := by
    rw [le_div_iff₀ (by positivity)] at z3; linarith
  have z5 : (2*Kw+2*a₀)*√(5*ζ) ≤ ε/(2*D) := by
    have h1 : √(5*ζ) ≤ v := by
      rw [Real.sqrt_le_left hv0.le]; linarith
    calc _ ≤ (2*Kw+2*a₀)*v := by gcongr
      _ = _ := by rw [hv]; field_simp
  set η := min (ρ*ζ/408) (x*ρ/640) with hη
  have hη0 : 0 < η := by positivity
  have n1 : η ≤ ρ*ζ/408 := min_le_left _ _
  have n2 : η ≤ x*ρ/640 := min_le_right _ _
  set r₁ := min (min 1 (ζ/2)) (min (η/(2*Y)) (ε*η^4/(3*C))) with hr₁
  have hr0 : 0 < r₁ := by positivity
  have r1 : r₁ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : r₁ ≤ ζ/2 := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : r₁ ≤ η/(2*Y) := (min_le_right _ _).trans (min_le_left _ _)
  have r4 : r₁ ≤ ε*η^4/(3*C) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at r3 r4
  set η₁ := min η (s*r₁/8) with hη₁
  have hη1 : 0 < η₁ := by positivity
  have n3 : η₁ ≤ η := min_le_left _ _
  have n4 : η₁ ≤ s*r₁/8 := min_le_right _ _
  refine ⟨J₁, Λ, η, η₁, ε*η₁/3, r₁, hΛ, hη0, hη1, by positivity, hr0, r1, fun N hN => ?_⟩
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨δ₀, hδ₀, hδl⟩ := small_all [1, ζ/4, w₁/2, r₁/2, r₁/N, ρ/8, (ρ*ζ/64)^2, (1/a₀)^2,
    (ε/(B₀*(2*J₁+6)))^2] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hδl
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := hδl
  refine ⟨δ₀, hδ₀, fun k H d hk hd hkd hH1 hH2 => ?_⟩
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = k*d := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδe]; positivity
  have hdδ : d ≤ δ := by rw [hδe]; exact le_mul_of_one_le_left hd.le hk1
  rw [← hδe] at hkd
  replace m1 := hkd.trans m1; replace m2 := hkd.trans m2; replace m3 := hkd.trans m3
  replace m4 := hkd.trans m4; replace m5 := hkd.trans m5; replace m6 := hkd.trans m6
  replace m7 := hkd.trans m7; replace m8 := hkd.trans m8; replace m9 := hkd.trans m9
  rw [le_div_iff₀ hNr] at m5
  have q7 : √δ ≤ ρ*ζ/64 := (Real.sqrt_le_left (by positivity)).2 m7
  have q8 : √δ ≤ 1/a₀ := (Real.sqrt_le_left (by positivity)).2 m8
  have q9 : √δ ≤ ε/(B₀*(2*J₁+6)) := (Real.sqrt_le_left (by positivity)).2 m9
  have hsq := Real.sqrt_pos.2 hδ
  -- the numbers of cells
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℕ, R*d ≤ ρ/4 ∧ ρ/8 ≤ R*d := by
    refine ⟨⌊ρ/4/d⌋₊, ?_, ?_⟩
    · have := Nat.floor_le (show 0 ≤ ρ/4/d by positivity)
      rwa [le_div_iff₀ hd] at this
    · have := Nat.lt_floor_add_one (ρ/4/d)
      rw [div_lt_iff₀ hd] at this; linarith
  obtain ⟨z, hz1, hz2⟩ : ∃ z : ℕ, ζ ≤ z*d ∧ z*d ≤ 2*ζ := by
    refine ⟨⌈ζ/d⌉₊, ?_, ?_⟩
    · have := Nat.le_ceil (ζ/d)
      rwa [div_le_iff₀ hd] at this
    · have := Nat.ceil_lt_add_one (show 0 ≤ ζ/d by positivity)
      have h2 := mul_le_mul_of_nonneg_right this.le hd.le
      have h3 : (ζ/d+1)*d = ζ + d := by field_simp
      linarith
  obtain ⟨L, hL1, hL2⟩ : ∃ L : ℕ, L*δ ≤ w₁ ∧ w₁ ≤ 2*(L*δ) := by
    refine ⟨⌊w₁/δ⌋₊, ?_, ?_⟩
    · have := Nat.floor_le (show 0 ≤ w₁/δ by positivity)
      rwa [le_div_iff₀ hδ] at this
    · have := Nat.lt_floor_add_one (w₁/δ)
      rw [div_lt_iff₀ hδ] at this; linarith
  have toNat {a b : ℕ} (h : (a:ℝ)*d ≤ b*d) : a ≤ b := by exact_mod_cast le_of_mul_le_mul_right h hd
  have hRd : R*d ≤ ρ/4 := hR1
  -- n
  set n := z/k + 3 with hn
  have hnk : z < k*(z/k) + k := by
    have h1 := Nat.div_add_mod z k; have h2 := Nat.mod_lt z hk; omega
  have hn1 : n*δ ≤ 5*ζ := by
    have h1 : (k:ℝ)*(z/k:ℕ) ≤ z := by exact_mod_cast Nat.mul_div_le z k
    have h2 : (n:ℝ)*δ = k*(z/k:ℕ)*d + 3*δ := by rw [hn, hδe]; push_cast; ring
    have h3 : k*(z/k:ℕ)*d ≤ z*d := by gcongr
    linarith
  have hnL : 4*n ≤ L := by
    have h1 : ((4*n:ℕ):ℝ)*δ ≤ L*δ := by push_cast; linarith
    exact_mod_cast le_of_mul_le_mul_right h1 hδ
  have hLp : 1 ≤ L := by
    have : 3 ≤ n := by rw [hn]; exact Nat.le_add_left _ _
    omega
  set A := a₀*√δ with hA
  have hA1 : A ≤ 1 := by
    rw [le_div_iff₀ ha0] at q8; rw [hA]; linarith
  set B := 2*(Y+1)^2 + 2*(Λ+2*(R*d))^2 with hB
  have hBB : B ≤ B₀ := by
    have : 2*(R*d) ≤ ρ := by linarith
    rw [hB, hB₀]; gcongr
  have hRd0 : 0 < R*d := by linarith
  have hR0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h] at hRd0; simp at hRd0
    · exact h
  have hKwL : |2*Kw*√δ| * √L ≤ 1 := by
    rw [abs_of_pos (by positivity), mul_assoc, ← Real.sqrt_mul hδ.le]
    have h1 : √(δ*L) ≤ 1/(2*Kw) := by
      rw [Real.sqrt_le_left (by positivity)]
      calc δ*L = L*δ := by ring
        _ ≤ _ := hL1.trans (w3.trans (le_of_eq (by field_simp; norm_num)))
    calc _ ≤ 2*Kw*(1/(2*Kw)) := by gcongr
      _ = 1 := by field_simp
  refine ⟨R, z, L, n, A, B, ⟨?_, hR0, by linarith, fun τ hτ => ?_, ?_, ?_⟩⟩
  · refine ⟨hk, hd, by rw [← hδe]; exact m1, he, he1, hρ, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      n3, ?_, hx.le, hx2, ?_, hT, by positivity, rfl, ?_, hxs.le, hJ1, ?_, by omega, ?_⟩
    · exact toNat (by rw [← hδe]; linarith)
    · refine toNat ?_
      push_cast
      have : (k:ℝ)*N*d = δ*N := by rw [hδe]; ring
      rw [this]; linarith
    · refine toNat ?_
      push_cast; linarith
    · refine toNat ?_
      push_cast
      have : 4*(k:ℝ)*d = 4*δ := by rw [hδe]; ring
      rw [this]; linarith
    · refine toNat ?_
      push_cast; linarith
    · have : Y*(H*d) ≤ Y*r₁ := by gcongr
      linarith
    · rw [← hδe]
      have h1 : √(e*δ) ≤ √δ := Real.sqrt_le_sqrt (mul_le_of_le_one_left hδ.le he1)
      have h2 : ρ*ζ ≤ ρ*(z*d) := by gcongr
      linarith
    · have h2 : ρ*ζ ≤ ρ*(z*d) := by gcongr
      have : 0 < ρ*ζ := by positivity
      linarith
    · have h2 : s*(r₁/2) ≤ s*(H*d) := by gcongr
      have : 0 < s*r₁ := by positivity
      linarith
    · have h1 : Y*(z*d) ≤ Y*(2*ζ) := by gcongr
      have h2 : x*(ρ/8) ≤ x*(R*d) := by gcongr
      linarith
    · rw [← hδe]
      calc B*√δ ≤ B₀*√δ := by gcongr
        _ = _ := by rw [hA, ha₀]; field_simp
    · rw [← hδe]
      linarith [mul_comm δ (L:ℝ)]
    · have : 2*k*n = 2*(k*(z/k)) + 6*k := by rw [hn]; ring
      omega
  · rw [← hδe]
    refine (far (3*Kw) (T+4*A) (2*Kw*√δ+2*A) (2*Kw*√δ) (2*k) L J₁ n (τ/2) (k*τ) (by omega)
      (by positivity) (by positivity) (by positivity) hJ1 hLp hnL (by omega) hKwL).trans ?_
    exact ENNReal.ofReal_le_ofReal
      (far_size hKf hw0 hδ hT hKw ha0 hε hL2 hn1 hA1 hD hJ z5)
  · have b1 : H*d/η₁*(ε*η₁/3) ≤ ε/3 := by
      have : H*d/η₁*(ε*η₁/3) = H*d*(ε/3) := by field_simp
      rw [this]
      exact mul_le_of_le_one_left (by positivity) (hH2.trans r1)
    have b2 : 12/(R*d*Λ^2)*A' ≤ ε/3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hΛ2
      calc 12*A' ≤ Λ^2*(ρ*ε)/24 := by linarith
        _ = ε/3*(ρ/8*Λ^2) := by ring
        _ ≤ _ := by gcongr
    have b3 : C*(H*d)/η^4 ≤ ε/3 := by
      rw [div_le_iff₀ (by positivity)]
      calc C*(H*d) ≤ C*r₁ := by gcongr
        _ ≤ _ := by linarith
    linarith
  · rw [← hδe]
    rw [le_div_iff₀ (by positivity)] at q9
    have e1 : δ = √δ*√δ := (Real.mul_self_sqrt hδ.le).symm
    calc B*((2*J₁+6:ℕ)*δ) ≤ B₀*((2*J₁+6:ℕ)*δ) := by gcongr
      _ = √δ*(B₀*(2*J₁+6))*√δ := by push_cast; nth_rw 1 [e1]; ring
      _ ≤ _ := by gcongr

end OracleCount.MenuSharp
