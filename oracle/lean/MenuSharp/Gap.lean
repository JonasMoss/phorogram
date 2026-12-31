module

public import MenuSharp.PeriodicMenu
public import MenuLower.Sharp
import PhiFinite.MatchBound
import PhiFinite.LawFinal
import Mathlib.Tactic

/-! # Every menu costs at least the sharp constant, for the walk

`menu_gap`: `MenuGap c'` for every c' below `lawC`. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite MenuLower
open SharpCount.Mesh (best tot cst)

/-- The gain, for σ = rδ and the mean gap a. -/
theorem ratio_num {c Δ θ G σ a : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) (hθ : 0 < θ) (hθ2 : θ*(4*(c+1)) ≤ Δ)
    (hG : 0 < G) (hG2 : 8*c ≤ Δ*(G*θ^2)) (h1 : θ^2/2 ≤ σ) (h2 : σ ≤ θ^2) (ha0 : 0 < a)
    (ha : 1 ≤ a*(σ+1/G)) : c - Δ ≤ √σ*(c*(√a - 1) - 1) := by
  have hσ : 0 < σ := by have : 0 < θ^2 := by positivity
                        linarith
  have s1 : √σ ≤ θ := (Real.sqrt_le_left hθ.le).2 h2
  have s2 : 1 - 1/(G*σ) ≤ √σ*√a := by
    rw [← Real.sqrt_mul hσ.le]
    have h4 : 1 ≤ σ*a*(1 + 1/(G*σ)) := by
      have : σ*a*(1+1/(G*σ)) = a*(σ+1/G) := by field_simp
      linarith
    have h5 : 0 < 1/(G*σ) := by positivity
    have h6 : 0 < σ*a := by positivity
    rcases le_or_gt (1/(G*σ)) 1 with h | h
    · have h7 : 1 - 1/(G*σ) ≤ σ*a := by
        refine le_of_mul_le_mul_right (h4.trans' ?_) (by linarith : 0 < 1 + 1/(G*σ))
        nlinarith
      exact Real.le_sqrt_of_sq_le ((pow_le_of_le_one (by linarith) (by linarith) two_ne_zero).trans h7)
    · exact (by linarith : 1 - 1/(G*σ) ≤ 0).trans (Real.sqrt_nonneg _)
  have s3 : c*(1/(G*σ)) ≤ Δ/4 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have : Δ*(G*(θ^2/2)) ≤ Δ*(G*σ) := by gcongr
    linarith
  have s4 : √σ*(c+1) ≤ θ*(c+1) := by gcongr
  have s5 := mul_le_mul_of_nonneg_left s2 hc.le
  linarith

/-- **Every menu costs at least the sharp constant**, for the walk. -/
theorem menu_gap {c' : ℝ} (hc' : 0 < c') (hc : c' < lawC) : MenuGap c' := by
  have hC : 0 < lawC := hc'.trans hc
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = lawC - c' := ⟨_, rfl⟩
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨θ, hθe⟩ : ∃ θ, θ = Δ/(4*(lawC+1)) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθe]; positivity
  have hθ2 : θ*(4*(lawC+1)) ≤ Δ := by rw [hθe]; exact (by field_simp : _ = Δ).le
  obtain ⟨G, hG⟩ := exists_nat_gt (8*lawC/(Δ*θ^2))
  have hG0 : (0:ℝ) < G := lt_trans (by positivity) hG
  have hG2 : 8*lawC ≤ Δ*(G*θ^2) := by
    rw [div_lt_iff₀ (by positivity)] at hG; linarith
  obtain ⟨x₁, δ₀, N, hx₁, hδ₀, hN, H⟩ := menu_mean G one_pos
  refine ⟨max (max 1 (θ^2/δ₀)) ((2*c'/x₁)^2), 1, θ^2, by positivity, by positivity,
    fun {r d m A} hr hd hdr hL hmA hcard => ?_⟩
  have r1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
  have r2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
  have r3 := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hsr : 0 < √r := Real.sqrt_pos.2 hr0
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hL; norm_num at hL
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  -- the coarse cells
  obtain ⟨k, hk, k1, k2⟩ : ∃ k : ℕ, 0 < k ∧ r*(k*d) ≤ θ^2 ∧ θ^2/2 ≤ r*(k*d) := by
    have h1 : 1 ≤ θ^2/(r*d) := by rw [one_le_div (by positivity)]; linarith
    refine ⟨⌊θ^2/(r*d)⌋₊, Nat.floor_pos.2 h1, ?_, ?_⟩
    · have := Nat.floor_le (show 0 ≤ θ^2/(r*d) by positivity)
      rw [le_div_iff₀ (by positivity)] at this; linarith
    · have h2 := Nat.lt_floor_add_one (θ^2/(r*d))
      have h3 : (1:ℝ) ≤ ⌊θ^2/(r*d)⌋₊ := by exact_mod_cast Nat.floor_pos.2 h1
      have h4 : θ^2/(r*d) ≤ 2*⌊θ^2/(r*d)⌋₊ := by linarith
      rw [div_le_iff₀ (by positivity)] at h4; linarith
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < k*d := mul_pos hk0 hd
  have hkd : k*d ≤ δ₀ := by
    rw [div_le_iff₀ hδ₀] at r2
    exact le_of_mul_le_mul_left (k1.trans (by linarith)) hr0
  obtain ⟨L, H⟩ := H k d hk hd hkd
  -- the pattern
  have hGn : 0 < G := by exact_mod_cast hG0
  obtain ⟨Nb, hNb, hB⟩ := cut_pattern hk hGn hm hmA
  set C := moreMenu A (k*G) m with hCe
  have hNb0 : (0:ℝ) < Nb := by exact_mod_cast hB.N_pos
  have gain : c' ≤ √(r*(k*d))*(lawC*(√((m:ℝ)/Nb) - 1) - 1) := by
    have h1 := ratio_num (a := (m:ℝ)/Nb) hC hΔ0 hθ hθ2 hG0 hG2 k2 k1 (by positivity) ?_
    · linarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ hNb0, one_mul]
      have h2 : (Nb:ℝ) ≤ k*(A.card + ((m/(k*G) : ℕ):ℝ)) := by
        exact_mod_cast hNb.trans (Nat.mul_le_mul_left k more_card)
      have h3 : ((m/(k*G) : ℕ):ℝ) ≤ m/(k*G) := by exact_mod_cast Nat.cast_div_le (α := ℝ)
      calc (Nb:ℝ) ≤ k*(r*(m*d) + m/(k*G)) := h2.trans (by gcongr)
        _ = m*(r*(k*d)+1/G) := by field_simp
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv⟩ : ∃ v, v = barRisk A 1 1 d m/(m*d) := ⟨_, rfl⟩
  have hmd : 0 < m*d := by positivity
  have hv1 : v < sharpC + c'/√r := by rw [hv, div_lt_iff₀ hmd]; exact hcon
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 2*((m*d)^3/12+1) := ⟨_, rfl⟩
  have hC₀0 : 0 < C₀ := by rw [hC₀]; positivity
  have r4 : c'/√r ≤ x₁/2 := by
    have := Real.le_sqrt_of_sq_le r3
    rw [div_le_iff₀ hx₁] at this
    rw [div_le_iff₀ hsr]; linarith
  -- a long piece
  obtain ⟨n, hn⟩ := exists_nat_ge ((max (max L (m*d)) (max (2*C₀/x₁) (C₀/(sharpC+c'/√r-v)+1)))/(k*d*N))
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ (by positivity)] at hn
  obtain ⟨l, hl⟩ : ∃ l, l = k*d*((N*n : ℕ):ℝ) := ⟨_, rfl⟩
  have hln : (n:ℝ)*(k*d*N) = l := by rw [hl]; push_cast; ring
  rw [hln] at hn
  have l1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have l2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have l3 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have l4 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hl0 : 0 < l := hmd.trans_le l2
  have eM : ((k*(N*n) : ℕ):ℝ)*d = l := by rw [hl]; push_cast; ring
  have hmM : m ≤ k*(N*n) := by
    have : (m:ℝ)*d ≤ ((k*(N*n) : ℕ):ℝ)*d := by rw [eM]; exact l2
    exact_mod_cast le_of_mul_le_mul_right this hd
  have hV (σ : ℕ) : barRisk (piece (isCut C m) (k*(N*n)) σ) 1 1 d (k*(N*n)) ≤ v*l + C₀ := by
    refine (piece_mean hd hm (more_of hmA hm le_rfl) hmM σ).trans ?_
    rw [hC₀]
    refine add_le_add (le_trans (mul_le_mul_of_nonneg_left (barRisk_more hd hm hmA
      fun i hi h0 h1 => more_of hi h0 h1) (by positivity)) (le_of_eq ?_)) le_rfl
    rw [hv, ← eM]; field_simp
  have lo := best_mean_ge hd (k*(N*n))
  rw [show d*((k*(N*n) : ℕ):ℝ) = l by rw [← eM]; ring] at lo
  have a1 : v*l ≤ (sharpC+c'/√r)*l := by gcongr
  have a2 : c'/√r*l ≤ x₁/2*l := by gcongr
  have a3 : C₀ ≤ x₁/2*l := by rw [div_le_iff₀ hx₁] at l3; linarith
  obtain ⟨p1, p2⟩ := piece_parts (B := isCut C m) (x₁ := x₁) (P := m) hd (by omega) hV
    (by rw [← hl]; linarith)
  have h1 := H n m Nb _ _ hB (by rw [← hl]; exact l1) p1
  have hκ : (0:ℝ) < (k*m : ℕ) := by exact_mod_cast Nat.mul_pos hk hm
  have h2 := h1.trans ((div_le_iff₀ hκ).2 ((Finset.sum_le_card_nsmul _ _ _ fun σ _ => p2 σ).trans_eq (by
    rw [Finset.card_range, nsmul_eq_mul, mul_comm])))
  rw [← hl] at h2
  have h3 : c'/√r ≤ √(k*d)*(lawC*(√((m:ℝ)/Nb) - 1) - 1) := by
    rw [div_le_iff₀ hsr]
    refine gain.trans (le_of_eq ?_)
    rw [Real.sqrt_mul hr0.le]; ring
  have h4 : c'/√r*l ≤ √(k*d)*(lawC*(√((m:ℝ)/Nb) - 1) - 1)*l := by gcongr
  have h5 : 0 < sharpC+c'/√r-v := by linarith
  have h6 : C₀ < (sharpC+c'/√r-v)*l := by
    have : C₀/(sharpC+c'/√r-v) < l := by linarith
    rwa [div_lt_iff₀ h5, mul_comm] at this
  linarith

end OracleCount.MenuSharp
