module

public import LineCount.Modulus
public import LineCount.Mesh
import Mathlib.Tactic

/-!
# A comparison with few places

`tail_unit` is `LineCount.flat_unit` with a mesh of about `m` points and intervals of length at
least `1/R`. The random part has mean of order `m + √R`. The price is a deterministic part of
order `k/R + k/m²`. For `m` and `√R` a small multiple of `k^(1/3)` both parts are small compared
with `k^(2/3)` and `k^(1/3)` in the right way (Lemma H3 of contents-proof.md, Step 2).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.Tail
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.SharpCount
open OracleCount.LineCount

/-- **Comparison and short intervals, in mean**, with `m` mesh points and length `1/R`. -/
theorem tail_unit : ∃ C : ℝ, 0 < C ∧ ∀ (φ γ : ℝ → ℝ), Dens φ γ → Flat φ →
    ∀ k : ℕ, 2 ≤ cube k → ∀ m : ℕ, 0 < m → ∀ R : ℝ, 1 ≤ R → R ≤ cube k^2 →
    ∃ W : (Fin k → ℝ) → ℝ, (∀ Y, 0 ≤ W Y) ∧
      Integrable W (iidLaw (densLaw φ) k) ∧ (∫ Y, W Y ∂iidLaw (densLaw φ) k) ≤ C*(m + √R) ∧
      ∀ᵐ Y ∂iidLaw (densLaw φ) k,
        (∀ a b, 0 ≤ a → b ≤ 1 → 1/R ≤ b-a →
          ∃ D, Patch (fun _ => True) a b D ∧ k*lossOf φ Y D ≤ W Y + k*(4/R + 1/m^2)) ∧
        ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → r-l ≤ 1/R → k*sampleMass Y l r ≤ W Y + 3*k/R := by
  obtain ⟨C, hC, hmod⟩ := OracleCount.LineCount.modulus_long
  refine ⟨10+6*C, by positivity, fun φ γ hD h k hk m hm R hR1 hRk => ?_⟩
  have := hD.prob
  have hφ2 := fun x hx => (h.bounds x hx).2
  obtain ⟨Z₀, z0, zi₀, ze₀, hZ₀⟩ := hmod φ γ hD hφ2 k hk (2*R) (by linarith) (by linarith)
  -- a version of Z that is nonnegative everywhere
  set Z : (Fin k → ℝ) → ℝ := fun Y => max (Z₀ Y) 0
  have hZZ : Z =ᵐ[iidLaw (densLaw φ) k] Z₀ := z0.mono fun Y hY => max_eq_left hY
  have zi : Integrable Z (iidLaw (densLaw φ) k) := zi₀.congr hZZ.symm
  have ze : (∫ Y, Z Y ∂iidLaw (densLaw φ) k) ≤ C*√(2*R) := by
    rw [integral_congr_ae hZZ]; exact ze₀
  have hZ : ∀ᵐ Y ∂iidLaw (densLaw φ) k, ∀ l r, 0 ≤ l → r ≤ 1 → 1/(2*R) ≤ r-l →
      k*massErr φ Y l r^2 ≤ Z Y*(r-l) := by
    filter_upwards [hZ₀] with Y hY l r hl hr hlr
    have h0 : 0 ≤ r - l := le_trans (by positivity) hlr
    exact (hY l r hl hr hlr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
  have z0' (Y : Fin k → ℝ) : 0 ≤ Z Y := le_max_right _ _
  set T := cube k
  have hT : 0 < T := by linarith
  have hkT : (k:ℝ) = T^3 := (cube_pow k).symm
  have hk0' : (0:ℝ) < k := by rw [hkT]; positivity
  have hk0 : 0 < k := by exact_mod_cast hk0'
  have hR0 : 0 < R := by linarith
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨M, hMI, hMc, hM⟩ := exists_mesh hD.cont h hm
  have hcell (e) (he : e ∈ consec M) : 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1 := by
    obtain ⟨h1, h2, h3, -⟩ := mem_consec.mp he
    exact ⟨(hMI _ h1).1, h3, (hMI _ h2).2⟩
  let N (Y : Fin k → ℝ) : ℝ := ∑ e ∈ consec M, k*massErr φ Y e.1 e.2^2/(e.2-e.1)
  have hvar (e) (he : e ∈ consec M) := hD.mass_var hk0 (hcell e he).1 (hcell e he).2.1.le
    (hcell e he).2.2
  have hNi : Integrable N (iidLaw (densLaw φ) k) :=
    integrable_finsetSum _ fun e he => ((hvar e he).1.const_mul _).div_const _
  have hNe : (∫ Y, N Y ∂iidLaw (densLaw φ) k) ≤ 10*m := by
    simp only [N]
    rw [integral_finsetSum _ fun e he => ((hvar e he).1.const_mul _).div_const _]
    refine (Finset.sum_le_sum (g := fun _ => (2:ℝ)) fun e he => ?_).trans ?_
    · obtain ⟨p1, p2, p3⟩ := hcell e he
      have hp := sub_pos.mpr p2
      rw [integral_div, integral_const_mul, div_le_iff₀ hp]
      have h1 := mul_le_mul_of_nonneg_left (hvar e he).2 hk0'.le
      rw [mul_div_cancel₀ _ hk0'.ne'] at h1
      exact h1.trans (prim_two hD hφ2 p1 p2.le p3)
    · rw [Finset.sum_const, nsmul_eq_mul]
      have h1 : ((consec M).card:ℝ) ≤ 5*m := by exact_mod_cast (consec_card M).trans hMc
      linarith
  have hN0 (Y) : 0 ≤ N Y := Finset.sum_nonneg fun e he => by
    have := sub_pos.mpr (hcell e he).2.1; positivity
  have hsq : √(2*R) ≤ 2*√R := by
    rw [Real.sqrt_mul (by norm_num)]
    gcongr
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine ⟨fun Y => N Y + 3*Z Y, fun Y => by have := hN0 Y; have := z0' Y; positivity,
    hNi.add (zi.const_mul 3), ?_, ?_⟩
  · rw [integral_add hNi (zi.const_mul 3), integral_const_mul]
    have : 0 ≤ √R := Real.sqrt_nonneg _
    nlinarith
  · filter_upwards [hZ] with Y hY
    have hY0 := z0' Y
    have hY' := hN0 Y
    refine ⟨fun a b ha hb hab => ?_, fun l r hl hlr hr hd => ?_⟩
    · obtain ⟨D, d1, d2⟩ := mesh_patch hD h hM (show 0 < 1/(2*R) by positivity) hY0 hY
        ha hb (le_trans (le_of_eq (by field_simp)) hab)
      refine ⟨D, d1, d2.trans ?_⟩
      have h1 : k*(8*(1/(2*R))+1/(m:ℝ)^2) = k*(4/R + 1/m^2) := by field_simp; ring
      change N Y + _ + _ ≤ _
      linarith
    · set s := 1/R with hs
      have hs0 : 0 < s := by positivity
      have hs1 : s ≤ 1 := by rw [hs, div_le_one hR0]; exact hR1
      set l' := min l (1-s)
      have h1 : 0 ≤ l' := le_min hl (by linarith)
      have h2 : r ≤ l'+s := by
        rcases min_choice l (1-s) with h3 | h3
        · have : l' = l := h3
          linarith
        · have : l' = 1-s := h3
          linarith
      have h3 : l'+s ≤ 1 := by have := min_le_right l (1-s); linarith
      have h4 : sampleMass Y l r ≤ sampleMass Y l' (l'+s) := by
        rw [sampleMass_card, sampleMass_card]
        have : l' ≤ l := min_le_left _ _
        gcongr
      have h5 := hY l' (l'+s) h1 h3 (by
        rw [add_sub_cancel_left, hs, div_le_div_iff₀ (by positivity) hR0]; linarith)
      rw [add_sub_cancel_left] at h5
      have h6 := prim_two hD hφ2 h1 (by linarith : l' ≤ l'+s) h3
      have h7 : sampleMass Y l' (l'+s) = massErr φ Y l' (l'+s) + (prim φ (l'+s) - prim φ l') := by
        rw [massErr]; ring
      set x := massErr φ Y l' (l'+s)
      have h8 : k*x ≤ k*s + Z Y := by
        have h9 : (k*x)^2 ≤ (k*s)*Z Y := by
          calc (k*x)^2 = k*(k*x^2) := by ring
            _ ≤ k*(Z Y*s) := by gcongr
            _ = _ := by ring
        have : 0 ≤ k*s := by positivity
        nlinarith [sq_nonneg (k*s - Z Y), sq_nonneg (k*x - k*s - Z Y)]
      have h9 : (k:ℝ)*s = k/R := by rw [hs]; ring
      calc k*sampleMass Y l r ≤ k*(x + (prim φ (l'+s) - prim φ l')) := by
            rw [← h7]; gcongr
        _ ≤ k*x + k*(2*(l'+s-l')) := by rw [mul_add]; gcongr
        _ ≤ N Y + 3*Z Y + 3*k/R := by
            have : (k:ℝ)*(2*(l'+s-l')) = 2*(k/R) := by rw [← h9]; ring
            have : 3*(k:ℝ)/R = 3*(k/R) := by ring
            nlinarith

end TameBins.Profile.Tails.Tail
