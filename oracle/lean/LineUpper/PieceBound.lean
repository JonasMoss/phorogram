module

public import LineUpper.Local
public import LineUpper.Subsample
public import LineUpper.UnitStat
public import LineUpper.Mean

/-! The local bound with explicit constants. The count on [u,u+w) is dominated almost surely by an
integrable variable with expectation of order (nq)^{2/3}, where q is the mass of the interval. The
constant depends on f only through the energy G of the rescaled conditional density. -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount
variable {f φ γ : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {S : Set ℝ} {u w q : ℝ}

theorem Piece.dominates (hP : Piece f u w q φ γ) (hf : SquareDensity f) {ν θ : ℝ}
    (hν : ν = n*q) (hν0 : 0 < ν) (hθ : 2 ≤ θ) {v : ℝ}
    {N : ℕ} {Y : Fin N → ℝ} (hS : SubSample X Y u w) (hNt : tally X (Ico u (u+w)) = N)
    (h : UnitBound φ γ ν θ ⌈θ⌉₊ N Y v) : Dominates f X (Ico u (u+w)) v := by
  rcases h with ⟨-, rfl⟩ | ⟨⟨h1, h2⟩, V, K, hV0, hK, hV, rfl⟩
  · rw [← hNt]; exact dominates_tally f X _
  have hw := hP.hw
  have hD := hP.dens
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h; rw [Nat.cast_zero, zero_mul] at hν; exact hν0.ne' hν
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hN' : (0:ℝ) < N := by linarith
  have hN : 0 < N := by exact_mod_cast hN'
  have hθ0 : 0 < θ := by linarith
  set m := ⌈θ⌉₊
  have hm1 : θ ≤ m := Nat.le_ceil θ
  have hm : 2 ≤ m := by exact_mod_cast hθ.trans hm1
  have hm0 : (0:ℝ) < m := by linarith
  set G := ∫ x in (0:ℝ)..1, γ x ^ 2
  set F := ∫ x in (0:ℝ)..1, φ x ^ 2
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hK0 : 0 ≤ K := (sq_nonneg _).trans (hK 0 0 le_rfl le_rfl zero_le_one)
  set a := 24*(N:ℝ)^(1/3:ℝ)
  have ha : 0 ≤ a := by positivity
  let τ := (N/n:ℝ)^2/(a*N*2*w+1)
  have hτ : 0 < τ := by positivity
  refine ⟨τ, hτ, fun B hB => ?_⟩
  have hR (l r : ℝ) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (hd : r-l ≤ 1/m) :
      N*sampleMass Y l r ≤ N*(2+G)/m + θ + K/θ := by
    have e1 : N*sampleMass Y l r = N*massErr φ Y l r + N*(prim φ r - prim φ l) := by
      rw [massErr]; ring
    have e2 : N*(prim φ r - prim φ l) ≤ N*(2+G)/m := by
      have h3 := (hD.prim_le hl hlr hr).trans (mul_le_mul_of_nonneg_left hd (by positivity))
      calc _ ≤ N*((2+G)*(1/m)) := by gcongr
        _ = _ := by ring
    have e3 : N*massErr φ Y l r ≤ θ + K/θ := by
      have h3 := hK l r hl hlr hr
      set z := N*massErr φ Y l r
      have h4 : z ≤ θ + z^2/θ := by
        have : θ + z^2/θ - z = ((z-θ)^2 + z*θ)/θ := by field_simp; ring
        rcases le_or_gt z 0 with h5 | h5
        · exact h5.trans (by positivity)
        · have : 0 ≤ ((z-θ)^2 + z*θ)/θ := by positivity
          linarith
      exact h4.trans (by gcongr)
    linarith
  have h3 := hP.local_count hS hn0 hN hf.integrable hf.sq hB hτ.le hm ha hK hR hV hV0
  refine h3.trans ?_
  have e4 : a*(N*(36/m^2*G + 6*m/N^2*(cellErr φ Y m + 2*K) + (6*(q-N/n)^2*F + 2*w*τ)/(N/n)^2)) =
      a*(36*N*G/m^2 + 6*m/N*(cellErr φ Y m + 2*K) + 6*(ν-N)^2/N*F) +
        a*N*2*w/(a*N*2*w+1) := by
    have h5 : a*N*2*w+1 ≠ 0 := by positivity
    rw [hν]; simp only [τ]; field_simp; ring
  have e5 : a*N*2*w/(a*N*2*w+1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  rw [e4]
  linarith

theorem piece_bound : ∃ C : ℝ, 0 < C ∧ ∀ (f φ γ : ℝ → ℝ) (u w q : ℝ), SquareDensity f →
    Piece f u w q φ γ → ∀ n : ℕ, ∃ U : (Fin n → ℝ) → ℝ, Integrable U (sampleLaw n (tailLaw f)) ∧
      (∫ X, U X ∂sampleLaw n (tailLaw f)) ≤
        C*(1+∫ x in (0:ℝ)..1, γ x ^ 2)*(1+(n*q)^(2/3:ℝ)) ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw f), Dominates f X (Ico u (u+w)) (U X) := by
  obtain ⟨C, hC, h⟩ := unit_stat
  refine ⟨3*C+16, by positivity, fun f φ γ u w q hf hP n => ?_⟩
  have := hf.prob
  have hq := hP.hq
  let G := ∫ x in (0:ℝ)..1, γ x ^ 2
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hr : (tailLaw f).real (Ico u (u+w)) = q := by
    rw [measureReal_def, hP.law_zone, ENNReal.toReal_ofReal hq.le]
  obtain ⟨m1, m2, m3, m4⟩ := tally_moments (n := n) (ν := tailLaw f) (measurableSet_Ico (a := u) (b := u+w))
  rw [hr] at m2 m3 m4
  have hν0 : 0 ≤ n*q := by positivity
  have hp : 0 ≤ (n*q)^(2/3:ℝ) := by positivity
  change ∃ U, _ ∧ _ ≤ (3*C+16)*(1+G)*(1+(n*q)^(2/3:ℝ)) ∧ _
  by_cases hν : 16 ≤ n*q
  swap
  · refine ⟨_, m1, ?_, ae_of_all _ fun X => dominates_tally f X _⟩
    rw [m2]
    have h1 : 16*1*1 ≤ (3*C+16)*(1+G)*(1+(n*q)^(2/3:ℝ)) := by gcongr <;> linarith
    linarith
  let θ := (n*q)^(1/3:ℝ)
  have hθ3 : n*q = θ^3 := by
    unfold θ; rw [← Real.rpow_natCast, ← Real.rpow_mul hν0]; norm_num
  have hθ2 : θ^2 = (n*q)^(2/3:ℝ) := by
    unfold θ; rw [← Real.rpow_natCast, ← Real.rpow_mul hν0]; norm_num
  have hθ0 : 0 ≤ θ := by positivity
  have hθ : 2 ≤ θ := by
    by_contra! h
    have : θ^3 < 2^3 := pow_lt_pow_left₀ h hθ0 (by norm_num)
    linarith
  choose v v1 v2 v3 using h φ γ hP.dens (n*q) θ hν hθ hθ3
  obtain ⟨i1, i2⟩ := hP.sub_integral (n := n) hf v1 v2
  refine ⟨_, i1, i2.trans ?_, ?_⟩
  · have hν' : 0 < n*q := by linarith
    rw [integral_const_mul, integral_add (integrable_const _) (m3.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, ← hθ2]
    have h1 : θ/(n*q)*(∫ X, ((tally X (Ico u (u+w)):ℝ) - n*q)^2 ∂sampleLaw n (tailLaw f)) ≤ 2*θ := by
      calc _ ≤ θ/(n*q)*(2*(n*q)) := by gcongr
        _ = _ := by rw [div_mul_eq_mul_div, div_eq_iff hν'.ne']; ring
    have h2 : 2*θ ≤ 2*θ^2 := by nlinarith
    have h3 : 0 ≤ C*(1+G) := by positivity
    have h4 : C*(1+G)*(θ^2 + θ/(n*q)*(∫ X, ((tally X (Ico u (u+w)):ℝ) - n*q)^2
        ∂sampleLaw n (tailLaw f))) ≤ C*(1+G)*(3*θ^2) := by
      refine mul_le_mul_of_nonneg_left ?_ h3; linarith
    refine h4.trans ?_
    have h5 : 0 ≤ (1+G)*θ^2 := by positivity
    have h6 : 0 ≤ (3*C+16)*(1+G) := by positivity
    linarith
  · filter_upwards [hP.sub_ae (n := n) hf v3] with X hX
    exact hP.dominates hf rfl (by linarith) hθ (sub_subSample X u hP.hw) rfl hX

end OracleCount
