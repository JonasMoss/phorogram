module

public import MenuSharp.ShiftReal
public import MenuSharp.BadMean
public import MenuSharp.Constants
public import PhiFinite.MatchMain
import Mathlib.Tactic

/-! # The small terms, in real numbers

`err_real` bounds the mean of the small terms by the length, for a partition K of the menu that has
nearly the slopes of the reference. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (best tot cst)

/-- The conclusion of `bad_mean`. -/
def BadMean (C : ℝ) : Prop := ∀ {d η η₁ Λ ϑ A : ℝ} {R H m : ℕ} {X V : (ℕ → ℝ) → ℝ}, 0 < d →
    0 < R → 0 < H → 0 < η → 0 < η₁ → 0 < Λ → H*d ≤ 1 → 1 ≤ d*m → Integrable X gaussLaw →
    Integrable V gaussLaw → (∀ f, 0 ≤ X f) → (∀ f, 0 ≤ V f) → ∫ f, X f ∂gaussLaw ≤ ϑ*(d*m) →
    ∫ f, V f ∂gaussLaw ≤ A*(d*m) →
    ∫⁻ f, ENNReal.ofReal (H*d/η₁*X f + 12/(R*d*Λ^2)*V f +
        1/η^4*∑ c ∈ Finset.range (m/(2*H)+1), blockOsc d H c f^4) ∂gaussLaw ≤
      ENNReal.ofReal ((H*d/η₁*ϑ + 12/(R*d*Λ^2)*A + C*(H*d)/η^4)*(d*m))

variable {d e ρ s s' U Y h x' η η₁ Λ w T A Λ' Kw C A' ϑ ε y₁ y₂ : ℝ} {k N M m H R z J₁ L n : ℕ}

theorem cellDiff_nonneg {d : ℝ} (hd : 0 < d) (W : ℕ → ℝ) (K K' : Finset ℕ) (H J : ℕ) :
    0 ≤ cellDiff d W K K' H J := Finset.sum_nonneg fun _ _ => by positivity

theorem err_real {K : (ℕ → ℝ) → Finset ℕ} (hC : BadMean C)
    (S : SizesGood d e ρ Y x' η η₁ Λ w T s' Kw C A' ϑ ε k N H J₁ R z L n A Λ') (hη : 0 < η)
    (hη₁ : 0 < η₁) (hΛ : 0 < Λ) (hH1 : H*d ≤ 1) (hM : M = N*m) (hN : 0 < N) (hU : 0 ≤ U)
    (hε : 0 ≤ ε) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) {l : ℝ} (hl : l = k*d*M) (hl1 : 1 ≤ l)
    (hKp : ∀ f, Part (K f) (k*M))
    (hKi : Integrable (fun f => tot (cst d (SharpCount.Mesh.path d f)) (K f) 0 (k*M)) gaussLaw)
    (hKA : ∫ f, tot (cst d (SharpCount.Mesh.path d f)) (K f) 0 (k*M) ∂gaussLaw ≤ A'*l)
    (hci : Integrable (fun f => cellDiff d (SharpCount.Mesh.path d f) (K f) (fine d e k ∅ M f) H
      (k*M/H)) gaussLaw)
    (hcm : ∫ f, cellDiff d (SharpCount.Mesh.path d f) (K f) (fine d e k ∅ M f) H (k*M/H) ∂gaussLaw ≤
      ϑ*l)
    (h1 : ∀ c < m, ∫⁻ g, nearVol (k*d) e ρ s U Y h ∅ N M c g ∂gaussLaw ≤ ENNReal.ofReal (y₁*(N*(k*d))))
    (h2 : ∫⁻ g, ∑ c ∈ Finset.range m, missVol (k*d) e ρ s U Y h N M c g ∂gaussLaw ≤
      ENNReal.ofReal (y₂*l))
    (h3 : ∀ c < m, gaussLaw.real {g | ¬ Quiet (k*d) Y (c*N) g} ≤ (k*d)^4) (hq : (k*d)^3 ≤ ε) :
    ∫⁻ f, ∑ y ∈ Finset.range m ×ˢ (Finset.univ : Finset Bool),
        winErr d e ρ s U Y h η η₁ Λ T A Kw k N M H R J₁ L n (K f) y.1 (sgn y.2 f) ∂gaussLaw ≤
      ENNReal.ofReal ((2*T*(y₁+y₂) + 5*T*U*ε)*l) := by
  classical
  have Z := S.sizes
  have hd := Z.hd
  have hk0 : (0:ℝ) < k := by exact_mod_cast Z.hk
  have hT := Z.hT
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hδ : 0 < k*d := mul_pos hk0 hd
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [hl, h0, Nat.cast_zero, mul_zero] at hl1; linarith
    · exact h0
  have hH : 0 < H := Z.hk.trans_le Z.hkH
  have elM : l = m*(N*(k*d)) := by rw [hl, hM]; push_cast; ring
  have ekM : d*((k*M:ℕ):ℝ) = l := by rw [hl]; push_cast; ring
  have t0 (f : ℕ → ℝ) := SharpCount.Mesh.tot_cst_nonneg (W := SharpCount.Mesh.path d f) hd (K f) 0 (k*M)
  let bad (f : ℕ → ℝ) : ℝ := H*d/η₁*cellDiff d (SharpCount.Mesh.path d f) (K f) (fine d e k ∅ M f) H
      (k*M/H) + 12/(R*d*Λ^2)*tot (cst d (SharpCount.Mesh.path d f)) (K f) 0 (k*M) +
      1/η^4*∑ c ∈ Finset.range (k*M/(2*H)+1), blockOsc d H c f^4
  have hbad : ∫⁻ f, ENNReal.ofReal (bad f) ∂gaussLaw ≤ ENNReal.ofReal (ε*l) := by
    refine (hC (ϑ := ϑ) (A := A') hd S.R_pos hH hη hη₁ hΛ hH1 (by rw [ekM]; exact hl1) hci hKi
      (fun f => cellDiff_nonneg hd _ _ _ _ _) t0 (by rw [ekM]; exact hcm)
      (by rw [ekM]; exact hKA)).trans ?_
    rw [ekM]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right S.bad (by linarith))
  have hfar (c : ℕ) := badFar_mean (N := N) (d := d) (T := T) (A := A) (Kw := Kw) (J₁ := J₁) (L := L)
    (n := n) (k := k) S.far c
  have key := err_mean (s := s) (U := U) (h := h) (T := T) (A := A) (Kw := Kw) (J₁ := J₁) (L := L) (n := n)
    (y₃ := ENNReal.ofReal ((k*d)^4)) (bad := fun f => ENNReal.ofReal (bad f)) Z.hk hd Z.he h1 h2 (fun c hc => by
      rw [← ofReal_measureReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal (h3 c hc))
    (fun c _ => hfar c) (H := H) (R := R) (η := η) (η₁ := η₁) (Λ := Λ) (K := K) (fun f => by
      have h5 := bad_count (e := e) (Y := Y) (N := N) (m := m) (f := f) hM0 hd Z.hR hH
        (by have := Z.hHz; have := Z.hzR; omega) S.long hη hη₁ (hKp f) (blockOsc_nonneg d H · f)
        (blockOsc_bound d H f)
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal h5)
  refine key.trans ?_
  have hl0 : 0 ≤ l := by linarith
  have em : (m:ℝ≥0∞) = ENNReal.ofReal m := (ENNReal.ofReal_natCast m).symm
  have eN : (N:ℝ≥0∞) = ENNReal.ofReal N := (ENNReal.ofReal_natCast N).symm
  have e2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have g1 : ENNReal.ofReal T*(2*(m*ENNReal.ofReal (y₁*(N*(k*d))) + ENNReal.ofReal (y₂*l))) =
      ENNReal.ofReal (2*T*(y₁+y₂)*l) := by
    rw [em, e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hT, elM]
    congr 1; ring
  have g2 : (2:ℝ≥0∞)*(m*(ENNReal.ofReal ((k*d)^4) + N*ENNReal.ofReal (ε*(k*d)))) ≤
      ENNReal.ofReal (4*ε*l) := by
    rw [em, eN, e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 : (k*d)^4 ≤ ε*(N*(k*d)) := by
      calc (k*d)^4 = (k*d)^3*(k*d) := by ring
        _ ≤ ε*(k*d) := by gcongr
        _ ≤ ε*(N*(k*d)) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ.le hN1) hε
    calc 2*((m:ℝ)*((k*d)^4 + N*(ε*(k*d)))) ≤ 2*(m*(ε*(N*(k*d)) + N*(ε*(k*d)))) := by gcongr
      _ = _ := by rw [elM]; ring
  rw [g1]
  refine (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add g2 hbad))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hT,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end OracleCount.MenuSharp
