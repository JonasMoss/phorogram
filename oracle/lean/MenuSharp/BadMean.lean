module

public import MenuSharp.ErrMean
import Mathlib.Tactic

/-! # The mean number of windows with a bad knot -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (best tot cst lo hi wid cellSlope tot_cst Slp)

/-- The oscillation of the path on the block c of 4H cells. -/
def blockOsc (d : ℝ) (H c : ℕ) (f : ℕ → ℝ) : ℝ := 2*√d*osc (4*H) (stepsFrom (2*H*c) f)

theorem blockOsc_nonneg (d : ℝ) (H c : ℕ) (f : ℕ → ℝ) : 0 ≤ blockOsc d H c f := by
  have := osc_nonneg (4*H) (stepsFrom (2*H*c) f)
  unfold blockOsc; positivity

theorem path_steps (d : ℝ) (f : ℕ → ℝ) (a x : ℕ) : SharpCount.Mesh.path d f (a+x) =
    SharpCount.Mesh.path d f a + √d*MeshExcess.psum (stepsFrom a f) x := by
  rw [steps_psum]
  have (y : ℕ) : SharpCount.Mesh.path d f y = √d*MeshExcess.psum f y := rfl
  rw [this, this]; ring

theorem blockOsc_bound (d : ℝ) (H : ℕ) (f : ℕ → ℝ) (c x y : ℕ) (h1 : 2*H*c ≤ x) (h2 : x ≤ y)
    (h3 : y ≤ 2*H*c + 4*H) :
    |SharpCount.Mesh.path d f x - SharpCount.Mesh.path d f y| ≤ blockOsc d H c f := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (h1.trans h2)
  rw [path_steps, path_steps, blockOsc]
  set s := stepsFrom (2*H*c) f
  have a1 : |MeshExcess.psum s i| ≤ osc (4*H) s := abs_le_osc (by omega)
  have a2 : |MeshExcess.psum s j| ≤ osc (4*H) s := abs_le_osc (by omega)
  have hd := Real.sqrt_nonneg d
  have e : SharpCount.Mesh.path d f (2*H*c) + √d*MeshExcess.psum s i -
      (SharpCount.Mesh.path d f (2*H*c) + √d*MeshExcess.psum s j) =
      √d*(MeshExcess.psum s i - MeshExcess.psum s j) := by ring
  rw [e, abs_mul, abs_of_nonneg hd]
  have := (abs_sub (MeshExcess.psum s i) (MeshExcess.psum s j)).trans (add_le_add a1 a2)
  nlinarith

theorem blockOsc_mean : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℝ) (H c : ℕ), 0 < d → 0 < H →
    Integrable (fun f => blockOsc d H c f^4) gaussLaw ∧
      ∫ f, blockOsc d H c f^4 ∂gaussLaw ≤ C*(H*d)^2 := by
  obtain ⟨C, hC, h⟩ := osc_four
  refine ⟨256*C, by positivity, fun d H c hd hH => ?_⟩
  obtain ⟨h1, h2⟩ := h (4*H) (by omega)
  have ms := steps_measurable (2*H*c)
  rw [← steps_law (2*H*c)] at h1 h2
  have h3 := h1.comp_measurable ms
  rw [integral_map ms.aemeasurable h1.aestronglyMeasurable] at h2
  have e (f : ℕ → ℝ) : blockOsc d H c f^4 = 16*d^2*(osc (4*H) (stepsFrom (2*H*c) f))^4 := by
    have : √d^4 = d^2 := by rw [show √d^4 = (√d^2)^2 by ring, Real.sq_sqrt hd.le]
    rw [blockOsc, mul_pow, mul_pow, this]; norm_num
  simp only [e]
  refine ⟨h3.const_mul _, ?_⟩
  rw [integral_const_mul]
  calc _ ≤ 16*d^2*(C*((4*H:ℕ):ℝ)^2) := by gcongr
    _ = _ := by push_cast; ring

/-- **The mean number of windows with a bad knot.** -/
theorem bad_mean : ∃ C : ℝ, 0 < C ∧ ∀ {d η η₁ Λ ϑ A : ℝ} {R H m : ℕ} {X V : (ℕ → ℝ) → ℝ}, 0 < d →
    0 < R → 0 < H → 0 < η → 0 < η₁ → 0 < Λ → H*d ≤ 1 → 1 ≤ d*m → Integrable X gaussLaw → Integrable V gaussLaw →
    (∀ f, 0 ≤ X f) → (∀ f, 0 ≤ V f) → ∫ f, X f ∂gaussLaw ≤ ϑ*(d*m) → ∫ f, V f ∂gaussLaw ≤ A*(d*m) →
    ∫⁻ f, ENNReal.ofReal (H*d/η₁*X f + 12/(R*d*Λ^2)*V f +
        1/η^4*∑ c ∈ Finset.range (m/(2*H)+1), blockOsc d H c f^4) ∂gaussLaw ≤
      ENNReal.ofReal ((H*d/η₁*ϑ + 12/(R*d*Λ^2)*A + C*(H*d)/η^4)*(d*m)) := by
  obtain ⟨C, hC, h⟩ := blockOsc_mean
  refine ⟨2*C, by positivity, fun {d η η₁ Λ ϑ A R H m X V} hd hR hH hη hη₁ hΛ hH1 hl iX iV pX pV hX hV => ?_⟩
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hRr : (0:ℝ) < R := by exact_mod_cast hR
  have i3 : Integrable (fun f => ∑ c ∈ Finset.range (m/(2*H)+1), blockOsc d H c f^4) gaussLaw :=
    integrable_finsetSum _ fun c _ => (h d H c hd hH).1
  have i12 : Integrable (fun f => H*d/η₁*X f + 12/(R*d*Λ^2)*V f) gaussLaw :=
    (iX.const_mul _).add (iV.const_mul _)
  have i123 : Integrable (fun f => H*d/η₁*X f + 12/(R*d*Λ^2)*V f +
      1/η^4*∑ c ∈ Finset.range (m/(2*H)+1), blockOsc d H c f^4) gaussLaw := i12.add (i3.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal i123 (ae_of_all _ fun f => ?_)]
  swap
  · have h1 := pX f; have h2 := pV f
    have h3 : 0 ≤ ∑ c ∈ Finset.range (m/(2*H)+1), blockOsc d H c f^4 :=
      Finset.sum_nonneg fun c _ => by have := blockOsc_nonneg d H c f; positivity
    simp only [Pi.zero_apply]; positivity
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∫ f, (H*d/η₁*X f + 12/(R*d*Λ^2)*V f +
      1/η^4*∑ c ∈ Finset.range (m/(2*H)+1), blockOsc d H c f^4) ∂gaussLaw =
      H*d/η₁*∫ f, X f ∂gaussLaw + 12/(R*d*Λ^2)*∫ f, V f ∂gaussLaw +
        1/η^4*∑ c ∈ Finset.range (m/(2*H)+1), ∫ f, blockOsc d H c f^4 ∂gaussLaw := by
    rw [integral_add i12 (i3.const_mul _), integral_add (iX.const_mul _) (iV.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun c _ => (h d H c hd hH).1]
  rw [e]
  have h4 : ∑ c ∈ Finset.range (m/(2*H)+1), ∫ f, blockOsc d H c f^4 ∂gaussLaw ≤ 2*C*(H*d)*(d*m) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun c _ => (h d H c hd hH).2).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have h5 : ((m/(2*H) : ℕ):ℝ)*(2*H) ≤ m := by exact_mod_cast Nat.div_mul_le_self m (2*H)
    have h6 : ((m/(2*H)+1:ℕ):ℝ)*(H*d) ≤ 2*(d*m) := by
      push_cast
      nlinarith
    calc _ = ((m/(2*H)+1:ℕ):ℝ)*(H*d)*(C*(H*d)) := by ring
      _ ≤ 2*(d*m)*(C*(H*d)) := by gcongr
      _ = _ := by ring
  calc _ ≤ H*d/η₁*(ϑ*(d*m)) + 12/(R*d*Λ^2)*(A*(d*m)) + 1/η^4*(2*C*(H*d)*(d*m)) := by gcongr
    _ = _ := by ring

end OracleCount.MenuSharp
