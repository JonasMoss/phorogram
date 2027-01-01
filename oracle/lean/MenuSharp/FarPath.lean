module

public import MenuSharp.FarEvent
import Mathlib.Tactic

/-! # From a path under a wedge to the far event

t is a high place in the cell e of the walk P = `psum G`. If P stays under a wedge at t, and the path
comes close to the height of t at a place q that is more than J₁ cells away, then `FarEv` holds. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

variable {h e t L J₁ n q i : ℕ} {G ν : ℕ → ℝ} {y₀ a A μ : ℝ}

/-- The path in the cell of x. -/
theorem lin_cell {h : ℕ} (hh : 0 < h) (p : ℕ → ℝ) (x : ℕ) :
    lin h p x ≤ max (p (x/h)) (p (x/h+1)) := by
  obtain ⟨h1, h2⟩ := part_mem hh x
  have h3 := le_max_left (p (x/h)) (p (x/h+1))
  have h4 := le_max_right (p (x/h)) (p (x/h+1))
  unfold lin
  nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h2), mul_le_mul_of_nonneg_left h4 h1]

theorem rise_ends (hh : 0 < h) (ht : t/h = e) :
    |lin h (MeshExcess.psum G) t + ν t - MeshExcess.psum G e| ≤ rise y₀ e t G ν - y₀ ∧
    |lin h (MeshExcess.psum G) t + ν t - MeshExcess.psum G (e+1)| ≤ rise y₀ e t G ν - y₀ := by
  obtain ⟨h1, h2⟩ := part_mem hh t
  have h3 : MeshExcess.psum G (e+1) = MeshExcess.psum G e + G e := Finset.sum_range_succ _ _
  rw [lin, ht, h3, rise]
  generalize ((t%h : ℕ):ℝ)/h = θ at *
  have e1 : (1-θ)*MeshExcess.psum G e + θ*(MeshExcess.psum G e + G e) + ν t - MeshExcess.psum G e =
      θ*G e + ν t := by ring
  have e2 : (1-θ)*MeshExcess.psum G e + θ*(MeshExcess.psum G e + G e) + ν t -
      (MeshExcess.psum G e + G e) = -((1-θ)*G e) + ν t := by ring
  have k1 : |θ*G e| ≤ |G e| := by
    rw [abs_mul, abs_of_nonneg h1]; exact mul_le_of_le_one_left (abs_nonneg _) h2
  have k2 : |-((1-θ)*G e)| ≤ |G e| := by
    rw [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 h2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  rw [e1, e2]
  exact ⟨(abs_add_le _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩

theorem psum_fwd (e : ℕ) (G : ℕ → ℝ) (j : ℕ) :
    MeshExcess.psum (fwd e G) j = MeshExcess.psum G (e+1) - MeshExcess.psum G (e+1+j) := by
  have h1 : MeshExcess.psum G (e+1+j) = MeshExcess.psum G (e+1) + ∑ l ∈ Finset.range j, G (e+1+l) :=
    Finset.sum_range_add _ _ _
  rw [h1, MeshExcess.psum]
  simp only [fwd, Finset.sum_neg_distrib]; ring

/-- One of two neighbours of the walk is low. -/
theorem low_step {s : ℕ → ℝ} {y r E V X : ℝ} (hi : J₁+1 ≤ i) (hJ : 1 ≤ J₁) (hin : i ≤ n)
    (hA : 0 ≤ A) (hs : s ∈ Up μ y L) (hr : r ≤ (i:ℝ)^(3/8:ℝ))
    (hV : V - (X + r) ≤ a + A*i) (hE : E - V ≤ y)
    (hX : X ≤ max (E - MeshExcess.psum s i) (E - MeshExcess.psum s (i-1))) :
    s ∈ Back μ y (a+A) (μ+A) L J₁ n := by
  rcases le_max_iff.1 hX with h1 | h1
  · refine ⟨hs, i, by omega, hin, ?_⟩
    have h2 : 0 ≤ (i:ℝ)^(3/8:ℝ) := by positivity
    rw [PhiFinite.drift]; linarith [add_mul μ A (i:ℝ)]
  · refine ⟨hs, i-1, by omega, by omega, ?_⟩
    have h3 : ((i-1:ℕ):ℝ) = i - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h4 : (i:ℝ)^(3/8:ℝ) ≤ 2*((i-1:ℕ):ℝ)^(3/8:ℝ) := by
      calc (i:ℝ)^(3/8:ℝ) ≤ (2*((i-1:ℕ):ℝ))^(3/8:ℝ) := by
            refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
            exact_mod_cast (by omega : i ≤ 2*(i-1))
        _ = (2:ℝ)^(3/8:ℝ) * ((i-1:ℕ):ℝ)^(3/8:ℝ) := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
        _ ≤ _ := by
            gcongr
            calc (2:ℝ)^(3/8:ℝ) ≤ (2:ℝ)^(1:ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    rw [PhiFinite.drift, add_mul μ A, h3] at *
    linarith

/-- **The far event.** -/
theorem far_of_wedge (hh : 0 < h) (ht : t/h = e) (hy : 0 ≤ y₀) (hA : 0 ≤ A)
    (hLe : L ≤ e) (hJ : 1 ≤ J₁) (hne : n ≤ e)
    (uL : ∀ j, 1 ≤ j → j ≤ L → MeshExcess.psum G (e-j) - (lin h (MeshExcess.psum G) t + ν t) ≤ y₀ + μ*j)
    (uR : ∀ j, 1 ≤ j → j ≤ L →
      MeshExcess.psum G (e+1+j) - (lin h (MeshExcess.psum G) t + ν t) ≤ y₀ + μ*j)
    (hq : e = q/h + i ∨ q/h = e + i) (hi : J₁+1 ≤ i) (hin : i ≤ n)
    (hV : lin h (MeshExcess.psum G) t + ν t - (lin h (MeshExcess.psum G) q + ν q) ≤ a + A*i) :
    FarEv y₀ (a+A) (μ+A) μ h L J₁ n e t G ν := by
  obtain ⟨r1, r2⟩ := rise_ends (y₀ := y₀) (G := G) (ν := ν) hh ht
  rw [abs_le] at r1 r2
  set y := rise y₀ e t G ν
  set V := lin h (MeshExcess.psum G) t + ν t
  have hb : back e G ∈ Up μ y L := mem_Up.2 fun j h1 h2 => by
    have := uL j h1 h2
    rw [PhiFinite.drift, psum_back (by omega)]; linarith [r1.1, r1.2]
  have hf : fwd e G ∈ Up μ y L := mem_Up.2 fun j h1 h2 => by
    have := uR j h1 h2
    rw [PhiFinite.drift, psum_fwd]; linarith [r2.1, r2.2]
  refine ⟨hb, hf, ?_⟩
  by_cases hB : BadNoise h e J₁ n ν
  · exact Or.inr (Or.inr hB)
  have hν : ν q ≤ (i:ℝ)^(3/8:ℝ) := by
    by_contra h1
    refine hB ⟨i, Finset.mem_Icc.2 ⟨by omega, hin⟩, q%h, Finset.mem_range.2 (Nat.mod_lt _ hh), ?_⟩
    have h2 := Nat.div_add_mod q h
    rcases hq with h3 | h3
    · left; rw [show e-i = q/h by omega, h2]; exact not_le.1 h1
    · right; rw [← h3, h2]; exact not_le.1 h1
  have hX := lin_cell hh (MeshExcess.psum G) q
  rcases hq with h3 | h3
  · left
    refine low_step (E := MeshExcess.psum G e) hi hJ hin hA hb hν hV (by linarith [r1.1, hy]) ?_
    rw [psum_back (by omega), psum_back (by omega), show e-i = q/h by omega,
      show e-(i-1) = q/h+1 by omega]
    simpa using hX
  · right; left
    refine low_step (E := MeshExcess.psum G (e+1)) hi hJ hin hA hf hν hV (by linarith [r2.1, hy]) ?_
    rw [psum_fwd, psum_fwd, show e+1+i = q/h+1 by omega, show e+1+(i-1) = q/h by omega, max_comm]
    simpa using hX

end OracleCount.MenuSharp
