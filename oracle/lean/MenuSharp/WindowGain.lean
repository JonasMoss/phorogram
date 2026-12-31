module

public import MenuSharp.MildClose
import Mathlib.Tactic

/-! # The gain in one window

A window has a mild knot p of the reference and the highest coarse point τ. The far event does not hold
at τ. Then the knots of the menu partition K near p can be replaced by the point kτ. The gain is at least
2(κ - x)√δ μ - BJδ, for each μ ≤ T that the allowed points near kτ miss (`window_gain`). -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite SharpCount.Mesh

variable {k i p j M a N : ℕ} {f : ℕ → ℝ} {d e ρ Y : ℝ} {P K : Finset ℕ}

/-- What a mild knot needs near it: a small oscillation of the path, nearly the same curves, and no
long bin of K. -/
structure Calm (d : ℝ) (f : ℕ → ℝ) (k M : ℕ) (P K : Finset ℕ) (p H R : ℕ) (η η₁ Λ : ℝ) : Prop where
  osc : ∀ x y, k*p ≤ x + R → x ≤ y → y ≤ k*p + R → y ≤ x + 2*H →
    |SharpCount.Mesh.path d f x - SharpCount.Mesh.path d f y| ≤ η
  inc : ∑ c ∈ nearCells H R (k*M/H) (k*p), |cellSlope d (SharpCount.Mesh.path d f) K (c*H) H -
    cellSlope d (SharpCount.Mesh.path d f) (spread k P) (c*H) H| ≤ η₁
  bins : ∀ y, k*p ≤ y + R → y < k*p + R → wid d (lo K y) (hi K y) ≤ Λ

/-- The sizes of the constants for one window. -/
structure Sizes (d e ρ Y x η η₁ Λ w T A B s : ℝ) (k N H R z J₁ L n : ℕ) : Prop where
  hk : 0 < k
  hd : 0 < d
  hδ1 : k*d ≤ 1
  he : 0 < e
  he1 : e ≤ 1
  hρ : 0 < ρ
  hR : 4*(R*d) ≤ ρ
  hkH : k ≤ H
  hNH : k*N ≤ 2*H
  hHz : 2*H ≤ z
  hkz : 4*k ≤ z
  hzR : 8*z ≤ R
  hf : 2*(Y*(H*d)) ≤ η
  hu : 32*√(e*(k*d)) ≤ ρ*(z*d/2)
  hη : 17*η < ρ*(z*d/2)/6
  hη₁ : η₁ ≤ η
  hs : 2*η₁ < s*(H*d)
  hx : 0 ≤ x
  hx1 : x ≤ 2
  hsmall : 10*η + Y*(z*d) ≤ x/2*(R/2*d)
  hT : 0 ≤ T
  hA : 0 ≤ A
  hB : B = 2*(Y+1)^2 + 2*(Λ+2*(R*d))^2
  hAB : B*√(k*d) ≤ 2*(s-x)*A
  hxs : x ≤ s
  hJ : 1 ≤ J₁
  hL : k*d*(2*L+2) ≤ w
  hnL : n ≤ L
  hzn : 2*z + 4*k ≤ 2*k*n

/-- **The gain in one window.** -/
theorem window_gain {x η η₁ Λ w T A B s Kw : ℝ} {H R z J₁ L n τ : ℕ}
    (S : Sizes d e ρ Y x η η₁ Λ w T A B s k N H R z J₁ L n) (hKw : 0 ≤ Kw) (hM : 0 < M)
    (hP : P = chain (k*d) e ∅ M (groupSum k f)) (hK : Part K (k*M))
    (hm : Mild (k*d) ρ Y P a N (groupSum k f) i p j) (hC : Calm d f k M P K p H R η η₁ Λ)
    (hκ : s ≤ kink (k*d) (groupSum k f) i p j)
    (hU : Under (k*d) Kw w a N (groupSum k f)) (h1 : a ≤ τ) (h2 : τ < a + N)
    (htop : MeshExcess.psum (groupSum k f) τ - MeshExcess.psum (groupSum k f) a =
      high a N (groupSum k f)) (hLτ : 2*L ≤ τ)
    (hF : ¬ FarEv (3*Kw) (T+4*A) (2*Kw*√(k*d)+2*A) (2*Kw*√(k*d)) (2*k) L J₁ n (τ/2) (k*τ)
      (groupSum (2*k) f) (noise (2*k) f))
    (hpos : ∀ q ∈ K, q ≤ k*τ + k*(2*J₁+6) → k*τ ≤ q + k*(2*J₁+6) → fineX k f q ≤ fineX k f (k*τ)) :
    ∃ l r q D : ℕ, k*p ≤ l + R ∧ r ≤ k*p + R ∧
      Place d (Λ + 2*(R*d)) K (midp d K) (k*M) l (k*τ) r q D ∧
      ∀ μ : ℝ, μ ≤ T → (∀ q ∈ K, q ≤ k*τ + k*(2*J₁+6) → k*τ ≤ q + k*(2*J₁+6) →
        μ ≤ fineX k f (k*τ) - fineX k f q) →
        2*(kink (k*d) (groupSum k f) i p j - x)*√(k*d)*μ - B*((2*J₁+6:ℕ)*(k*d)) ≤
          twoBins d (SharpCount.Mesh.path d f) l r (Itp d (SharpCount.Mesh.path d f) K l)
              (Itp d (SharpCount.Mesh.path d f) K r) q -
            twoBins d (SharpCount.Mesh.path d f) l r (Itp d (SharpCount.Mesh.path d f) K l)
              (Itp d (SharpCount.Mesh.path d f) K r) (k*τ) - 2*D*d*(Λ + 2*(R*d))^2 := by
  have hk := S.hk
  have hd := S.hd
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < k*d := mul_pos hk0 hd
  have hsq := Real.sqrt_pos.2 hδ
  have hP' : Part P M := by rw [hP]; exact chain_part _ _ _ hM _
  have w1 := S.hNH
  have w2 := S.hHz
  have w3 := S.hkz
  have w4 := S.hzR
  have w5 := S.hzn
  have hH : 0 < H := hk.trans_le S.hkH
  have hRρ : R*d ≤ ρ := by
    have : 0 ≤ R*d := by positivity
    linarith [S.hR]
  obtain ⟨hc, -, -⟩ := mild_close hk hd hP' hK hm hH (by omega) hRρ S.hf S.hη₁ hC.osc hC.inc
  have hfar := mild_far hk hd S.he S.he1 S.hρ hM hP hm hc S.hR S.hkH S.hkz (by omega) S.hu S.hη
  obtain ⟨-, -, m1, m2, -⟩ := hm
  have eκ : MeshExcess.slope (groupSum k f) p j/√(k*d) - MeshExcess.slope (groupSum k f) i p/√(k*d) =
      kink (k*d) (groupSum k f) i p j := by rw [kink, sub_div]
  set κ := kink (k*d) (groupSum k f) i p j
  -- τ is close to p
  have t1 : k*p ≤ k*τ + k*N := by rw [← mul_add]; exact Nat.mul_le_mul_left k (by omega)
  have t2 : k*τ ≤ k*p + k*N := by rw [← mul_add]; exact Nat.mul_le_mul_left k (by omega)
  -- a knot that is not close to kτ is low
  have low (q D : ℕ) (h3 : k*τ = q + D ∨ q = k*τ + D) (h4 : k*(2*J₁+6) ≤ D) (h5 : D ≤ 2*z) :
      T + A*(D/k) < fineX k f (k*τ) - fineX k f q := by
    by_contra h6
    exact hF (far_window hk hδ S.hδ1 hKw S.hT S.hA hU h1 h2 htop S.hL hLτ S.hnL S.hJ h3 h4 (by omega)
      (not_lt.1 h6))
  have hosc : |SharpCount.Mesh.path d f (k*τ) - SharpCount.Mesh.path d f (k*p)| ≤ η := by
    rcases le_total (k*τ) (k*p) with h3 | h3
    · exact hC.osc _ _ (by omega) h3 (by omega) (by omega)
    · rw [abs_sub_comm]; exact hC.osc _ _ (by omega) h3 (by omega) (by omega)
  have hx' : 2*η₁ < (MeshExcess.slope (groupSum k f) p j/√(k*d) -
      MeshExcess.slope (groupSum k f) i p/√(k*d))*(H*d) := by
    rw [eκ]
    refine S.hs.trans_le ?_
    gcongr
  obtain ⟨l, r, q, D, g1, g2, g3, g4, g5, g6, g7⟩ := gain_at (t := k*τ) hc hd hK hx' S.hHz S.hzR hfar
    (by omega) (by omega) S.hx S.hx1 S.hsmall hC.bins (fun q hq h3 h4 => by
      rw [path_fineX hk, path_fineX hk]
      refine mul_le_mul_of_nonneg_left ?_ hsq.le
      by_cases h5 : q ≤ k*τ + k*(2*J₁+6) ∧ k*τ ≤ q + k*(2*J₁+6)
      · exact hpos q hq h5.1 h5.2
      · obtain ⟨D, h6⟩ : ∃ D, k*τ = q + D ∨ q = k*τ + D := by
          rcases le_total q (k*τ) with h7 | h7
          · exact ⟨k*τ-q, Or.inl (by omega)⟩
          · exact ⟨q-k*τ, Or.inr (by omega)⟩
        have h7 := low q D h6 (by omega) (by omega)
        have h8 : 0 ≤ T + A*(D/k) := by have := S.hT; have := S.hA; positivity
        linarith) hosc
  refine ⟨l, r, q, D, g1, g2, g3, fun μ hμT hμ => ?_⟩
  have hqD : k*τ = q + D ∨ q = k*τ + D := by
    rcases le_total q (k*τ) with h7 | h7
    · left
      have : (q:ℝ) ≤ (k*τ:ℕ) := by exact_mod_cast h7
      rw [abs_of_nonpos (by linarith)] at g6
      have : ((k*τ:ℕ):ℝ) = q + D := by linarith
      exact_mod_cast this
    · right
      have : ((k*τ:ℕ):ℝ) ≤ q := by exact_mod_cast h7
      rw [abs_of_nonneg (by linarith)] at g6
      have : (q:ℝ) = (k*τ:ℕ) + D := by linarith
      exact_mod_cast this
  rw [eκ, path_fineX hk d f (k*τ), path_fineX hk d f q, ← mul_sub] at g7
  have hB := S.hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hκx : 0 ≤ κ - x := by linarith [S.hxs]
  suffices h : 2*(κ-x)*√(k*d)*μ - B*((2*J₁+6:ℕ)*(k*d)) ≤
      2*(κ-x)*(√(k*d)*(fineX k f (k*τ) - fineX k f q)) - B*(D*d) by
    have e1 : B*(D*d) = 2*(Y+1)^2*(D*d) + 2*D*d*(Λ+2*(R*d))^2 := by rw [hB]; ring
    linarith
  rcases le_total D (k*(2*J₁+6)) with h3 | h3
  · have h4 := hμ q g3.mem (by omega) (by omega)
    have h5 : (D:ℝ)*d ≤ (2*J₁+6:ℕ)*(k*d) := by
      have : (D:ℝ) ≤ (k*(2*J₁+6):ℕ) := by exact_mod_cast h3
      calc (D:ℝ)*d ≤ (k*(2*J₁+6):ℕ)*d := by gcongr
        _ = _ := by push_cast; ring
    have h6 := mul_le_mul_of_nonneg_left h5 hB0
    have h7 : 2*(κ-x)*√(k*d)*μ ≤ 2*(κ-x)*√(k*d)*(fineX k f (k*τ) - fineX k f q) := by gcongr
    linarith
  · have h4 := low q D hqD h3 (by omega)
    have h5 : 2*(κ-x)*√(k*d)*(T + A*(D/k)) ≤ 2*(κ-x)*√(k*d)*(fineX k f (k*τ) - fineX k f q) := by
      gcongr
    have h6 : 2*(κ-x)*√(k*d)*μ ≤ 2*(κ-x)*√(k*d)*T := by gcongr
    have h7 : B*(D*d) ≤ 2*(κ-x)*√(k*d)*(A*(D/k)) := by
      have h8 : B*√(k*d) ≤ 2*(κ-x)*A := S.hAB.trans (by have := S.hA; gcongr)
      have h9 : √(k*d)*√(k*d) = k*d := Real.mul_self_sqrt hδ.le
      calc B*(D*d) = B*√(k*d)*(√(k*d)*(D/k)) := by
            rw [show B*√(k*d)*(√(k*d)*(D/k)) = B*(√(k*d)*√(k*d))*(D/k) by ring, h9]; field_simp
        _ ≤ 2*(κ-x)*A*(√(k*d)*(D/k)) := by gcongr
        _ = _ := by ring
    have h8 : 0 ≤ B*((2*J₁+6:ℕ)*(k*d)) := by positivity
    linarith [mul_add (2*(κ-x)*√(k*d)) T (A*(D/k))]

end OracleCount.MenuSharp
