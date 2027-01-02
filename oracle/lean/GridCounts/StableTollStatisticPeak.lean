module
public import GridCounts.StableTollStatistic
import Mathlib.Tactic

/-! # A uniform second difference bound at every maximizing endpoint

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The number of terminal repeats is proportional to the tolerance times t.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u h t A B ε q R η : ℝ} {k j N K i b m : ℕ} {p : Path × Path}
    {x y : ℕ → ℝ}

theorem tollStatistic.peak {w : ℝ} (hu : 0 < u) (hh : 0 < h)
    (hA : 0 < A) (ht : t = (1/u)^((1:ℝ)/5))
    (hf : uniqueFirst (latticeSites 0 u) (fee (linePath p) id 0))
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j)
    (hw : w = -linePrice u (h/2) ∨ w = linePrice u (h/2))
    (hp : tollPeak (tollGain (latticeSites 0 u) 0 x (fee (linePath p) id w)) j
      (A*linePrice u (h/2)/8) i b)
    (hk : 0 < K) (hK : (K:ℝ)*A ≤ 2*ε*t) (hN : j+K ≤ N) (hη : 4*η*((N:ℝ)+1) ≤ ε*K)
    (hd : tollStatistic k u N h p - tollStatistic k u N (h/2) p ≤ η*(((N:ℝ)+1)*u)) :
    tollBend (latticeSites 0 u) (linePath p) x w b ≤ ε*(h/2)*u := by
  let v := linePrice u (h/2)
  let G := tollPrefixSum (latticeSites 0 u) (linePath p) x j N
  have hs := sampleSites_finite 0 0 (u*k) hu
  have hv : 0 < v := by unfold v linePrice; positivity
  have h₁ : G v + G (-v) ≤ h*(η*(((N:ℝ)+1)*u)) :=
    (tollStatistic.diff hh hf hx ox N).trans_le (mul_le_mul_of_nonneg_left hd hh.le)
  have h₂ : G w ≤ G v + G (-v) := by
    rcases hw with he|he
    · rw [he]
      exact le_add_of_nonneg_left (hx.toll_bend_sum hs ox _ _)
    · rw [he]
      exact le_add_of_nonneg_right (hx.toll_bend_sum hs ox _ _)
  refine hp.bend_sum hx hs ox (mul_pos hA hv) ?_ hN ?_ hk
  · have he : t*v = h/2*u := by
      unfold v linePrice
      rw [mul_left_comm,(jump_units hu ht).2.1]
    change (K:ℝ)*(A*v) ≤ _
    linarith only [mul_le_mul_of_nonneg_right hK hv.le,congrArg (ε * ·) he]
  · exact (h₂.trans h₁).trans (by
      linarith only [mul_le_mul_of_nonneg_right hη (by positivity : 0 ≤ h*u)])

theorem tollStatistic.lengths (hB : 0 < B) (hA : 0 < A) (hε : 0 < ε) (ht : A/ε ≤ t) :
    let K := ⌈ε*t/A⌉₊
    let N := ⌈B*t⌉₊ + K
    let η := ε/(4*(B*A/ε+3))
    0 < K ∧ (K:ℝ)*A ≤ 2*ε*t ∧ 4*η*((N:ℝ)+1) ≤ ε*K := by
  intro K N η
  have ht' := lt_of_lt_of_le (by positivity) ht
  have hk : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have h₀ : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have h₁ : ε*t ≤ K*A := (div_le_iff₀ hA).mp (Nat.le_ceil _)
  have h₂ := (div_le_iff₀' hε).mp ht
  have h₃ : (K:ℝ) < ε*t/A+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨hk,?_,?_⟩
  · have h₄ := mul_lt_mul_of_pos_right h₃ hA
    rw [add_mul,div_mul_cancel₀ _ hA.ne'] at h₄
    linarith only [h₂,h₄]
  have h₄ : (N:ℝ)+1 ≤ (B*A/ε+3)*K := by
    unfold N
    rw [Nat.cast_add]
    have h₅ : B*t ≤ B*A/ε*K := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hε]
      linarith only [mul_le_mul_of_nonneg_left h₁ hB.le]
    linarith only [h₀,h₅,Nat.ceil_lt_add_one (by positivity : 0 ≤ B*t)]
  have hη : 0 < η := by unfold η; positivity
  exact (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 4*η)).trans_eq (by
    unfold η; field_simp)

end OracleCount.GridCone
