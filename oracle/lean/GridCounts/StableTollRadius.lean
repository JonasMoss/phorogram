module
public import GridCounts.StableTollMass
import Mathlib.Tactic

/-! # Enlarge a high increment at its own scale

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A bound on terminal savings supplies room at both ends. No mesh
or logarithmic factor enters the stopping rule.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {G : ℕ → ℝ} {j K i a b d m n : ℕ} {C : ℝ}
variable {S : Set ℝ} {l r v H D e : ℝ} {x : ℕ → ℝ} {W : ℝ → ℝ}

/-- High average gain on the central interval and a bound on
the average on every strictly larger concentric interval. -/
def tollRadius (G : ℕ → ℝ) (j K s p : ℕ) (C : ℝ) : Prop :=
  K ≤ p ∧ 2*p ≤ s ∧ s+2*p ≤ j ∧
  C*p < G (s+p) - G (s-p) ∧
  ∀ n > p, G (min (s+n) j) - G (s-n) ≤ C*n

theorem tollHeavy.radius (hm : ∀ a b, a ≤ b → b ≤ j → G a ≤ G b)
    (h₀ : 0 ≤ G 0) (hK : 0 < K) (hC : 0 < C)
    (ha : a+d ≤ j) (hg : 8*G j ≤ C*d)
    (hi : i ∈ tollHeavy G j K d a C) :
    ∃ p, tollRadius G j K (tollBlock j K i) p C := by
  obtain ⟨hi,h₁,h₂,h₃⟩ := mem_filter.mp hi
  let s := tollBlock j K i
  have hs : s ≤ j := min_le_right ..
  have he : tollBlock j K (i+1) = min (s+K) j := by
    unfold s tollBlock
    rw [min_eq_left (tollBlock.start hi hK),Nat.succ_mul (i+1)]
  rw [he] at h₁
  unfold tollRise at h₃
  rw [he] at h₃
  change s < a at h₂
  let P (p : ℕ) := C*p < G (min (s+p) j) - G (s-p)
  have hp (p : ℕ) (h : P p) : 8*p < d := by
    have hnonneg := h₀.trans (hm 0 (s-p) (by omega) (by omega))
    have hle : C*p < G j := h.trans_le
      ((sub_le_self _ hnonneg).trans (hm _ _ (min_le_right ..) le_rfl))
    have hb : C*(8*(p:ℝ)) < C*d := by linarith only [hg,hle]
    exact_mod_cast (lt_of_mul_lt_mul_left hb hC.le)
  have hpK : P K := h₃.trans_le (sub_le_sub le_rfl (hm _ _ (Nat.sub_le s K) hs))
  let I := (range d).filter P
  have hki : K ∈ I := mem_filter.mpr ⟨mem_range.mpr (by have := hp K hpK; omega),hpK⟩
  let p := I.max' ⟨K,hki⟩
  have hpk : K ≤ p := le_max' _ _ hki
  have hpi : P p := (mem_filter.mp (max'_mem I ⟨K,hki⟩)).2
  have hpd := hp p hpi
  refine ⟨p,?_⟩
  change tollRadius G j K s p C
  refine ⟨hpk,by omega,by omega,?_,?_⟩
  · unfold P at hpi
    rwa [min_eq_left (show s+p ≤ j by omega)] at hpi
  intro n hn
  by_contra! hh
  have hx := hp n hh
  have hn' : n ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩
  exact hn.not_ge (le_max' _ _ hn')

end OracleCount.GridCone
