module
public import GridCounts.StableVisitRealizedWindow
import Mathlib.Tactic

/-! # A single exceptional set for both anchor lengths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
There are at most (d t)² pairs of lengths. This factor is absorbed
by the exponential bound for each pair.
-/

open Real MeasureTheory Filter Finset
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_visit_length_union {ρ d q : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (hq : 0 < q) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), let t := (1/u)^((1:ℝ)/5)
      ∀ A : ℕ → ℕ → Path × Path → Prop,
        (∀ l r : ℕ, 1 ≤ l → 1 ≤ r → (l:ℝ) ≤ d*t → (r:ℝ) ≤ d*t →
          ∃ E : Set (Path × Path), lineLaw.real E ≤ exp (-(ρ*t)) ∧ ∀ p ∉ E, A l r p) →
        ∃ F : Set (Path × Path), lineLaw.real F ≤ q ∧ ∀ p ∉ F,
          ∀ l r : ℕ, 1 ≤ l → 1 ≤ r → (l:ℝ) ≤ d*t → (r:ℝ) ≤ d*t → A l r p := by
  have hn := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (stable_large_scale.const_mul_atTop hρ)).const_mul (d^2/ρ^2)
  rw [mul_zero] at hn
  filter_upwards [self_mem_nhdsWithin,hn.eventually (ge_mem_nhds hq)] with u hu hq' t A hA
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  let I := Icc 1 ⌊d*t⌋₊
  let F (i : ℕ × ℕ) := {p | ¬ A i.1 i.2 p}
  have hi (m : ℕ) : m ∈ I ↔ 1 ≤ m ∧ (m:ℝ) ≤ d*t := by
    rw [mem_Icc,Nat.le_floor_iff (by positivity)]
  refine ⟨⋃ i ∈ I ×ˢ I, F i,?_,?_⟩
  · have h (i) (h : i ∈ I ×ˢ I) : lineLaw.real (F i) ≤ exp (-(ρ*t)) := by
      obtain ⟨hl,hr⟩ := mem_product.mp h
      obtain ⟨hl,hl'⟩ := (hi _).mp hl
      obtain ⟨hr,hr'⟩ := (hi _).mp hr
      obtain ⟨E,he,hf⟩ := hA _ _ hl hr hl' hr'
      exact (measureReal_mono (show F i ⊆ E from fun p hp =>
        by_contra fun hn => hp (hf p hn))).trans he
    refine (measureReal_biUnion_finset_le (I ×ˢ I) F).trans ((sum_le_sum h).trans ?_)
    rw [sum_const,nsmul_eq_mul,card_product,← sq,Nat.cast_pow]
    have hc : (I.card:ℝ) ≤ d*t := by
      rw [show I.card = ⌊d*t⌋₊ by simp [I,Nat.card_Icc]]
      exact Nat.floor_le (by positivity)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2)
      (by positivity : 0 ≤ exp (-(ρ*t)))).trans ?_
    calc
      _ = d^2/ρ^2*((ρ*t)^2*exp (-(ρ*t))) := by field_simp
      _ ≤ q := hq'
  intro p hp l r hl hr hl' hr'
  have h : (l,r) ∈ I ×ˢ I := mem_product.mpr ⟨(hi l).mpr ⟨hl,hl'⟩,(hi r).mpr ⟨hr,hr'⟩⟩
  exact by_contra fun hn => hp (Set.mem_biUnion h hn)

end OracleCount.GridCone
