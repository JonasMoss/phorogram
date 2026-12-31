module
public import GridCounts.StableVisitShare
public import GridCounts.StableVisitLoadPack
import Mathlib.Tactic

/-! # Starts in blocks with large combined load

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
On a block of bounded microscopic width each path spends a bounded
number of clipped credits. If the combined load exceeds twice that
budget, the two clipping losses pay for at least half the load.
-/

open Real MeasureTheory Filter Finset
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_visit_heavy {R Q ε q : ℝ} (hR : 1 ≤ R) (hQ : 0 < Q)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let L := (k:ℝ)*u
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
          turnNear S 0 (u*k) (δ*L*u) (linePath p) x j →
          turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
          ∀ b > (0:ℝ), ∀ P : ℕ, P*b*t^2 ≤ Q → ∀ r < P, ∀ I : Finset ℕ,
            (∑ i ∈ I with K < visitWeight b P r x j y m i, visitWeight b P r x j y m i) ≤ ε*t := by
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨d,hd,δ,hδ,h⟩ := stable_bridge_clip hR (show 0 < ε/(4*R) by positivity) hq
  let K := 8*(1+Q/d)
  refine ⟨K,by unfold K; positivity,δ,hδ,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr L t S
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := h k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x y j m hx hy b hb P hQ' r hr' I
  let U := I.filter fun i => K < visitWeight b P r x j y m i
  have hP := Nat.zero_lt_of_lt hr'
  have hm : ε/(4*R)*L*t ≤ ε*t/4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
      (by positivity : 0 ≤ ε/(4*R))) ht.le).trans_eq ?_
    field_simp
  have hpack {z n} (hz : turnNear S 0 (u*k) (δ*L*u) (linePath p) z n) :
      ∑ i ∈ U, visitLoad b P r z n i ≤ ε*t/4 + (1+Q/d)*(2*(U.card:ℝ)) := by
    refine (hz.1.visit_load_pack hb hd hP hr' t U).trans (add_le_add ?_ ?_)
    · exact ((le_abs_self _).trans (he p hp hz d hd le_rfl)).trans hm
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (div_le_div_of_nonneg_right hQ' hd.le)) (by positivity)
  have hlo : K*U.card ≤ ∑ i ∈ U, visitWeight b P r x j y m i := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (mem_filter.mp hi).2.le
  change (∑ i ∈ U, visitWeight b P r x j y m i) ≤ ε*t
  unfold visitWeight at hlo ⊢
  rw [sum_add_distrib] at hlo ⊢
  unfold K at hlo
  linarith only [hlo,hpack hx,hpack hy]

end OracleCount.GridCone
