module
public import GridCounts.StableOrderLoss
public import GridCounts.StableOpenBoth
public import GridCounts.StableShort
import Mathlib.Tactic

/-! # Most missed knots start ordered runs

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose a separate spacing N large enough for the end count, then
choose the cost tolerance for all four estimates before the mesh.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def orderControl (k M : ℕ) (u d h a : ℝ) (E : Set (Path × Path)) : Prop :=
  ∀ p ∉ E, ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
    BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
    turnNear (latticeSites 0 u) 0 (u*k) d (linePath p) y m →
    ((missedKnots x j y m).card:ℝ) + (missedKnots y m x j).card ≤
      ((orderedKnots (linePath p) h M x j y m).card:ℝ) +
        (orderedKnots (linePath p) h M y m x j).card + a

theorem stable_ordered {R ε q : ℝ} {M : ℕ} (hR : 1 ≤ R) (hM : 0 < M)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧
          orderControl k M u (δ*L*u) (c/t^4) (ε*L*t) E := by
  let e := ε/(12*M)
  have he : 0 < e := by unfold e; positivity
  have hq' : 0 < q/4 := by positivity
  obtain ⟨K,hK,h₀⟩ := stable_near_budget hR hq'
  obtain ⟨N,hN⟩ := exists_nat_gt (K/e)
  have hN' : 0 < N := Nat.cast_pos.mp ((by positivity : 0 < K/e).trans hN)
  obtain ⟨d,hd,h₁⟩ := stable_short hR hN' he hq'
  obtain ⟨f,hf,h₂⟩ := stable_cross_both hR he hq'
  obtain ⟨c,hc,g,hg,h₃⟩ := stable_separation hR he hq'
  let δ := min (min 1 d) (min f g)
  have hδ : 0 < δ := lt_min (lt_min one_pos hd) (lt_min hf hg)
  refine ⟨c,hc,δ,hδ,?_⟩
  filter_upwards [h₀,h₁,h₂,h₃,self_mem_nhdsWithin] with u h₀ h₁ h₂ h₃ hu k hk hl hr
  change 0 < u at hu
  obtain ⟨A,hA,ha⟩ := h₀ k hk hl hr
  obtain ⟨B,hB,hb⟩ := h₁ k hk hl hr
  obtain ⟨C,hC,hs⟩ := h₂ k hk hl hr
  obtain ⟨D,hD,hd'⟩ := h₃ k hk hl hr
  refine ⟨(A ∪ B) ∪ (C ∪ D), (measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hA hB))
      ((measureReal_union_le _ _).trans (add_le_add hC hD))).trans_eq (by ring)),?_⟩
  intro p hp x y j m hx hx' hy
  let L := (k:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  have hLp : 0 < L := zero_lt_one.trans_le hl
  have hle {z : ℝ} (hz : δ ≤ z) : δ*L*u ≤ z*L*u := by gcongr
  have hzx := hx.turnNear_of_best (sampleSites_finite _ _ _ hu) hx'
    (show 0 ≤ δ*L*u by positivity)
  have hlen {w n} (hw : turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) w n) :
      (n:ℝ)/N ≤ e*L*t := by
    have h' : δ*L*u ≤ L*u := by simpa using hle ((min_le_left _ _).trans (min_le_left 1 d))
    have hb' := ha p (fun h => hp (Or.inl (Or.inl h))) (hw.mono h')
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN')]
    refine ((markBudget_ge ht hw.1.inc).trans hb').trans ?_
    calc
      K*t ≤ ((N:ℝ)*e)*t := mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hN).le ht.le
      _ ≤ ((N:ℝ)*(e*L))*t := by gcongr; exact le_mul_of_one_le_right he.le hl
      _ = e*L*t*N := by ring
  have hs' := hb p (fun h => hp (Or.inl (Or.inr h))) hx hx'
    (hy.mono (hle ((min_le_left _ _).trans (min_le_right _ _))))
  have hc' := hs p (fun h => hp (Or.inr (Or.inl h))) hx hx'
    (hy.mono (hle ((min_le_right _ _).trans (min_le_left _ _))))
  have hle' := hle ((min_le_right _ _).trans (min_le_right _ _))
  have hp' : p ∉ D := fun h => hp (Or.inr (Or.inr h))
  have hx₁ := hd' p hp' (hzx.mono hle') (hy.mono hle')
  have hy₁ := hd' p hp' (hy.mono hle') (hzx.mono hle')
  have h := hx.orderedKnots_loss hy.1 (by positivity : 0 < c/t^4) hM hN'
    (hlen hzx) (hlen hy) hs' hc' hx₁ hy₁
  rwa [show (M:ℝ)*(12*(e*L*t)) = ε*L*t by unfold e; field_simp] at h

end OracleCount.GridCone
