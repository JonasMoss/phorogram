module
public import GridCounts.StableBlockLimit
public import GridCounts.StableBlockCover
import Mathlib.Tactic

/-! # Long disjoint runs cannot stay in a fixed strip

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For each fixed height coefficient and error allowance, choose the
block sizes and cost tolerance before the mesh. The optimum is exact.
The bound holds simultaneously for every near-optimal rival.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem bounded_sum {e L t : ℝ} {a b c f g d : ℕ}
    (he : 0 < e) (hl : 1 ≤ L) (ht : 1/e ≤ t) (hd : 0 < d)
    (ha : (a:ℝ) ≤ e*L*t) (hb : (b:ℝ) ≤ e*L*t)
    (hc : (c:ℝ) ≤ e/d*L*t) (hf : (f:ℝ) ≤ e/d*L*t) (hg : (g:ℝ) ≤ e*L*t) :
    ((a+8*(b+1)+d*(c+f)+g:ℕ):ℝ) ≤ 20*e*L*t := by
  have ht' := (by positivity : 0 < 1/e).trans_le ht
  have h₁ : 1 ≤ e*L*t := by
    calc
      _ ≤ t*e := (div_le_iff₀ he).mp ht
      _ = e*t := mul_comm _ _
      _ ≤ e*L*t := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he.le hl) ht'.le
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hc hf) (Nat.cast_nonneg d)
  rw [show (d:ℝ)*(e/d*L*t + e/d*L*t) = 2*e*L*t by field_simp; ring] at h₂
  push_cast
  linarith only [ha,hb,h₂,hg,h₁]

theorem stable_bounded {R A ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ M : ℕ, 0 < M ∧ ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath p) id 0) x j →
            turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
            ((boundedStarts (linePath p) (A/t^4) M x j y m).card:ℝ) ≤ ε*L*t := by
  let e := ε/20
  have he : 0 < e := by unfold e; positivity
  have hq' : 0 < q/6 := by positivity
  obtain ⟨b,hb,d₁,hd₁,h₁⟩ := stable_delete hR he hq'
  let Z := 1+2*√A
  have hZ : 0 < Z := by unfold Z; positivity
  obtain ⟨a,ha⟩ := exists_nat_gt (2*Z/b^2)
  have ha' : 0 < a := Nat.cast_pos.mp ((by positivity : 0 < 2*Z/b^2).trans ha)
  let d := 2*a
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨C,_,d₂,hd₂,h₂⟩ := stable_many hR hA (show 0 < e/d by positivity) hq'
  obtain ⟨K₀,hK₀,h₃⟩ := stable_near_budget hR hq'
  let K := K₀+d
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨J,n,_,hn,h₄⟩ := stable_levels hK hA he hq' hd (le_add_of_nonneg_left hK₀.le) (d*C)
  let M := (J+1)*d
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨δ,hδ,h₅⟩ := stable_strip hR hM he hq'
  refine ⟨M,hM,δ,hδ,?_⟩
  filter_upwards [h₁,h₂,h₃,h₄,h₅,stable_large_scale.eventually_ge_atTop (1/e),
    self_mem_nhdsWithin] with u h₁ h₂ h₃ h₄ h₅ ht hu k hk hl hr
  change 0 < u at hu
  intro L t S
  have ht' : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  let D := Z/t^2
  let P : BlockSpec := ⟨u,hu,A/t^4,D,d,J,n,d*C,K*t⟩
  obtain ⟨E,hE,he'⟩ := h₁ k hk hl hr
  obtain ⟨F,hF,hf⟩ := h₂ hu 1 one_pos k hk hl hr
  obtain ⟨G,hG,hg⟩ := h₂ hu (3*n+1) (by positivity) k hk hl hr
  obtain ⟨U,hU,hu'⟩ := h₃ k hk hl hr
  obtain ⟨V,hV,hv⟩ := h₄ hu k hk hl D
  obtain ⟨W,hW,hw⟩ := h₅ k hk hl hr
  refine ⟨(E ∪ F) ∪ ((G ∪ U) ∪ (V ∪ W)),?_,?_⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hE hF))
      ((measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add hG hU))
        ((measureReal_union_le _ _).trans (add_le_add hV hW))))).trans_eq (by ring))
  intro p hp x y j m hx hx' hy
  simp only [Set.mem_union,not_or] at hp
  have hx₀ {g : ℝ} (h : 0 < g) :=
    hx.turnNear_of_best (sampleSites_finite _ _ _ hu) hx' h.le
  have hj : (j:ℝ) ≤ K*t := by
    have hj' := hu' p hp.2.1.2 (hx₀ (mul_pos hL hu))
    exact ((markBudget_ge ht' hx.inc).trans hj').trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg d)) ht'.le)
  have hD : 2*D ≤ (a:ℝ)*(b^2/t^2) := by
    unfold D
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((div_lt_iff₀ (by positivity)).mp ha).le (by positivity)
  have hD' : 1/t^2 ≤ D := div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hH : A/t^4 ≤ D^2/4 := by
    unfold D Z
    field_simp
    nlinarith only [sq_sqrt hA.le,sqrt_nonneg A]
  have h₀ := BlockSpec.bounded_le (P := P) hx (linePath p) y m ha' rfl
    (C := C) rfl hj (by positivity) hD (b/t^2)
  have hs := hw p hp.2.2.2 (hx₀ (mul_pos (mul_pos hδ hL) hu)) hy D hD' _ hH
  have hb' := he' p hp.1.1 (hx₀ (mul_pos (mul_pos hd₁ hL) hu))
  have hc := hf p hp.1.2 (hx₀ (mul_pos (mul_pos hd₂ hL) hu))
  simp only [Nat.cast_one, one_mul] at hc
  have hf' := hg p hp.2.1.1 (hx₀ (mul_pos (mul_pos hd₂ hL) hu))
  rw [mul_div_assoc] at hf'
  have hg' := hv p hp.2.2.1 hx hx'
  rw [← Nat.cast_sum] at hg'
  exact ((Nat.cast_le (α := ℝ)).mpr h₀).trans ((bounded_sum he hl ht hd hs hb' hc hf' hg').trans_eq
    (by unfold e; ring))

end OracleCount.GridCone
