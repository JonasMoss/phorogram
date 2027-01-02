module
public import GridCounts.StableVisitMultiplicity
public import GridCounts.StableNearBudgetBound
import Mathlib.Tactic

/-! # Comparable local counts around nearly every rival start

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Uniformly from a fixed multiple of the fine width, count starts of
both routes in the very same interval. The constants precede the mesh.
The exceptional event may depend on the radius and reference price.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_comparable {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∃ a > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        ∀ β : ℝ, |β| ≤ a →
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let L := (k:ℝ)*u
        ∀ Z ∈ Icc (B/t^2) 1, ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath p) id (linePrice u β)) x j →
            turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
            ((visitExceptions Z (c*t*√Z) C x j y m).card:ℝ) ≤ ε*t := by
  let e := ε/4
  have he : 0 < e := by unfold e; positivity
  have hq' : 0 < q/3 := by positivity
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨B,hB,K,hK,a,ha,δ,hδ,hdom⟩ := stable_visit_domination hR he hq'
  obtain ⟨c,hc,hsparse⟩ := stable_visit_sparse hR he hq'
  obtain ⟨J,hJ,hneg⟩ := stable_negative_count hR hq'
  let C := 5*(K*(J+R)+J)/e
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2*B,by positivity,C,hC,c,hc,min a (1/2),by positivity,min δ 1,by positivity,?_⟩
  filter_upwards [hdom,hsparse,hneg,stable_large_scale.eventually_ge_atTop (K/e),
    Ioo_mem_nhdsGT (by positivity : (0:ℝ) < 1/4/R)] with
    u hdom hsparse hneg ht' hu k hk hl hr β hβ t S L Z hZ
  have hu₀ : 0 < u := hu.1
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hz := lt_of_lt_of_le (by positivity : 0 < 2*B/t^2) hZ.1
  obtain ⟨hβ₁,hβ₂⟩ := le_min_iff.mp hβ
  obtain ⟨E,hE,he'⟩ := hdom k hk hl hr β hβ₁
  obtain ⟨F,hF,hf⟩ := hsparse k hk hl hr Z hz hZ.2
  obtain ⟨G,hG,hg⟩ := hneg k hk hr
  refine ⟨E ∪ (F ∪ G),(measureReal_union_le _ _).trans ((add_le_add hE
    ((measureReal_union_le _ _).trans (add_le_add hF hG))).trans_eq (by ring)),?_⟩
  intro p hp x y j m hx ho hy
  have hnear {s : ℝ} (hs : min δ 1 ≤ s) : min δ 1*L*u ≤ s*L*u := by gcongr
  have hd := he' p (fun h => hp (.inl h)) hx ho (hy.mono (hnear (min_le_left _ _)))
  have hcost : min δ 1*L*u ≤ L*u := by simpa using hnear (min_le_right δ 1)
  have hu' : L*u ≤ 1/4 := (mul_le_mul_of_nonneg_right hr hu₀.le).trans
    ((lt_div_iff₀' hR').mp hu.2).le
  have hs := hf p (fun h => hp (.inr (.inl h))) (hy.mono (hcost.trans hu'))
  have hn := hg p (fun h => hp (.inr (.inr h)))
  have hj : (j:ℝ) ≤ J*t := (signed_cost hk hu₀ rfl (by norm_num : (1:ℝ)/2 < 1)
    hβ₂ hn hx ho).1
  have hm : (m:ℝ) ≤ (J+R)*t := (stable_near_count hk hu₀ rfl (hy.mono hcost)).trans
    ((add_le_add hn (mul_le_mul_of_nonneg_right hr ht.le)).trans_eq (add_mul J R t).symm)
  have hb : B/t^2 ≤ Z/2 := by
    have h := hZ.1
    rw [mul_div_assoc] at h
    linarith
  rw [show Z = 2*(Z/2) by ring] at hs ⊢
  refine (hd.multiplicity hx hy.1 (half_pos hz) hb hK hC hs).trans ?_
  have h₁ : K ≤ e*t := (div_le_iff₀' he).mp ht'
  have h₂ : 5*(K*m+j)/C ≤ e*t := by
    rw [div_le_iff₀ hC]
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hm hK.le) hj) (by norm_num : (0:ℝ) ≤ 5)).trans_eq ?_
    unfold C
    field_simp
  unfold e at *
  linarith only [h₁,h₂]

end OracleCount.GridCone
