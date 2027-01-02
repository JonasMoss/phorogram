module
public import GridCounts.StableVisitCoreLoss
import Mathlib.Tactic

/-! # Uniformly few lost starts for sparse families of blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the permitted number of blocks independently of the partition.
The neighbour radius from domination and the clipping threshold are
both fixed before choosing this number.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m N r i : ℕ} {b L D : ℝ} {I : Finset ℕ}

theorem stable_visit_core_loss {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ ρ > (0:ℝ), ∃ a > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        ∀ β : ℝ, |β| ≤ a →
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let L := (k:ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) y m →
            BestPath S (fee (linePath p) id (linePrice u β)) y m →
            turnNear S 0 (u*k) (δ*L*u) (linePath p) x j →
            ∀ b > (0:ℝ), ∀ N r : ℕ, ∀ I : Finset ℕ, (I.card:ℝ) ≤ ρ*t →
              let J := visitCoreBlocks b N r x j y m I
              ((visitCoreLost b N r x j y m I J).card:ℝ) ≤ ε*t := by
  have hR' := zero_lt_one.trans_le hR
  have he : 0 < ε/3 := by positivity
  let e := ε/3/R
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨B,hB,C,_,a,ha,g,hg,hdom⟩ := stable_visit_domination hR he (half_pos hq)
  obtain ⟨d,hd,h,hh,hclip⟩ := stable_bridge_clip hR he' (half_pos hq)
  let A := 1+2*B/d
  have hA : 0 < A := by unfold A; positivity
  let ρ := ε/3/(A*8)
  refine ⟨ρ,by unfold ρ; positivity,a,ha,min g h,lt_min hg hh,?_⟩
  filter_upwards [hdom,hclip,self_mem_nhdsWithin] with u hdom hclip hu k hk hl hr β hβ t S L
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨F,hF,hf⟩ := hdom k hk hl hr β hβ
  obtain ⟨G,hG,hg⟩ := hclip k hk hl hr
  refine ⟨F ∪ G,(measureReal_union_le _ _).trans ((add_le_add hF hG).trans_eq
    (add_halves q)),?_⟩
  intro p hp x y j m hy ho hx b hb N r I hi J
  have hnear {z : ℝ} (hz : min g h ≤ z) : min g h*L*u ≤ z*L*u := by gcongr
  have h₁ := hf p (fun h => hp (.inl h)) hy ho (hx.mono (hnear (min_le_left _ _)))
  have h₂ := hg p (fun h => hp (.inr h)) (hx.mono (hnear (min_le_right _ _))) d hd le_rfl
  refine (h₁.core_loss hx.1 hy hb (by positivity) hd t N r I).trans ?_
  have h₃ : e*L ≤ ε/3 := (mul_le_mul_of_nonneg_left hr he'.le).trans_eq (div_mul_cancel₀ _ hR'.ne')
  have h₄ : A*(8*(I.card:ℝ)) ≤ ε/3*t := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 8))
      hA.le).trans_eq ?_
    unfold ρ
    field_simp
  rw [mul_assoc 2,div_mul_cancel₀ _ (by positivity : t^2 ≠ 0)]
  unfold A at h₄
  linarith only [h₄,(le_abs_self _).trans h₂,mul_le_mul_of_nonneg_right h₃ ht.le]

end OracleCount.GridCone
