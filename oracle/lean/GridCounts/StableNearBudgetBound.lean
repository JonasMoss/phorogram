module
public import GridCounts.StableSignedBudgetBound
import Mathlib.Tactic

/-! # Counts and width budgets for all nearly optimal routes

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
Comparison at price −1 bounds any extra bins by the zero-price
excess divided by the price unit, simultaneously for every route.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local Filter
open scoped Topology

theorem stable_near_count {k j : ℕ} {u t : ℝ} {p : Path × Path} {x : ℕ → ℝ}
    (hk : 0 < k) (hu : 0 < u) (ht : t = (1/u)^((1:ℝ)/5))
    (hx : turnNear (latticeSites 0 u) 0 (u*k) ((k:ℝ)*u*u) (linePath p) x j) :
    (j:ℝ) ≤ lineBins k u (-1) p + (k:ℝ)*u*t := by
  obtain ⟨y,h₀,h₁,hy⟩ := lineBins_attained hk hu (-1) p
  have hcost := hy.best x j (hx.1.left.trans h₀.symm) (hx.1.right.trans h₁.symm)
    hx.1.mem hx.1.inc
  rw [fee_path_price,fee_path_price _ _ (linePrice u (-1)),linePrice] at hcost
  have hmin := (hy.route h₀ h₁).minimum (P := fun _ _ => True) trivial
    (sampleSites_finite _ _ _ hu) (fee (linePath p) id 0)
  have hle := hmin.2 (mem_routeCosts.mpr ⟨y,_,hy.route h₀ h₁,trivial,rfl⟩)
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (u^3)^((2:ℝ)/5))
  linarith only [hcost,hle,hx.2,congrArg (fun z : ℝ => (k:ℝ)*u*z) (jump_units hu ht).2.1]

theorem stable_near_budget_of_budget {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q)
    (hb : ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → (k:ℝ)*u ≤ R →
      ∃ V : Path × Path → ℝ, Integrable V lineLaw ∧
        (∫ p, V p ∂lineLaw) ≤ C * (1/u)^((1:ℝ)/5) ∧
        ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧ ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
          markBudget ((1/u)^((1:ℝ)/5)) x j ≤ 2*j+V p) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k)
            ((k:ℝ)*u*u) (linePath p) x j → markBudget t x j ≤ K*t := by
  obtain ⟨C,hC,hb⟩ := hb
  obtain ⟨K,hK,hm⟩ := stable_negative_count hR (half_pos hq)
  have hr₀ := zero_lt_one.trans_le hR
  refine ⟨2*(K+R)+C/(q/2),by positivity,?_⟩
  filter_upwards [hm,hb,Ioo_mem_nhdsGT (show 0 < (1/4:ℝ)/R by positivity)]
    with u hm hb hu k hk _hl hr
  have hu₀ := hu.1
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,hc⟩ := hm k hk hr
  obtain ⟨F,hF,hbound⟩ := stable_budget_tail ht (half_pos hq) hC (hb k hk hr)
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves _)),?_⟩
  intro p hp x j hx
  have hj : (j:ℝ) ≤ K*t+R*t := (stable_near_count hk hu₀ rfl hx).trans
    (add_le_add (hc p (fun he => hp (.inl he))) (mul_le_mul_of_nonneg_right hr ht.le))
  have hsmall : (k:ℝ)*u*u ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right hr hu₀.le).trans ((lt_div_iff₀' hr₀).mp hu.2).le
  have hcost := hbound p (fun hf => hp (.inr hf)) (x := x) (j := j)
    ⟨hx.1,hx.2.trans (add_le_add le_rfl hsmall)⟩
  change markBudget t x j ≤ (2*(K+R)+C/(q/2))*t
  linarith only [hcost,hj]

end OracleCount.GridCone
