module
public import GridCounts.StableVisitPinGain
import Mathlib.Tactic

/-! # One count budget for every short section and every small price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the test price twice as large as the largest competitor price.
The difference absorbs the price term. The increments of the same
function work simultaneously for all replacements of all sections.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {l r D v : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ}
    {a b j m : ℕ}

def visitSectionBudget (S : Set ℝ) (W : ℝ → ℝ) (D : ℝ) (x : ℕ → ℝ) (j : ℕ)
    (v : ℝ) (G : ℕ → ℝ) : Prop :=
  G 0 = 0 ∧ MonotoneOn G (Set.Iic j) ∧
  ∀ ⦃a b m : ℕ⦄ ⦃y : ℕ → ℝ⦄ ⦃p : ℝ⦄, a ≤ b → b ≤ j → x b - x a ≤ D ∨ b = a+1 →
    Route S (x a) (x b) y m → |p| ≤ v →
    v*(|((b-a:ℕ):ℝ)-m| - (G b - G a)) ≤
      pathCost (fee W id p) y 0 m - pathCost (fee W id p) (fun i => x (a+i)) 0 (b-a)

theorem Route.visit_section_budget (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (W : ℝ → ℝ) (D : ℝ) (hv : 0 < v) :
    visitSectionBudget S W D x j v (fun i => visitPinGain S l W D x (2*v) i / v) := by
  refine ⟨?_,fun _ hi _ hk h => div_le_div_of_nonneg_right
    (hx.visit_pin_mono hs W D (2*v) hi hk h) hv.le,?_⟩
  · simp only [visitPinGain,hx.visit_pin_zero hs]
    simp [pathCost]
  intro a b m y p hab hb hD hy hp
  have hh := hx.visit_pin_change hs hab hb hD hy W (2*v)
  have he : pathCost (fee W id 0) (fun i => x (a+i)) 0 (b-a) =
      pathCost (fee W id 0) x a b := by
    simpa only [Nat.zero_add,Nat.add_sub_of_le hab] using
      pathCost_shift (fee W id 0) (x:=fun i => x (a+i)) (y:=x) (a:=0) (b:=a) (m:=b-a)
        (fun i _ => by simp)
  have hq := le_trans (le_abs_self ((((b-a:ℕ):ℝ)-m)*p)) ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left hp (abs_nonneg _)))
  rw [fee_path_price W id p y,fee_path_price W id p (fun i => x (a+i)),he,
    ← sub_div,mul_sub,mul_div_cancel₀ _ hv.ne']
  linarith only [hh,hq]

theorem stable_visit_section_budget {R ε q : ℝ} (hR : 1 ≤ R) (B : ℝ) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ,
      0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R →
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*n) x j →
            BestPath S (fee (linePath p) id 0) x j →
            ∃ G : ℕ → ℝ, visitSectionBudget S (linePath p) (B/t^2) x j (linePrice u a) G ∧
              G j ≤ ε*L*t := by
  obtain ⟨a,ha,h⟩ := stable_pin_price hR B (half_pos hε) hq
  refine ⟨a/2,half_pos ha,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu n hn hl hr L t S
  change 0 < u at hu
  obtain ⟨E,hE,he⟩ := h n hn hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x j hx ox
  have hv : 0 < linePrice u (a/2) := by unfold linePrice; positivity
  have hs := sampleSites_finite 0 0 (u*n) hu
  refine ⟨_,hx.visit_section_budget hs _ _ hv,?_⟩
  have hh := he p hp hx ox a ha.le le_rfl
  dsimp only at hh
  have hm : pathCost (fee (linePath p) id 0) x 0 j = lineZeroMin n u p :=
    hx.optimum_cost hs ox
  rw [div_le_iff₀ hv,visitPinGain,hm,visitPinPrefix,visitPinPrefix,hx.right,
    show 2*linePrice u (a/2) = linePrice u a by unfold linePrice; ring]
  refine hh.trans_eq ?_
  unfold linePrice L t
  ring

end OracleCount.GridCone
