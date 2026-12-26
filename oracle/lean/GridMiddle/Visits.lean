module

public import GridMiddle.Residual
public import GridFine.FineOrder

open MeasureTheory Set Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle
open GridFine

/-- Outstanding visit estimate. Only strict least-count fits with few bins
matter. The measurable event can depend on the deterministic grid. -/
def FewVisits (n G : ℕ) (l κ K L ε : ℝ) : Prop :=
  let T := (n:ℝ)^(1/3:ℝ)
  let Q := window n G l
  let radius := √((n:ℝ)/G)*√(Q:ℝ)
  ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (iidLaw linearLaw n).real Eᶜ ≤ ε ∧
    ∀ X ∈ E, ∀ B, GridMinimizer X G B → Strict X B → gridMinCount G X = occupied X B →
      ∀ m g, GridSeq B G m g → (m:ℝ) < κ*√(T*G/Q) →
        ((nearSites X B G m g (residualHeight n G Q K) radius (L/T)).card:ℝ) ≤ κ*(Q*√(T*G/Q))

theorem supply_of_visits :
    ∃ κ K L : ℝ, 0 < κ ∧ 1 ≤ K ∧ 1 ≤ L ∧ ∀ l : ℝ, 32 ≤ l → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → Room n G →
      FewVisits n G l κ K L (ε/2) → SmallFitSupply n G l κ ε := by
  obtain ⟨κ,K,L,hκ,hK,hL,hs⟩ := site_supply
  refine ⟨κ,K,L,hκ,hK,hL,?_⟩
  intro l hl ε hε
  filter_upwards [hs l hl (ε/2) (half_pos hε)] with n hn G hg hg' hv
  obtain ⟨E,hm,hp,hE⟩ := hn G hg hg'
  obtain ⟨F,fm,fp,hF⟩ := hv
  refine ⟨E ∩ F,hm.inter fm,?_,?_⟩
  · rw [compl_inter]
    exact (measureReal_union_le _ _).trans (by linarith)
  intro X hx B h ht he m g s hsmall
  linarith only [hE X hx.1 B h m g s hsmall,hF X hx.2 B h ht he m g s hsmall]

/-- The lower tail now requires only the upper bound on residual visits.
The constants κ and K are independent of the requested failure probability. -/
theorem grid_min_lower_of_visits :
    ∃ κ K L : ℝ, 0 < κ ∧ 1 ≤ K ∧ 1 ≤ L ∧ ∀ l : ℝ, 32 ≤ l → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → Room n G →
      FewVisits n G l κ K L (δ/4) →
      (iidLaw linearLaw n).real {X | gridMinCount G X < c*gridOrder n G} ≤ δ := by
  obtain ⟨κ,K,L,hκ,hK,hL,hs⟩ := supply_of_visits
  refine ⟨κ,K,L,hκ,hK,hL,?_⟩
  intro l hl δ hδ
  obtain ⟨c,hc,h⟩ := grid_min_lower_of_small_fit (by linarith : 6 ≤ l) hκ hδ
  refine ⟨c,hc,?_⟩
  filter_upwards [hs l hl (δ/2) (half_pos hδ),h] with n hn hh G hg hg' hv
  exact hh G hg hg' (hn G hg hg' (by rw [show δ/2/2 = δ/4 by ring]; exact hv))

theorem grid_mean_lower_of_visits {l : ℝ} (hl : 32 ≤ l) :
    ∃ κ K L c : ℝ, 0 < κ ∧ 1 ≤ K ∧ 1 ≤ L ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → Room n G →
      FewVisits n G l κ K L (1/8) →
      c*gridOrder n G ≤ ∫ X, gridMinCount G X ∂iidLaw linearLaw n := by
  obtain ⟨κ,K,L,hκ,hK,hL,hs⟩ := grid_min_lower_of_visits
  obtain ⟨c,hc,h⟩ := hs l hl (1/2) (by norm_num)
  refine ⟨κ,K,L,c/2,hκ,hK,hL,by positivity,?_⟩
  filter_upwards [h] with n hn G hg hg' hv
  rw [div_mul_eq_mul_div]
  exact mean_of_half (mul_nonneg hc.le gridOrder_nonneg) (hn G hg hg' (by norm_num; exact hv))

end OracleCount.GridMiddle
