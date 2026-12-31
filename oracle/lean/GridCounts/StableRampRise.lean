module
public import GridCounts.StableRampSlope
public import GridCounts.StableFinePrune
import Mathlib.Tactic

/-! # A matching optimal bin at a rise across tiny widths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the same rise as in the fine time test. For returns enclosing the start and the rise the optimum also starts a long bin there, up to the ramp tolerance. Its other endpoint and slope agree to the same accuracy.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def rampRise (W : ℝ → ℝ) (D F b ρ H A s U Y z : ℝ) (P M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  ∃ k : ℕ, i+1 ≤ k ∧ k < i+1+P ∧ D < y (k+1)-y k ∧
    ∃ a c : ℕ, i ≤ a ∧ a < c ∧ c ≤ k ∧
      b ≤ y (a+1)-y a ∧ y c-y (a+1) ≤ b ∧ F ≤ y (c+1)-y c ∧
      y (a+1)-y a + 3*F/4 ≤ y (c+1)-y c ∧
      ∀ l r e f, returnPair W A s x j y m l r e f → e ≤ i → c+1 ≤ f → f-e ≤ M →
        highMatch W b ρ H x j (y (a+1)) ∧ rampFit W U Y z x j y m e f ∧
        ∃ v < j, |x v-y c| ≤ z ∧ |x (v+1)-y (c+1)| ≤ z ∧
          |edgeSlope W (x v) (x (v+1)) - edgeSlope W (y c) (y (c+1))| ≤ z/2

def rampRiseBad (W : ℝ → ℝ) (D F b ρ H A s U Y z : ℝ) (P M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => i+1+P ≤ m ∧ ¬rampRise W D F b ρ H A s U Y z P M x j y m i

theorem rampRiseBad_le {S : Set ℝ} {r D F b ρ H A s U Y z : ℝ} {W : ℝ → ℝ}
    {x y : ℕ → ℝ} {j m : ℕ} (hx : Route S 0 r x j) (ht : BestPath S (fee W id 0) x j)
    (hy : Route S 0 r y m) (hz : 0 < z) (hY : 4*z ≤ Y) (hF : Y ≤ F)
    (hU : 8*U ≤ z*Y) (P : ℕ) {M N : ℕ} (hM : M ≤ N) :
    (rampRiseBad W D F b ρ H A s U Y z P M x j y m).card ≤
      (highFailures W D F b ρ H A s P M x j y m).card +
        (rampFailures S r W A s U Y z N y m).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  obtain ⟨hi,hfull,hbad⟩ := mem_filter.mp hi
  by_contra hn
  rw [mem_union,not_or] at hn
  have hc : highControl W D F b ρ H A s P M x j y m i := by
    by_contra h
    exact hn.1 (mem_filter.mpr ⟨hi,hfull,h⟩)
  obtain ⟨k,hik,hk,hw,a,c,ha,hac,hck,hv,hs,hl,hgap,hh⟩ := hc
  apply hbad
  refine ⟨k,hik,hk,hw,a,c,ha,hac,hck,hv,hs,hl,hgap,?_⟩
  intro l r' e f hp he hf hm
  have hg : rampFit W U Y z x j y m e f := by
    by_contra h
    exact hn.2 (mem_filter.mpr ⟨hi,x,j,l,r',e,f,hx,ht,hp,he,by omega,hm.trans hM,h⟩)
  exact ⟨hh l r' e f hp (he.trans ha) hf hm,hg,
    hg.slope hx hy hp.2.2.2.1 hz hY hU (by omega : e ≤ c) hf (hF.trans hl)⟩

end OracleCount.GridCone
