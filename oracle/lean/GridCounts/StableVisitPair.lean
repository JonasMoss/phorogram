module
public import GridCounts.StableVisitFee
import Mathlib.Tactic

/-! # Two optimizations with prices confined near zero-price knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two price supports may differ and may depend on the realization.
The cost error is uniform down to zero price.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitPair (n : ℕ) (u b D : ℝ) (p : Path × Path) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m : ℕ) :=
  let S := latticeSites 0 u
  let W := linePath p
  let v := linePrice u b
  Route S 0 (u*n) x j ∧ Route S 0 (u*n) y m ∧
    ∃ z l P Q, Route S 0 (u*n) z l ∧ BestPath S (fee W id 0) z l ∧
      visitCover P D z l ∧ visitCover Q D z l ∧
      BestPath S (visitFee W P (-v)) x j ∧ BestPath S (visitFee W Q v) y m

theorem stable_visit_pair {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ B > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ,
      0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let L := (n:ℝ)*u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ b ∈ Icc (0:ℝ) a, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄,
          visitPair n u b (B/t^2) p x j y m → pairNear n u p b (b*ε*L*u) x j y m := by
  obtain ⟨B,hB,δ,hδ,hf⟩ := stable_visit_far hR (half_pos hε) (half_pos hq)
  obtain ⟨K,hK,hs⟩ := stable_signed hR (half_pos hq)
  obtain ⟨a,ha,ha'⟩ := ((hs δ hδ).and self_mem_nhdsWithin).exists
  change 0 < a at ha'
  refine ⟨B,hB,min a (δ/K),by positivity,?_⟩
  filter_upwards [hf,ha,self_mem_nhdsWithin] with u hf ha hu n hn hl hr t L
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := hf n hn hl hr
  obtain ⟨F,hF,hf⟩ := ha n hn hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves q)),?_⟩
  intro p hp b hb x j y m h
  obtain ⟨hx,hy,z,l,P,Q,hz,hz',hP,hQ,hx',hy'⟩ := h
  obtain ⟨hb₀,hb⟩ := hb
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb
  have hv : 0 ≤ linePrice u b := by unfold linePrice; positivity
  have hh := hf p (fun h => hp (.inr h))
  have hl' : (l:ℝ) ≤ K*t := by
    apply (hh (β:=0) (by simpa using ha'.le) hz _).1
    simpa [linePrice] using hz'
  have hcost : (l:ℝ)*linePrice u b ≤ δ*L*u := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left hl' hv).trans ?_
    unfold t
    rw [← mul_one K,linePrice_window hu,mul_one]
    exact mul_le_mul_of_nonneg_right (((le_div_iff₀ hK).mp hb₂).trans
      (le_mul_of_one_le_right hδ.le hl)) hu.le
  have hpos := visitFee_restore hu hv hz hz' hQ (he p (fun h => hp (.inl h))) hy hy' hcost
  obtain ⟨w,hw,hw',hwbest⟩ := lineBins_attained hn hu (-b) p
  have hroute := hwbest.route hw hw'
  have hwnear := (hh (β := -b) (by rwa [abs_neg,abs_of_nonneg hb₀]) hroute hwbest).2
  rw [show linePrice u (-b) = -linePrice u b by simp [linePrice]] at hwbest
  have hneg := visitFee_restore_neg hu hv hz hz' hP hroute hwbest
    (he p (fun h => hp (.inl h)) (hwnear.mono (min_le_left _ _))) hx hx'
  refine ⟨hx,hy,(add_le_add hneg hpos).trans_eq ?_⟩
  rw [add_add_add_comm,mul_comm _ (linePrice u b),linePrice_window hu]
  ring

end OracleCount.GridCone
