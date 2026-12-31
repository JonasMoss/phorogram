module
public import GridCounts.StableVisitOrderedError
public import GridCounts.StableVisitCoherentWindow
import Mathlib.Tactic

/-! # Count discrepancies on separated runs with persistent shares

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix a finite hierarchy before the mesh. The run length and the height
separation can be chosen after the hierarchy. The comparison uses
a zero-price reference and an optimum at either sign.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_ordered {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ B > (0:ℝ), ∃ A > (0:ℝ), ∃ c > (0:ℝ), ∃ d > (0:ℝ),
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ H > (0:ℝ),
      ∀ η : ℝ, 0 < η → ∀ D : ℕ, H < D*η →
      ∀ N : ℕ, N₀ ≤ N → ∀ F : ℕ → ℕ, (∀ i, 0 < F i) →
      ∀ M : ℕ, 0 < M → ∀ Z : ℝ, 0 < Z →
      ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        ∀ β : ℝ, |β| ≤ a →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, BridgeOpt k u 0 p x j → BridgeOpt k u β p y m →
            ∃ r < N, ∃ i < D, let n := visitStage N F i
              |(m:ℝ)-j-visitOrderedSum (B/t^2) n (F i) r (d*√((↑(n*F i):ℝ)*B)) A c η
                (linePath p) (Z/t^4) M x j y m| ≤ ε*t := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨B,hB,A,hA,c,hc,d,hd,a,ha,N₀,hN₀,H,hH,hco⟩ :=
    stable_visit_coherent hR (half_pos hε) hq'
  refine ⟨B,hB,A,hA,c,hc,d,hd,N₀,hN₀,H,hH,?_⟩
  intro η hη D hD N hN F hF M hM Z hZ
  let g (i : ℕ) := (visitStage N F (i+1):ℝ)*B
  let Q := 1 + ∑ i ∈ range D, g i
  have hsum : 0 ≤ ∑ i ∈ range D, g i := sum_nonneg fun i _ => by unfold g; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have hscale (i : ℕ) (hi : i < D) : g i ≤ Q :=
    (single_le_sum (f:=g) (fun i _ => by unfold g; positivity) (mem_range.mpr hi)).trans
      (le_add_of_nonneg_left one_pos.le)
  obtain ⟨δ,hδ,hord⟩ := stable_visit_ordered_error hR hQ hZ hM (half_pos hε) hq'
  obtain ⟨_,_,hs⟩ := stable_signed hR hq'
  obtain ⟨v,hv,hv'⟩ := ((hs δ hδ).and self_mem_nhdsWithin).exists
  change 0 < v at hv'
  refine ⟨min a v,lt_min ha hv',?_⟩
  filter_upwards [hco,hord,hv,stable_large_scale.eventually_ge_atTop (√Q),self_mem_nhdsWithin]
    with u hco ho hs ht' hu k hk hl hr β hβ t
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hqt : Q ≤ t^2 := (sq_sqrt hQ.le).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) ht' 2)
  have hn := hN₀.trans_le hN
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hβ
  have hlen (i : ℕ) (hi : i < D) : (visitStage N F (i+1):ℝ)*(B/t^2) ≤ 1 := by
    rw [← mul_div_assoc]
    exact div_le_one_of_le₀ ((hscale i hi).trans hqt) (sq_nonneg _)
  obtain ⟨E,hE,he⟩ := hco k hk hl hr 0 β (by simpa using ha.le) h₁ η hη D hD N hN F hF hlen
  obtain ⟨U,hU,hu'⟩ := ho k hk hl hr
  obtain ⟨V,hV,hw⟩ := hs k hk hl hr
  refine ⟨E ∪ (U ∪ V),(measureReal_union_le _ _).trans ((add_le_add hE
    ((measureReal_union_le _ _).trans (add_le_add hU hV))).trans_eq (by ring)),?_⟩
  intro p hp x y j m hxo hyo
  obtain ⟨r,hr,i,hi,he'⟩ := he p (fun h => hp (.inl h)) hxo hyo
  refine ⟨r,hr,i,hi,?_⟩
  have ox := bestPath_bridgeField.mp hxo.2.2
  have oy := bestPath_bridgeField.mp hyo.2.2
  rw [show linePrice u 0 = 0 by simp [linePrice]] at ox
  have ny := (hw p (fun h => hp (.inr (.inr h))) h₂ (oy.route hyo.1 hyo.2.1) oy).2
  let n := visitStage N F i
  have hp' : (↑(n*F i):ℝ)*(B/t^2)*t^2 ≤ Q := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity : t^2 ≠ 0)]
    simpa only [g,visitStage_succ,n] using hscale i hi
  have hr' := hr.trans_le (Nat.le_of_dvd (Nat.mul_pos (visitStage_pos hn hF i) (hF i))
    (dvd_mul_of_dvd_left (visitStage_dvd N F i) (F i)))
  have hv'' := hu' p (fun h => hp (.inr (.inl h))) (ox.route hxo.1 hxo.2.1) ox
    (ny.mono (min_le_left _ _)) _ (by positivity) _ hp' _ hr'
  refine (abs_sub_le _ _ _).trans
    ((add_le_add he' (visitOrderedSum_error.trans (hv'' _))).trans_eq ?_)
  ring

end OracleCount.GridCone
