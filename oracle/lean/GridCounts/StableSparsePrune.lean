module
public import GridCounts.StableSparseRoom
public import GridCounts.StableSparseRise
public import GridCounts.StableSparseRate
import Mathlib.Tactic

/-! # Exact sharing at a rise between returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
After pruning, choose one rise per good start. Any two returns enclosing the start and the rise force a shared knot at the beginning of the group. The estimates hold on the same event for all near paths, optima and allowed spans.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_sparse_prune {R A s ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let D := (2:ℝ)^(8*(17*d))/t^2
        let F := (2:ℝ)^(8*(16*d))/t^2
        let b := 1/((2:ℝ)^(173*d)*t^2)
        let B := (2:ℝ)^d
        let δ := 1/(2:ℝ)^(200*d)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
          ∀ ⦃z : ℕ → ℝ⦄ ⦃n : ℕ⦄, turnNear S 0 (u*k) (δ*L*u) (linePath w) z n →
            ∃ y m, turnNear S 0 (u*k) (2*δ*L*u) (linePath w) y m ∧
              BestPath (y '' Set.Iic m) (fee (linePath w) id 0) y m ∧
              (∀ i ≤ m, y i ∈ z '' Set.Iic n) ∧ m ≤ n ∧ (n:ℝ)-m ≤ ε*L*t ∧
              ∀ M : ℕ, 0 < M → M ≤ slideSpan (17*d) →
                ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
                  BestPath S (fee (linePath w) id 0) x j →
                  ((sparseRiseBad (linePath w) D F b (A/t^4) (s/t^2)
                    (A/t^4+4096*(B^72/t^4)) (B^120/t^2) (1/(B*t^2))
                    (longSpan (17*d)) M x j y m).card:ℝ) ≤ ε*L*t := by
  let C := 64*(2+4*A^2/s)+2
  have hC : 1 ≤ C := by
    unfold C
    linarith only [show 0 < 4*A^2/s by positivity]
  obtain ⟨K,hK,h⟩ := stable_sparse_rate hR (half_pos hq) (zero_lt_one.trans_le hC)
  have hg := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [h,stable_ramp_prune hR hA hs (half_pos hε) (half_pos hq),fine_length,
    hg.eventually_ge_atTop (8*C),hg.eventually_ge_atTop (A+4096),
    hg.eventually_ge_atTop ((K+2)/(ε/2))] with d hd hr hspan hc ha hε'
  filter_upwards [hd,hr,stable_large_scale.eventually_ge_atTop (2^(70*d)),self_mem_nhdsWithin]
    with u hd hr ht hu k hk hl hR'
  change 0 < u at hu
  intro L t S D F b B δ
  have ht' : 0 < t := by unfold t; positivity
  obtain ⟨hF,hsep,hroom,hU⟩ := sparse_rise_room hC hA ht' hc ha
  obtain ⟨E,hE,he⟩ := hd hu k hk hl hR'
  obtain ⟨G,hG,hg⟩ := hr k hk hl hR'
  refine ⟨E ∪ G,(measureReal_union_le _ _).trans ((add_le_add hE hG).trans_eq (add_halves q)),?_⟩
  intro w hw z n hz
  obtain ⟨y,m,hy,ho,hsub,hm',hloss,hh⟩ := hg w (fun h => hw (Or.inr h)) hz
  refine ⟨y,m,hy,ho,hsub,hm',hloss.trans (by gcongr; linarith),?_⟩
  intro M hM hM' x j hx hb
  have hh' := hh M hM hM' hx hb
  have hv := he w (fun h => hw (Or.inl h)) hx hb
  have hlt := sparseRiseBad_le (W:=linePath w) (D:=D) (H:=2^(2*d)/t^4) (A:=A/t^4) (s:=s/t^2) (Y:=B^120/t^2)
    hx hy.1 hu (by positivity) (fine_interval hC ht' d) hF hsep hroom hU (longSpan (17*d)) M
  refine (Nat.cast_le.mpr hlt).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_ofNat]
  have hcnt := sparse_rise_budget hK (half_pos hε) hl ht hspan hε'
  refine (add_le_add hh' ((mul_le_mul_of_nonneg_left (add_le_add hv le_rfl)
    (by positivity)).trans hcnt)).trans_eq ?_
  ring

end OracleCount.GridCone
