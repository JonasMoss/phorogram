module
public import GridCounts.StableBlockRecurrence
public import GridCounts.StableBlockScale
public import GridCounts.StableBlockTail
import Mathlib.Tactic

/-! # Uniform control of nonempty blocks with no later clear block

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix the strip height coefficient and the cap on the contact count
first. The shift and trial counts then work on every sufficiently
fine mesh and on every window of length at least one.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_levels {K A ε q : ℝ} (hK : 0 < K) (hA : 0 < A)
    (hε : 0 < ε) (hq : 0 < q) {d : ℕ} (hd : 0 < d) (hdK : (d:ℝ) ≤ K) (B : ℕ) :
    ∃ J n : ℕ, 0 < J ∧ 0 < n ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u,
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → ∀ D : ℝ,
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let P : BlockSpec := ⟨u,hu,A/t^4,D,d,J,n,B,K*t⟩
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
            BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
            (∑ r ∈ range B, ((P.level (linePath p) x j (r+1)).card:ℝ)) ≤ ε*L*t := by
  obtain ⟨C,hC,hmean⟩ := stable_mean
  have hF : 0 < BlockSpec.factor K C B := by unfold BlockSpec.factor; positivity
  obtain ⟨J,n,hJ,hn,T,_,hscale⟩ := block_scale hK hF
    (show 0 < q*ε/d by positivity) B
  let G := n*(3*A)
  have hG : 0 < G := by unfold G; positivity
  refine ⟨J,n,hJ,hn,?_⟩
  filter_upwards [stable_large_scale.eventually_ge_atTop 1,
    stable_large_scale.eventually_ge_atTop T,
    stable_large_scale.eventually_ge_atTop (40*G^2),
    stable_large_scale.eventually_ge_atTop (64*n*(20*G)^4),hmean]
      with u ht hT ha htail hm hu k hk hl D
  intro L t P
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have htail' : 64*(20*G)^4/t^2 ≤ 1/(n:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (show 64*(20*G)^4*n = 64*n*(20*G)^4 by ring).trans_le
      (htail.trans (le_self_pow₀ ht (by decide : 2 ≠ 0)))
  have hsz : P.n*(3*P.H) ≤ G/t^4 := by
    change (n:ℝ)*(3*(A/t^4)) ≤ n*(3*A)/t^4
    exact le_of_eq (by ring)
  have hH : 0 < P.H := by change 0 < A/t^4; positivity
  have hrec := BlockSpec.mass_recurrence ht (jump_units hu rfl).1 hH hn hG hsz ha htail'
    hk (hm k hk hl) hC hK hd hdK rfl hJ
  have hs := hscale L t hl hT (fun r => P.mass k r P.H) (P.mass_zero k) hrec
  have hL : 0 < L := zero_lt_one.trans_le hl
  refine BlockSpec.levels_tail (P := P) (k := k) (b := ε*L*t) (by positivity) ?_
  exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d)).trans_eq (by field_simp)

end OracleCount.GridCone
