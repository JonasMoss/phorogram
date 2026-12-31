module
public import GridCounts.StablePinPair
import Mathlib.Tactic

/-! # The symmetric cost response with all wide endpoints prescribed

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For every fixed width cutoff the constrained gain is uniformly
small compared with the price times the natural count scale. This
estimate holds on a single event for all small prices of both signs.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_pin_price {R ε q : ℝ} (hR : 1 ≤ R) (B : ℝ) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ,
      0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R →
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*n) x j →
            BestPath S (fee (linePath p) id 0) x j →
            ∀ h : ℝ, 0 ≤ h → h ≤ a →
            let F := pinValue S 0 (u*n) (linePath p) (B/t^2) x j
            let v := linePrice u h
            2*lineZeroMin n u p - (F (-v) + F v) ≤ v*(ε*L*t) := by
  obtain ⟨δ,hδ,hs⟩ := stable_pin hR B (half_pos hε) (half_pos hq)
  obtain ⟨K,hK,hk⟩ := stable_negative_count hR (half_pos hq)
  refine ⟨min (1/2) (δ/(2*K)),lt_min (by norm_num) (by positivity),?_⟩
  filter_upwards [hs,hk,self_mem_nhdsWithin] with u hs hk hu n hn hl hr
  change 0 < u at hu
  intro L t S
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := hs n hn hl hr
  obtain ⟨F,hF,hf⟩ := hk n hn hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves q)),?_⟩
  intro p hp x j hx hb h hh ha P v
  have hv : 0 ≤ v := by unfold v linePrice; positivity
  obtain ⟨hhalf,hsmall⟩ := le_min_iff.mp ha
  have hd : 2*v*lineBins n u (-1) p ≤ δ*L*u := by
    refine (mul_le_mul_of_nonneg_left (hf p (fun h => hp (Or.inr h)))
      (mul_nonneg (by norm_num) hv)).trans ?_
    have h₀ := (le_div_iff₀ (by positivity)).mp hsmall
    have h₁ := mul_le_mul_of_nonneg_right (h₀.trans (le_mul_of_one_le_right hδ.le hl)) hu.le
    change 2*(h*(u^3)^((2:ℝ)/5))*(K*t) ≤ _
    have h₂ := (jump_units hu (show t = _ from rfl)).2.1
    unfold L
    linear_combination h₁ + 2*h*K*h₂
  obtain ⟨y,b,z,c,hy,hz,py,pz,ey,ez⟩ := hx.pin_pair hn hu hh hhalf hb (B/t^2)
  have hcount {w : ℕ → ℝ} {m : ℕ}
      (hw : turnNear S 0 (u*n) (δ*L*u) (linePath p) w m) (pw : pinsWide (B/t^2) x j w m) :
      |(m:ℝ)-j| ≤ ε/2*L*t := by
    rw [hx.count_missing hw.1]
    have hc := he p (fun h => hp (Or.inl h)) hx hb hw pw
    exact (abs_sub _ _).trans (by rw [Nat.abs_cast,Nat.abs_cast,add_comm]; exact hc)
  have hbc : (b:ℝ)-c ≤ ε*L*t := by
    linarith only [(abs_le.mp (hcount (hy.mono hd) py)).2,
      (abs_le.mp (hcount (hz.mono hd) pz)).1]
  have hy' := hb.best y b (hy.1.left.trans hx.left.symm) (hy.1.right.trans hx.right.symm)
    hy.1.mem hy.1.inc
  have hz' := hb.best z c (hz.1.left.trans hx.left.symm) (hz.1.right.trans hx.right.symm)
    hz.1.mem hz.1.inc
  have hm : pathCost (fee (linePath p) id 0) x 0 j = lineZeroMin n u p :=
    hx.optimum_cost (sampleSites_finite _ _ _ hu) hb
  change pathCost (fee (linePath p) id (-v)) y 0 b = P (-v) at ey
  change pathCost (fee (linePath p) id v) z 0 c = P v at ez
  rw [fee_path_price] at ey ez
  linarith only [hm,hy',hz',ey,ez,mul_le_mul_of_nonneg_left hbc hv]

end OracleCount.GridCone
