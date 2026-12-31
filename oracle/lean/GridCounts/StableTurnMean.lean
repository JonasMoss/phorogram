module
public import GridCounts.StableShell
public import GridCounts.StableTurnTransfer
import Mathlib.Tactic

/-! # Few disputed turns at fixed microscopic cost

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The same signed event tests all pairs of near optima. We use a
fixed number n of translations on each fine mesh. This tolerates a
loss proportional to the natural cost of one bin.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u a B σ g ε q : ℝ} {n k : ℕ}

def turnEvent (k : ℕ) (u s R σ γ z : ℝ) : Set (Path × Path) :=
  {p | disputedTurn (latticeSites 0 u) 0 (u*k) z s R σ γ (linePath p)}

theorem measurableSet_turnEvent (k : ℕ) (hu : 0 < u) (s R σ γ z : ℝ) :
    MeasurableSet (turnEvent k u s R σ γ z) :=
  measurableSet_disputedTurn (W := linePath) (sampleSites_finite 0 0 (u*k) hu)
    (fun _ _ => by unfold linePath; fun_prop) z s R σ γ

theorem turnEvent_sum :
    ∃ C > (0:ℝ), ∀ a > (0:ℝ), ∀ B > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u,
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → ∀ n : ℕ, 0 < n → ∀ σ : ℝ, |σ| = 1 →
      let t := (1/u)^((1:ℝ)/5)
      let g := a^2/(4*n*B)
      ∑ z ∈ stableGrid k hu, lineLaw.real (turnEvent k u (B/t^2) (a/t^4) σ (g/t^6) z) ≤
        (C*(1/n) + 64*(20*a)^4/t^2)*((k:ℝ)*u)*t := by
  obtain ⟨C,hC,hmean⟩ := stable_mean
  refine ⟨exp 1*C,by positivity,?_⟩
  intro a ha B hB
  filter_upwards [stable_large_scale.eventually_ge_atTop 1,
    stable_large_scale.eventually_ge_atTop (40*a^2),hmean] with u ht hb hm hu k hk hl n hn σ hσ
  let t := (1/u)^((1:ℝ)/5)
  have ht' : 0 < t := zero_lt_one.trans_le ht
  let g := a^2/(4*n*B)
  have hcost : 2*(g/t^6)*(B/t^2) < (a/t^4)/n*(a/t^4) := by
    unfold g
    field_simp
    norm_num
  let F := fun z => {p | splitUsed (latticeSites 0 u) 0 (u*k) z (linePath p)}
  have hf (z) : MeasurableSet (F z) := measurableSet_splitUsed (W := linePath)
    (sampleSites_finite 0 0 (u*k) hu) (fun _ _ => by unfold linePath; fun_prop) z
  have hc := stable_charge hk hu hf fun _ _ h _ _ h₀ hm hbest =>
    h (hbest.route h₀ hm) hbest
  have h5 := (jump_units hu (show t = _ from rfl)).1
  refine stable_scale (η := 1/n) ha hu ht h5 hk (by positivity) (hc.trans (hm k hk hl)) ?_
  intro z
  rw [← mul_div_assoc,mul_one]
  exact disputedTurn_prob k hu (by positivity) (by positivity) hn hσ
    (by unfold g; positivity) (by positivity) hcost (stable_cutoff ha hu ht h5 hb) z

theorem turnEvent_small (ha : 0 < a) (hB : 0 < B) (hε : 0 < ε) (hq : 0 < q) :
    ∃ g > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → ∀ σ : ℝ, |σ| = 1 →
      let t := (1/u)^((1:ℝ)/5)
      let E := turnEvent k u (B/t^2) (a/t^4) σ (g/t^6)
      lineLaw.real {p | ε*((k:ℝ)*u)*t < ((activeSites k hu E p).card:ℝ)} ≤ q := by
  obtain ⟨C,hC,h⟩ := turnEvent_sum
  obtain ⟨n,hn⟩ := exists_nat_gt (C/(q*ε/2))
  have hn' : 0 < n := Nat.cast_pos.mp (lt_trans (by positivity) hn)
  have h₁ : C*(1/n) ≤ q*ε/2 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact ((div_lt_iff₀' (by positivity)).mp hn).le
  have hz := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    stable_large_scale).const_div_atTop (64*(20*a)^4)
  refine ⟨a^2/(4*n*B),by positivity,?_⟩
  filter_upwards [h a ha B hB,hz.eventually (gt_mem_nhds (show 0 < q*ε/2 by positivity))]
    with u hsum hh hu k hk hl σ hσ
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  have h₂ : 64*(20*a)^4/t^2 < q*ε/2 := hh
  have hm : C*(1/n) + 64*(20*a)^4/t^2 ≤ q*ε := by linarith only [h₁,h₂]
  refine activeSites_tail k hu (by positivity) (measurableSet_turnEvent k hu _ _ _ _) ?_
  exact (hsum hu k hk hl n hn' σ hσ).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (zero_le_one.trans hl)) ht.le).trans_eq (by unfold t; ring))

end OracleCount.GridCone
