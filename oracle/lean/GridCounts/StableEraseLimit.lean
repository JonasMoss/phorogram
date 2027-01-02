module
public import GridCounts.StableEraseTransfer
public import GridCounts.StableShell
import Mathlib.Tactic

/-! # Few failed shifts per site on average

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The bound after summation over all sites and all shifts is independent
of the number of shifts and of the strip height in natural units.
Both parameters must be fixed before taking the mesh small.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def eraseEvent (k : ℕ) (u H z : ℝ) (a : ℕ) : Set (Path × Path) :=
  {p | eraseFail (latticeSites 0 u) 0 (u*k) z H ((a+1:ℕ)*(3*H)) (linePath p)}

theorem measurableSet_eraseEvent (k : ℕ) {u : ℝ} (hu : 0 < u) (H z : ℝ) (a : ℕ) :
    MeasurableSet (eraseEvent k u H z a) :=
  measurableSet_eraseFail (X:=linePath) (sampleSites_finite _ _ _ hu)
    (fun _ _ => by unfold linePath; fun_prop) _ _ _

theorem stable_erase :
    ∃ C > (0:ℝ), ∀ A > (0:ℝ), ∀ n : ℕ, 0 < n →
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
        let t := (1/u)^((1:ℝ)/5)
        ∑ z ∈ stableGrid k hu, ∑ a : Fin n, lineLaw.real (eraseEvent k u (A/t^4) z a.val) ≤
          C*((k:ℝ)*u)*t := by
  obtain ⟨B,hB,hmean⟩ := stable_mean
  refine ⟨exp 1*B+1,by positivity,?_⟩
  intro A hA n hn
  let D := (n:ℝ)*(3*A)
  have hD : 0 < D := by unfold D; positivity
  have hz := stable_large_scale.eventually_ge_atTop (64*n*(20*D)^4)
  filter_upwards [hmean,hz,stable_large_scale.eventually_ge_atTop 1,
    stable_large_scale.eventually_ge_atTop (40*D^2)] with u hm htD ht ha hu k hk hl t
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hut := (jump_units hu (show t = _ from rfl)).1
  let F := fun z => {p | splitUsed (latticeSites 0 u) 0 (u*k) z (linePath p)}
  have hf (z) : MeasurableSet (F z) := measurableSet_splitUsed (W := linePath)
    (sampleSites_finite 0 0 (u*k) hu) (fun _ _ => by unfold linePath; fun_prop) z
  have hc := stable_charge hk hu hf fun _ _ h _ _ h₀ hk' hbest =>
    h (hbest.route h₀ hk') hbest
  have h₁ := mul_le_mul_of_nonneg_left (hc.trans (hm k hk hl)) (exp_pos 1).le
  have hscale : (n:ℝ)*(3*(A/t^4)) ≤ D/t^4 := by unfold D; exact le_of_eq (by ring)
  have h₂ : (n:ℝ)*(64*(20*D)^4/t^2) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    change 64*(n:ℝ)*(20*D)^4 ≤ t at htD
    linarith only [htD,le_self_pow₀ (show 1 ≤ t from ht) (by decide : 2 ≠ 0)]
  let T := 32*u^2/(1/(20*D*t))^4
  have h₃ : ((stableGrid k hu).card:ℝ)*T ≤ 64*(20*D)^4/t^2*((k:ℝ)*u)*t :=
    (mul_le_mul_of_nonneg_right (stableGrid_card k hu) (by unfold T; positivity)).trans
      (stable_scale_tail hD hu ht hut hk)
  have h₄ : ((stableGrid k hu).card:ℝ)*(n*T) ≤ ((k:ℝ)*u)*t := by
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) h₂) ht'.le
  have h z := eraseFail_sum k hu (H:=A/t^4) (B:=1/(20*D*t)) (by positivity) (by positivity)
    (by positivity) hscale (stable_cutoff hD hu ht hut ha) z
  refine (Finset.sum_le_sum (s:=stableGrid k hu) fun z _ => h z).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  exact (add_le_add h₁ h₄).trans_eq (by unfold t; ring)

end OracleCount.GridCone
