module
public import GridCounts.StableRimMovePack
public import GridCounts.StableShell
import Mathlib.Tactic

/-! # Paying for translated contacts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A fixed optimum pays for the translated event by its selected knots and its sites in the enlarged strip. The latter contribution is zero when its size exceeds the prescribed budget.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem rimTarget_charge {k : ℕ} {u B : ℝ} (hk : 0 < k) (hu : 0 < u)
    (s H : ℝ) (hB : 0 ≤ B) (sel : RimChoice := rimFull) :
    ∑ z ∈ stableGrid k hu, lineLaw.real {p | rimTarget hu (u*k) s H B z (linePath p) sel} ≤
      (∫ p, (lineBins k u 0 p:ℝ) ∂lineLaw) + 1 + B := by
  let F := fun z => {p | rimTarget hu (u*k) s H B z (linePath p) sel}
  have hf (z) : MeasurableSet (F z) := measurableSet_rimTarget hu
    (W:=linePath) (fun _ _ => by unfold linePath; fun_prop) _ _ _ _ sel
  let f (z : ℝ) := (F z).indicator (fun _ => (1:ℝ))
  have hi (z : ℝ) (_ : z ∈ stableGrid k hu) : Integrable (f z) lineLaw :=
    (integrable_const _).indicator (hf z)
  have hpoint (p) : ∑ z ∈ stableGrid k hu, f z p ≤ (lineBins k u 0 p:ℝ) + (1+B) := by
    obtain ⟨x,h₀,hk',hx⟩ := lineBins_attained hk hu 0 p
    rw [show linePrice u 0 = 0 by simp [linePrice]] at hx
    let j := lineBins k u 0 p
    let U := rimPool hu s H (linePath p) (sel.1 (routeEdges x j))
    let V := U.filter fun _ => (U.card:ℝ) ≤ B
    have hv : (V.card:ℝ) ≤ B := by
      by_cases h : (U.card:ℝ) ≤ B
      · exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans h
      · simpa [V,h] using hB
    have hsub : (stableGrid k hu).filter (fun z => p ∈ F z) ⊆
        (Finset.range (j+1)).image x ∪ V := by
      intro z hz
      rcases (Finset.mem_filter.mp hz).2 (hx.route h₀ hk') hx with ⟨i,hi,he⟩|h
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr h)
    have hcount := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le _))
    rw [Finset.card_range] at hcount
    simp only [f,Set.indicator,Finset.sum_boole]
    refine (Nat.cast_le.mpr hcount).trans ?_
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_assoc]
    exact add_le_add le_rfl (add_le_add le_rfl hv)
  have hb := integral_mono (integrable_finsetSum _ hi)
    ((integrable_lineBins hk hu 0).add (integrable_const (1+B))) hpoint
  rw [integral_finsetSum _ hi,integral_add' (integrable_lineBins hk hu 0) (integrable_const _),
    integral_const,probReal_univ,one_smul,← add_assoc] at hb
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun z _ =>
    (integral_indicator_one (μ := lineLaw) (hf z)).symm)) hb


theorem rimSource_sum_selected {K : ℝ} (hK : 0 < K) :
    ∃ C > (0:ℝ), ∀ A > (0:ℝ), ∀ n : ℕ, 0 < n →
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → ∀ s : ℝ, ∀ sel : RimChoice,
        let t := (1/u)^((1:ℝ)/5)
        let H := A/t^4
        let H' := ((1+3*(n:ℝ))*A)/t^4
        (n:ℝ)*(∑ z ∈ stableGrid k hu, lineLaw.real
          {p | rimSource hu (u*k) s H H' (K*t) z (linePath p) sel}) ≤ C*((k:ℝ)*u)*t := by
  obtain ⟨B,hB,hmean⟩ := stable_mean
  refine ⟨exp 1*(B+K)+1,by positivity,?_⟩
  intro A hA n hn
  let D := (n:ℝ)*(3*A)
  have hD : 0 < D := by unfold D; positivity
  have hz := stable_large_scale.eventually_ge_atTop (64*n*(20*D)^4)
  filter_upwards [hmean,hz,stable_large_scale.eventually_ge_atTop 1,
    stable_large_scale.eventually_ge_atTop (40*D^2)] with u hm htD ht ha hu k hk hl s sel t H H'
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hut := (jump_units hu (show t = _ from rfl)).1
  have hc := (rimTarget_charge hk hu s H' (show 0 ≤ K*t by positivity) sel).trans
    (add_le_add (hm k hk hl) (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hK.le hl) ht'.le))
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
  have hh : H+D/t^4 ≤ H' := by
    unfold H H' D
    exact le_of_eq (by ring)
  have h z := rimSource_prob (s:=s) (B:=K*t) k hu
    (show 0 < H by unfold H; positivity) (by positivity) (by positivity)
    hscale hh (stable_cutoff hD hu ht hut ha) z sel
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s:=stableGrid k hu) fun z _ => h z).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hc (exp_pos 1).le) h₄).trans_eq (by ring)

theorem rimSource_sum {K : ℝ} (hK : 0 < K) :
    ∃ C > (0:ℝ), ∀ A > (0:ℝ), ∀ n : ℕ, 0 < n →
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → ∀ s : ℝ,
        let t := (1/u)^((1:ℝ)/5)
        let H := A/t^4
        let H' := ((1+3*(n:ℝ))*A)/t^4
        (n:ℝ)*(∑ z ∈ stableGrid k hu, lineLaw.real
          {p | rimSource hu (u*k) s H H' (K*t) z (linePath p)}) ≤ C*((k:ℝ)*u)*t := by
  obtain ⟨C,hC,h⟩ := rimSource_sum_selected hK
  refine ⟨C,hC,fun A hA n hn => ?_⟩
  filter_upwards [h A hA n hn] with u hu hu' k hk hl s
  exact hu hu' k hk hl s rimFull

end OracleCount.GridCone
