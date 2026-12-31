module
public import GridCounts.StableTollSwitchProb
public import GridCounts.StableTollForce
import Mathlib.Tactic

/-! # Uniform control of selected prefix disputes

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix the fee and the rule before the sample. The mesh and savings
thresholds are independent of both choices.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def tollForceTest (S : Set ℝ) (l r s R v γ : ℝ) (rule : ℝ → Finset ℝ → ℝ)
    (W : ℝ → ℝ) (N : Finset ℝ) : Prop :=
  ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S l r x j → BestPath S (fee W id 0) x j →
    ∀ i k : ℕ, i+2 ≤ k → k ≤ j → x (i+1)-x i ≤ s → x (i+2)-x (i+1) ≤ s →
      R ≤ |W (x (i+1)) - splitChord W (x (i+1)) (x i) (x (i+2))| →
      (¬ visitAvoid S l r (x (i+2)) 0 (6*s*R) W) →
      rule (x (i+1)) ((Finset.Icc (i+2) j).image x) = x k →
      tollGain S l x (fee W id v) k - tollGain S l x (fee W id v) i ≤ γ →
      x (i+1) ∉ N → ¬ visitAvoid S l (x k) (x (i+1)) v γ W

theorem stable_toll_force {a B ε q : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ g > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
      ∀ v : ℝ, ∀ rule : ℝ → Finset ℝ → ℝ,
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∃ N : Finset ℝ,
        (N.card:ℝ) ≤ ε*((k:ℝ)*u)*t ∧ tollForceTest (latticeSites 0 u) 0 (u*k)
          (B/t^2) (a/t^4) v (g/t^6) rule (linePath p) N := by
  obtain ⟨C,hC,h⟩ := stable_visit_mandatory
  obtain ⟨n,hn⟩ := exists_nat_gt (exp 1*C/(q/2*(ε/2)/2))
  have hn' : 0 < n := Nat.cast_pos.mp (lt_trans (by positivity) hn)
  have h₁ : exp 1*C*(1/n) ≤ q/2*(ε/2)/2 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact ((div_lt_iff₀' (by positivity)).mp hn).le
  have hz := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    stable_large_scale).const_div_atTop (64*(20*a)^4)
  let g := a^2/(4*n*B)
  have hg : 0 < g := by unfold g; positivity
  refine ⟨g,hg,?_⟩
  filter_upwards [h,stable_large_scale.eventually_ge_atTop 1,
    stable_large_scale.eventually_ge_atTop (40*a^2),
    hz.eventually (gt_mem_nhds (show 0 < q/2*(ε/2)/2 by positivity)),self_mem_nhdsWithin]
    with u hm ht hb hh hu k hk hl v rule t
  change 0 < u at hu
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have h₂ : 64*(20*a)^4/t^2 < q/2*(ε/2)/2 := hh
  let S := latticeSites 0 u
  let R := a/t^4
  let γ := g/t^6
  have hR : 0 < R := by unfold R; positivity
  have hs := sampleSites_finite 0 0 (u*k) hu
  let F (σ z : ℝ) := {p | tollSwitch S 0 (u*k) z (B/t^2) R v γ (-(σ*(R/n))) n rule (linePath p)}
  let N (σ : ℝ) := activeSites k hu (F σ)
  let E (σ : ℝ) := {p | ε/2*((k:ℝ)*u)*t < ((N σ p).card:ℝ)}
  have hcost : 2*γ*(B/t^2) < R/n*R := by
    unfold γ g R
    field_simp
    norm_num
  have h5 := (jump_units hu (show t = _ from rfl)).1
  have he (σ : ℝ) (hσ : |σ| = 1) : lineLaw.real (E σ) ≤ q/2 := by
    refine activeSites_tail k hu (by positivity) (fun z => measurableSet_tollSwitch
      (Y:=linePath) hs (fun _ _ => by unfold linePath; fun_prop) z _ _ _ _ _ _ _) ?_
    have hd : n*|-(σ*(R/n))| ≤ R := by
      rw [abs_neg,abs_mul,hσ,one_mul,abs_of_pos (by positivity : 0 < R/n),
        mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    have hh : exp 1*C*(1/n)+64*(20*a)^4/t^2 ≤ q/2*(ε/2) := by linarith only [h₁,h₂]
    refine (stable_scale (η:=1/n) ha hu ht h5 hk (by positivity)
      (show ∑ z ∈ stableGrid k hu, lineLaw.real {p | ¬ visitAvoid (latticeSites 0 u) 0 (u*k)
        z 0 0 (linePath p)} ≤ C*((k:ℝ)*u)*t by
          simpa [linePrice,t] using hm hu k hk hl 0 (by simp) 0 le_rfl) ?_).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh (zero_le_one.trans hl)) ht'.le).trans_eq (by ring))
    intro z
    rw [← mul_div_assoc,mul_one]
    exact toll_switch_prob k hu hR (by positivity) hn' hd (stable_cutoff ha hu ht h5 hb) z (B/t^2) rule
  let Z := {p | ¬ uniqueFirst S (fee (linePath p) id 0)}
  have hZ : lineLaw.real Z = 0 := by
    have hc : S.Countable := Set.countable_range _
    rw [measureReal_def,show lineLaw Z = 0 from ae_iff.mp (uniqueFirst_ae hc 0),ENNReal.toReal_zero]
  refine ⟨Z ∪ (E 1 ∪ E (-1)),(measureReal_union_le _ _).trans ?_,?_⟩
  · rw [hZ,zero_add]
    exact (measureReal_union_le _ _).trans
      ((add_le_add (he 1 (by simp)) (he (-1) (by simp))).trans_eq (add_halves q))
  intro p hp'
  have hf : uniqueFirst S (fee (linePath p) id 0) := by
    exact @Classical.byContradiction (uniqueFirst S (fee (linePath p) id 0)) (not_or.mp hp').1
  have hp := (not_or.mp hp').2
  obtain ⟨h₃,h₄⟩ := not_or.mp (show ¬(p ∈ E 1 ∨ p ∈ E (-1)) from hp)
  refine ⟨N 1 p ∪ N (-1) p,?_,?_⟩
  · have hle (σ : ℝ) (hh : p ∉ E σ) :
        ((N σ p).card:ℝ) ≤ ε/2*((k:ℝ)*u)*t := le_of_not_gt hh
    refine (Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    exact (add_le_add (hle 1 h₃) (hle (-1) h₄)).trans_eq (by ring)
  intro x j hx ox i b hi hj hw hw' hturn hm hb hg hno ha'
  have hm' : x (i+1) ∈ stableGrid k hu := hs.mem_toFinset.mpr (hx.site (by omega))
  have hmem (σ : ℝ) (hσ : |σ| = 1)
      (he : R ≤ σ*(linePath p (x (i+1)) - splitChord (linePath p) (x (i+1)) (x i) (x (i+2)))) :
      x (i+1) ∈ N σ p := Finset.mem_filter.mpr ⟨hm',hx.toll_force hs ox hf hi hj hw hw'
        hσ hR (by positivity) hn' hcost he hm hb hg ha'⟩
  rw [le_abs] at hturn
  apply hno
  rcases hturn with h|h
  · exact Finset.mem_union_left _ (hmem 1 (by simp) (by rwa [one_mul]))
  exact Finset.mem_union_right _ (hmem (-1) (by simp) (by rw [neg_one_mul]; exact h))

end OracleCount.GridCone
