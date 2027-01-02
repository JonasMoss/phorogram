module
public import GridCounts.StableVisitSwitchProb
import Mathlib.Tactic

/-! # Uniform control of disputed turns at an assigned signed price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the number of translations before the mesh. For each price
one exceptional set of sites covers all regular disputed turns on all
near routes for that price. Both signs of the chord error are covered.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


/-- At every nonexceptional regular interior turn of any near route,
every route in the same cost allowance uses that site. -/
def visitTurnCover (S : Set ℝ) (l r v s R γ : ℝ) (W : ℝ → ℝ) (N : Finset ℝ) : Prop :=
  ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S l r x j →
    (∀ ⦃y m⦄, Route S l r y m →
      pathCost (fee W id v) x 0 j ≤ pathCost (fee W id v) y 0 m + γ) →
    ∀ i : ℕ, i+2 ≤ j → x (i+1)-x i ≤ s →
      R ≤ |W (x (i+1)) - splitChord W (x (i+1)) (x i) (x (i+2))| →
      x (i+1) ∉ N → ¬ visitAvoid S l r (x (i+1)) v γ W

theorem stable_visit_signed_turns {a B ε q : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ g > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
      ∀ β : ℝ, |β| ≤ 1 →
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∃ N : Finset ℝ,
        (N.card:ℝ) ≤ ε*((k:ℝ)*u)*t ∧ visitTurnCover (latticeSites 0 u) 0 (u*k)
          (linePrice u β) (B/t^2) (a/t^4) (g/t^6) (linePath p) N := by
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
    with u hm ht hb hh hu k hk hl β hβ t
  change 0 < u at hu
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have h₂ : 64*(20*a)^4/t^2 < q/2*(ε/2)/2 := hh
  let v := linePrice u β
  let S := latticeSites 0 u
  let R := a/t^4
  let γ := g/t^6
  have hR : 0 < R := by unfold R; positivity
  have hγ : 0 < γ := by unfold γ; positivity
  have hs := sampleSites_finite 0 0 (u*k) hu
  let F (σ z : ℝ) := {p | visitSwitch S 0 (u*k) z v γ (-(σ*(R/n))) n (linePath p)}
  let N (σ : ℝ) := activeSites k hu (F σ)
  let E (σ : ℝ) := {p | ε/2*((k:ℝ)*u)*t < ((N σ p).card:ℝ)}
  have hcost : 2*γ*(B/t^2) < R/n*R := by
    unfold γ g R
    field_simp
    norm_num
  have h5 := (jump_units hu (show t = _ from rfl)).1
  have he (σ : ℝ) (hσ : |σ| = 1) : lineLaw.real (E σ) ≤ q/2 := by
    refine activeSites_tail k hu (by positivity) (fun z => measurableSet_visitSwitch
      (Y:=linePath) hs (fun _ _ => by unfold linePath; fun_prop) z _ _ _ _) ?_
    have hd : n*|-(σ*(R/n))| ≤ R := by
      rw [abs_neg,abs_mul,hσ,one_mul,abs_of_pos (by positivity : 0 < R/n),
        mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    have hh : exp 1*C*(1/n)+64*(20*a)^4/t^2 ≤ q/2*(ε/2) := by linarith only [h₁,h₂]
    refine (stable_scale (η:=1/n) ha hu ht h5 hk (by positivity)
      (hm hu k hk hl β hβ γ hγ.le) ?_).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh (zero_le_one.trans hl)) ht'.le).trans_eq (by ring))
    intro z
    rw [← mul_div_assoc,mul_one]
    exact visit_switch_prob k hu hR (by positivity) hn' hd (stable_cutoff ha hu ht h5 hb) z
  refine ⟨E 1 ∪ E (-1),(measureReal_union_le _ _).trans
    ((add_le_add (he 1 (by simp)) (he (-1) (by simp))).trans_eq (add_halves q)),?_⟩
  intro p hp
  obtain ⟨h₃,h₄⟩ := not_or.mp (show ¬(p ∈ E 1 ∨ p ∈ E (-1)) from hp)
  refine ⟨N 1 p ∪ N (-1) p,?_,?_⟩
  · have hle (σ : ℝ) (hh : p ∉ E σ) :
        ((N σ p).card:ℝ) ≤ ε/2*((k:ℝ)*u)*t := le_of_not_gt hh
    refine (Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    exact (add_le_add (hle 1 h₃) (hle (-1) h₄)).trans_eq (by ring)
  intro x j hx hc i hi hw hturn hno ha'
  have hm : x (i+1) ∈ stableGrid k hu := hs.mem_toFinset.mpr (hx.site (by omega))
  have hmem (σ : ℝ) (hσ : |σ| = 1)
      (he : R ≤ σ*(linePath p (x (i+1)) - splitChord (linePath p) (x (i+1)) (x i) (x (i+2)))) :
      x (i+1) ∈ N σ p := Finset.mem_filter.mpr ⟨hm,hx.visit_switch hs hi rfl hw hσ hR
        (by positivity) hn' hcost he hc ha'⟩
  rw [le_abs] at hturn
  apply hno
  rcases hturn with h|h
  · exact Finset.mem_union_left _ (hmem 1 (by simp) (by rwa [one_mul]))
  exact Finset.mem_union_right _ (hmem (-1) (by simp) (by rw [neg_one_mul]; exact h))

end OracleCount.GridCone
