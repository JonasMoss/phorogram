module
public import GridCounts.StableWide
public import GridCounts.StableShell
import Mathlib.Tactic

/-! # Counting exceptions to compulsory selection at wide turns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Allow a fixed fraction of the natural count at the turn scale.
The resulting tolerance is proportional to the square of the turn
times the width floor, with no square-root loss.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def wideOutside (S : Set ℝ) (l r T b γ : ℝ) (W : ℝ → ℝ) (U : Finset ℝ) : Prop :=
  ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, turnNear S l r γ W x j → turnNear S l r γ W y m →
    ∀ i : ℕ, i+2 ≤ j → b ≤ x (i+1)-x i → b ≤ x (i+2)-x (i+1) →
      T ≤ |edgeTurn W (x i) (x (i+1)) (x (i+2))| →
      x (i+1) ∉ U → UsesSite y m (x (i+1))

theorem stable_wide_rate {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ T : ℝ, 0 < T → T ≤ 1 →
        let t := (1/u)^((1:ℝ)/5)
        ∀ b : ℝ, 0 < b → T*b ≤ 1/t^4 →
          ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
            ∃ U : Finset ℝ, (U.card:ℝ) ≤ ε/√T ∧
              wideOutside (latticeSites 0 u) 0 (u*k) T b (c*ε*T^2*b) (linePath p) U := by
  obtain ⟨C,hC,h⟩ := anchorUsed_sum R hR
  let D := exp 1*C/(q/8)
  let c := 1/(32*(D+1))
  have hD : 0 < D := by unfold D; positivity
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,fun {ε} hε hε' => ?_⟩
  let n := ⌈D/ε⌉₊
  have hn : D/ε ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : 0 < n := Nat.cast_pos.mp ((div_pos hD hε).trans_le hn)
  let g := c*ε
  have hg : 0 < g := mul_pos hc hε
  have hgn : g ≤ 1/(32*(n:ℝ)) := by
    have hu : (n:ℝ)*ε ≤ D+1 := by
      have hu := mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (div_pos hD hε).le).le hε.le
      rw [add_mul,div_mul_cancel₀ _ hε.ne',one_mul] at hu
      exact hu.trans (add_le_add le_rfl hε')
    unfold g c
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hu]
  have hz := (stable_large_scale.const_div_atTop (64*(20*1)^4)).mul_const R
  rw [zero_mul] at hz
  have hq' : 0 < q*ε/2 := by positivity
  filter_upwards [h,self_mem_nhdsWithin,stable_large_scale.eventually_ge_atTop 40,
    hz.eventually (ge_mem_nhds (show 0 < (q*ε/2)/4 by positivity))]
    with u h hu ht htail k hk hl hr T hT hT'
  change 0 < u at hu
  intro t b hb hTb
  have ht' : 1 ≤ t := by linarith
  have ht₀ := zero_lt_one.trans_le ht'
  have hut := (jump_units hu (show t = _ from rfl)).1
  let γ := g*T^2*b
  let A (σ z : ℝ) := {p | anchorWide (latticeSites 0 u) 0 (u*k) z T b σ γ (linePath p)}
  let E (σ : ℝ) := {p | ε/2/√T < ((activeSites k hu (A σ) p).card:ℝ)}
  have hcost : 4*γ < T*(T*b/4/n) := by
    refine lt_of_le_of_lt (b := 4*(1/(32*(n:ℝ))*T^2*b)) (by unfold γ; gcongr) ?_
    field_simp
    norm_num
  have hsmall := wide_cutoff hu ht hut hT hb hTb
  have htail' := wide_tail hu ht' hut hk hr htail
  have hs : 0 < √T := by positivity
  have h₀ : √T ≤ 1 := sqrt_le_one.mpr hT'
  have hE (σ : ℝ) (hσ : |σ| = 1) : lineLaw.real (E σ) ≤ q/2 := by
    have hm (z : ℝ) : MeasurableSet (A σ z) := measurableSet_anchorWide (W := linePath)
      (sampleSites_finite _ _ _ hu) (fun _ _ => by unfold linePath; fun_prop) z _ _ _ _
    refine activeSites_tail k hu (by positivity) hm ?_
    have hc := anchor_wide_compare k hu hT hb (by positivity) hn' hσ
      (show 0 ≤ γ by unfold γ; positivity) hcost hsmall
    refine (Finset.sum_le_sum (s := stableGrid k hu) (fun z _ => hc z)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (h hu k hk hl hr T hT hT') (by positivity))
      htail').trans ?_
    have h₁ : exp 1*C/n ≤ q*ε/8 := by
      rw [div_le_iff₀ (by positivity),mul_comm _ (n:ℝ)]
      have hn₀ : exp 1*C/(q*ε/8) ≤ (n:ℝ) := by
        refine le_trans (le_of_eq ?_) hn
        unfold D
        ring
      exact (div_le_iff₀ (by positivity)).mp hn₀
    calc
      _ ≤ (q*ε/8)/√T + (q*ε/2)/4/√T := by
        rw [show exp 1/n*(C/√T) = exp 1*C/n/√T by ring]
        exact add_le_add (div_le_div_of_nonneg_right h₁ hs.le)
          (le_div_self (by positivity) hs h₀)
      _ = q/2*(ε/2/√T) := by ring
  refine ⟨E 1 ∪ E (-1),(measureReal_union_le _ _).trans ((add_le_add
    (hE 1 (by simp)) (hE (-1) (by simp))).trans_eq (add_halves q)),?_⟩
  intro p hp
  refine ⟨activeSites k hu (A 1) p ∪ activeSites k hu (A (-1)) p,?_,?_⟩
  · refine ((Nat.cast_le (α := ℝ)).mpr (Finset.card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    have he (σ) (h : p ∉ E σ) : ((activeSites k hu (A σ) p).card:ℝ) ≤ ε/2/√T :=
      le_of_not_gt h
    exact (add_le_add (he _ (fun h => hp (Or.inl h))) (he _ (fun h => hp (Or.inr h)))).trans_eq
      (by ring)
  intro x y j m hx hy i hi h₁ h₂ h₃ h₄
  by_contra hn
  apply h₄
  have hz : x (i+1) ∈ stableGrid k hu :=
    (sampleSites_finite _ _ _ hu).mem_toFinset.mpr (hx.1.site (by omega))
  rcases le_abs.mp h₃ with hv|hv
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,
      ⟨x,j,hx,i,hi,rfl,h₁,h₂,by simpa using hv⟩,y,m,hy,hn⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,
      ⟨x,j,hx,i,hi,rfl,h₁,h₂,by simpa using hv⟩,y,m,hy,hn⟩)

theorem stable_wide_outside {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ g > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ T : ℝ, 0 < T → T ≤ 1 →
        let t := (1/u)^((1:ℝ)/5)
        ∀ b : ℝ, 0 < b → T*b ≤ 1/t^4 →
          ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
            ∃ U : Finset ℝ, (U.card:ℝ) ≤ ε/√T ∧
              wideOutside (latticeSites 0 u) 0 (u*k) T b (g*T^2*b) (linePath p) U := by
  obtain ⟨c,hc,h⟩ := stable_wide_rate hR hq
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  refine ⟨c*e,mul_pos hc he,?_⟩
  filter_upwards [h he (min_le_right _ _)] with u h k hk hl hr T hT ht t b hb hTb
  obtain ⟨E,hE,ha⟩ := h k hk hl hr T hT ht b hb hTb
  refine ⟨E,hE,fun p hp => ?_⟩
  obtain ⟨U,hU,hw⟩ := ha p hp
  exact ⟨U,hU.trans (div_le_div_of_nonneg_right (min_le_left _ _) (sqrt_nonneg _)),hw⟩

end OracleCount.GridCone
