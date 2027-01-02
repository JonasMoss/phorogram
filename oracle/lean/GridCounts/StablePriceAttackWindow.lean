module
public import GridCounts.StablePriceAttackCover
import Mathlib.Tactic

/-! # A uniform bound for endpoint slides without returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The slope bound, the ramp bound and the slide test can all be chosen
before the width and cost parameters. Each test may use a different
avoiding path at every width increase.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc Ioo)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_price_unmatched_window {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ {L D g γ h : ℝ} {J n m N : ℕ},
      0 < g → 0 < γ → 0 < n → g = m*u → h = n*g → 3 ≤ N → L = N*h →
      1024*(100*((J:ℝ)+1))^2*h ≤ L → 12*h ≤ D → L ≤ D → 32*γ < D^2*g → L*2^(2*J) ≤ 1 →
      D ≤ δ → γ ≤ δ*u → 2*2048^2*γ ≤ D^3 →
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) γ (linePath w) x j →
          ((priceUnmatched (latticeSites 0 u) (u*k) D γ h L w x j).card:ℝ) ≤
            K*γ*√D/D^4 + K*N/(n*√L) + K*N/(2^J*√L) := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨P,hP,a,ha,h₁⟩ := stable_cell_slope hR hq'
  obtain ⟨B,hB,h₂⟩ := stable_ramp hR hq'
  obtain ⟨A,hA,h₃⟩ := stable_slide_shift_many hR hq'
  let K : ℝ := B*2048^2 + A*((slideLabels 1).card+1)
  let δ := min (min 1 a) ((1/(P+1))^2)
  refine ⟨K,by unfold K; positivity,δ,by unfold δ; positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,self_mem_nhdsWithin,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/4)]
    with u h₁ h₂ h₃ hu hu' k hk hl hr L D g γ h J n m N hg hγ hn hm hh hN hL hs hd
      hLD hgap hJ hD he hw
  change 0 < u at hu
  have h₀ : 0 < u*k := by positivity
  have hp : 0 < h := by rw [hh]; positivity
  have hL₀ : 0 < L := by
    have : 0 < N := by omega
    rw [hL]; positivity
  have hD₀ := hL₀.trans_le hLD
  obtain ⟨hD₁,hD₂⟩ := le_min_iff.mp hD
  have hD' := hD₁.trans (min_le_left _ _)
  have hδ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hγ' := (he.trans (mul_le_of_le_one_left hu.le hδ)).trans hu'.2.le
  have hnear : γ ≤ a*((k:ℝ)*u)*u := by
    have hδ' : δ ≤ a := (min_le_left _ _).trans (min_le_right _ _)
    exact he.trans (mul_le_mul_of_nonneg_right (hδ'.trans (le_mul_of_one_le_right ha.le hl)) hu.le)
  let d := D/4
  let H := D^2/2048
  have hd₀ : 0 < d := by unfold d; positivity
  have hH₀ : 2*γ ≤ H := by
    have hx : D^3 ≤ D^2 := pow_le_pow_of_le_one hD₀.le hD' (by decide : 2 ≤ 3)
    unfold H
    linarith only [hw,hx,hγ]
  have hH : 8*γ*d ≤ H^2 := by
    unfold d H
    linarith only [mul_le_mul_of_nonneg_right hw hD₀.le]
  have hgrid : (⌊u*k/d⌋₊:ℝ)*d ≤ u*k :=
    (le_div_iff₀ hd₀).mp (Nat.floor_le (by positivity))
  obtain ⟨v,hv,hcover⟩ := priceUnmatched.cover (sampleSites_finite _ _ _ hu) h₀ hp hL₀ hLD
    (show 3*h ≤ d by unfold d; linarith only [hd]) (show 4*d ≤ D by unfold d; linarith)
    (show 512*H ≤ D*d by unfold H d; linarith) hP hD' hD₂
  obtain ⟨E,hE,hx⟩ := h₁ k hk hl hr
  obtain ⟨F,hF,hy⟩ := h₂ k hk hl hr hd₀ (by unfold d; linarith only [hD']) hgrid hγ hH₀ hH
  obtain ⟨G,hG,hz⟩ := h₃ k hk hl hr hg hγ.le hn hm hh hN hL hs (by linarith only [hd,hp])
    hLD hgap hJ (slideLabels 1) v hv
  refine ⟨E ∪ F ∪ G,(measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hE hF)) hG).trans_eq (by ring)),?_⟩
  intro w hw x j hx'
  have hbound := hcover hx' (hx w (fun h => hw (.inl (.inl h))) (hx'.mono hnear))
  have hcount := Nat.cast_le (α:=ℝ) |>.mpr hbound
  rw [Nat.cast_add] at hcount
  refine hcount.trans ((add_le_add (hy w (fun h => hw (.inl (.inr h))))
    (hz w (fun h => hw (.inr h)) (hx'.mono hγ'))).trans ?_)
  have hleft : B*γ*√d/H^2 ≤ K*γ*√D/D^4 := by
    have hK : B*2048^2 ≤ K := le_add_of_nonneg_right (by positivity)
    have hdD : d ≤ D := by unfold d; linarith only [hD₀]
    rw [show B*γ*√d/H^2 = B*2048^2*γ*√d/D^4 by unfold H; field_simp]
    gcongr
  have hright : A*((slideLabels 1).card+1) ≤ K := le_add_of_nonneg_left (by positivity)
  rw [add_assoc (K*γ*√D/D^4)]
  exact add_le_add hleft (add_le_add (by gcongr) (by gcongr))

end OracleCount.GridCone
