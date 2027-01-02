module
public import GridCounts.StableTollCutBudget
public import GridCounts.StableRegional
import Mathlib.Tactic

/-! # Averaging exact pin costs at any assigned intermediate length

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The starts slide by one knot. Every cut in each full interval is
included and charged the true extra cost without any overlap.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v P d e D M B : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N : ℕ} {I J : Finset ℕ}
variable {R u t h δ ε ρ c L : ℝ}

theorem stable_toll_cuts_many {σ : ℝ} (hσ : 0 < σ) (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ η > (0:ℝ), ∃ K₀ : ℕ, ∃ n : ℕ, 0 < n ∧ ∃ a₀ > (0:ℝ),
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      ∀ K : ℕ, K₀ ≤ K → (K:ℝ)/t ≤ η →
      ∀ a : ℝ, 0 < a → a ≤ a₀ → tollMany n σ fun f =>
      let h := a/2^f
      let S := latticeSites 0 u
      let v := linePrice u (2*h)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) →
          tollCuts S (linePath p) x j K w ≤ ε*h*u*K^2 := by
  have hq' : 0 < q/4 := by positivity
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨B,hB,hcount⟩ := stable_negative_count hR hq'
  obtain ⟨c₀,hc₀,δ,hδ,htot⟩ := stable_toll_total hR
    (by positivity : 0 < ε/(16*R)) hq'
  let τ := ε*δ/(16*B)
  let ρ := min 1 (ε/(8*B))
  have hτ : 0 < τ := by unfold τ; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨c,hc,hreg⟩ := stable_regional hR hτ hq'
  let α := ε/(4*B)
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨η,hη,n,hn,hover⟩ := stable_toll_overlap_many hσ hR hτ hα
    (by positivity : 0 < c*(ρ/2)^2) hq'
  let K₀ := ⌈max (2/ρ) (4/α)⌉₊
  refine ⟨min 1 η,by positivity,K₀,n,hn,min (1/8) (c₀/2),by positivity,?_⟩
  filter_upwards [hcount,htot,hreg,hover,self_mem_nhdsWithin]
    with u hcount htot hreg hover hu k hk hl hr t K hK hKt a ha ha'
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hK' : max (2/ρ) (4/α) ≤ (K:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hK)
  obtain ⟨hρK,hαK⟩ := max_le_iff.mp hK'
  have hKp : 0 < K := Nat.cast_pos.mp ((by positivity : 0 < 2/ρ).trans_le hρK)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hKt
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp ha'
  let N := ⌊ρ*K⌋₊
  obtain ⟨hN,hNt,hNρ,hwid⟩ := toll_cut_length hρ (min_le_left ..)
    ((div_le_iff₀' hρ).mp hρK) ht ((div_le_one ht).mp h₁) hc
  have hmany := hover k hk hl hr K ((div_le_iff₀' hα).mp hαK) h₂ a ha h₃
  refine hmany.mono ?_
  intro f hf' h S v
  obtain ⟨E,hE,he⟩ := hf'
  obtain ⟨F,hF,hf₁⟩ := hreg k hk hl hr N hN hNt
  obtain ⟨G,hG,hg₁⟩ := htot k hk hl hr
  obtain ⟨U,hU,hu₁⟩ := hcount k hk hr
  refine ⟨(E ∪ F) ∪ (G ∪ U),(measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hE hF))
    ((measureReal_union_le _ _).trans (add_le_add hG hU))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox w hw
  simp only [Set.mem_union,not_or] at hp
  let L := (k:ℝ)*u
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hs := sampleSites_finite 0 0 (u*k) hu
  have hz : turnNear S 0 (u*k) 0 (linePath p) x j :=
    ⟨hx,(hx.optimum_cost hs ox).trans_le (le_add_of_nonneg_right le_rfl)⟩
  obtain ⟨J,hJ,hwide⟩ := hf₁ p hp.1.2 hz
  have hfail := he p hp.1.1 hx ox hw
  have hh : 0 < h := by unfold h; positivity
  have hha : h ≤ a := div_le_self ha.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hv : 0 < v := by unfold v linePrice; positivity
  change w = -v ∨ w = v at hw
  obtain ⟨β,hβ,hw',hwv⟩ : ∃ β, |β| = 2*h ∧ linePrice u β = w ∧ |w| = v := by
    rcases hw with rfl|rfl
    · refine ⟨-(2*h),by rw [abs_neg,abs_of_pos (by positivity : 0 < 2*h)],?_,by rw [abs_neg,abs_of_pos hv]⟩
      unfold v linePrice
      ring
    exact ⟨2*h,abs_of_pos (by positivity),rfl,abs_of_pos hv⟩
  have hw₁ : |w| *t = 2*h*u := by
    rw [hwv]
    simpa [v,t] using linePrice_window hu (2*h) 1 1
  have htotal : tollTotal S (linePath p) x j (δ*L*t) w (ε/(16*R)*L*t) := by
    rw [← hw']
    exact hg₁ p hp.2.1 hx ox β (by rw [hβ]; linarith only [hha,h₄])
  have hb := hu₁ p hp.2.2
  have hzero : BestPath S (fee (linePath p) id (linePrice u 0)) x j := by
    simpa only [linePrice,zero_mul] using ox
  have hj := (signed_cost hk hu rfl zero_lt_one (by simp : |(0:ℝ)| ≤ 0) hb hx hzero).1
  have hg := hx.toll_gain_bound ox hu hk rfl (show |β| < 1 by
    rw [hβ]; linarith only [hha,h₃]) hb
  rw [hw',hβ] at hg
  have hg' : tollGain S 0 x (fee (linePath p) id w) j ≤ δ*L*t*(B/δ*|w|) := by
    refine hg.trans ?_
    calc
      _ = B*(|w| *t) := by rw [hw₁]; ring
      _ ≤ B*(|w| *t)*L := le_mul_of_one_le_right (by positivity) hl
      _ = _ := by field_simp
  have hwidth : ∀ l ∉ J, l+N ≤ j → ∃ i, l ≤ i ∧ i < l+N ∧
      c*(ρ/2)^2*((K:ℝ)/t)^2 ≤ x (i+1)-x i := by
    intro l hl' hl''
    obtain ⟨i,hi,hi',hw⟩ := hwide l hl' hl''
    exact ⟨i,hi,hi',hwid.trans hw.le⟩
  refine (htotal.cuts hx hs (by positivity) (by positivity) hg' hKp
    (by positivity : 0 < α*(h*((K:ℝ)/t)*u)) hwidth
    ((add_le_add hfail hJ).trans_eq (show τ*t+τ*t = 2*τ*t by ring))).trans ?_
  exact toll_cut_budget hε hδ hB hR hl hr ht hu hh hw₁ hKp
    (hNρ.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _))) hj hg

theorem stable_toll_cuts (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ η > (0:ℝ), ∃ K₀ : ℕ, ∃ n : ℕ, 0 < n ∧ ∃ a₀ > (0:ℝ),
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      ∀ K : ℕ, K₀ ≤ K → (K:ℝ)/t ≤ η →
      ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ f < n,
      let h := a/2^f
      let S := latticeSites 0 u
      let v := linePrice u (2*h)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) →
          tollCuts S (linePath p) x j K w ≤ ε*h*u*K^2 := by
  obtain ⟨η,hη,K₀,n,hn,a₀,ha₀,hh⟩ := stable_toll_cuts_many one_pos hR hε hq
  refine ⟨η,hη,K₀,n,hn,a₀,ha₀,?_⟩
  filter_upwards [hh] with u hu k hk hl hr t K hK hs a ha ha'
  exact (hu k hk hl hr K hK hs a ha ha').exists_lt

end OracleCount.GridCone
