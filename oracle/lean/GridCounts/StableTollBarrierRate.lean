module
public import GridCounts.StableTollBarriers
public import GridCounts.StableTollRate
import Mathlib.Tactic

/-! # A count gap forces barriers over inverse-price blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
One sign suffices. Every positive summand excludes every return
across its middle block at cost A times the fee on a whole block.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem Route.toll_gain_pair {u h : ℝ} {k j : ℕ} {p : Path × Path} {x : ℕ → ℝ}
    (hu : 0 < u) (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j) :
    let G := fun v => tollGain (latticeSites 0 u) 0 x (fee (linePath p) id v) j
    G (-linePrice u h) + G (linePrice u h) = priceGain k u h p := by
  have hm : pathCost (fee (linePath p) id 0) x 0 j = lineZeroMin k u p :=
    hx.optimum_cost (sampleSites_finite 0 0 (u*k) hu) ox
  simp only [tollGain,hx.right,priceGain]
  rw [fee_path_price,fee_path_price _ _ (linePrice u h),hm]
  ring

theorem stable_toll_barrier_rate {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∀ A > (0:ℝ), ∀ η > (0:ℝ),
      ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
        (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ a →
        6*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) →
        let t := (1/u)^((1:ℝ)/5)
        let L := ((m*k:ℕ):ℝ)*u
        let S := latticeSites 0 u
        let v := linePrice u (2*h)
        let K := ⌈a/h⌉₊
        a ≤ (K:ℝ)*h ∧ (K:ℝ)*h ≤ 2*a ∧
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          Route S 0 (u*(m*k:ℕ)) x j → BestPath S (fee (linePath p) id 0) x j →
          ∃ w : ℝ, (w = -v ∨ w = v) ∧
            ((tollObstacles S 0 (linePath p) x j K w).card:ℝ)*K ≤ η*L*t ∧
            v*(ε/2*L*t) < tollBarrierTail S 0 (linePath p) x j K w (A*K*v) := by
  have hq' : 0 < q/3 := by positivity
  filter_upwards [stable_bridge_uniform hε hq',eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR A hA η hη
  obtain ⟨b,hb,hf⟩ := stable_toll_barriers hR (half_pos hε) hq' hA hη
  let a := min (1/2) (b/4)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  filter_upwards [hm,hf,self_mem_nhdsWithin] with u hm hf hu k hl hr h hh hh' hd t L S v K
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hv : 0 < v := by unfold v linePrice; positivity
  have hk : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left ((Nat.cast_pos.mpr hm').trans_le hl) hu.le)
  have hn := Nat.mul_pos hm' hk
  have hL : 1 ≤ L := by
    have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm'
    unfold L
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm₁ (hm₁.trans hl)
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hlow : a ≤ (K:ℝ)*h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hhigh : (K:ℝ)*h ≤ 2*a := by
    have ht' := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (show 0 ≤ a/h by positivity)).le hh.le
    rw [add_mul,div_mul_cancel₀ _ hh.ne'] at ht'
    unfold K
    linarith only [ht',hh']
  refine ⟨hlow,hhigh,?_⟩
  have hsmall : |h| < 1 := by
    rw [abs_of_pos hh]
    exact (hh'.trans (min_le_left ..)).trans_lt (by norm_num)
  have hβ : (K:ℝ)*|2*h| ≤ b := by
    rw [abs_of_pos (by positivity : 0 < 2*h)]
    linarith only [hhigh,show a ≤ b/4 from min_le_right ..]
  obtain ⟨E,hE,he⟩ := hm k hl
  obtain ⟨F,hF,hf'⟩ := hf (m*k) hn hL hr K hK (-(2*h)) (by rwa [abs_neg])
  obtain ⟨G,hG,hg⟩ := hf (m*k) hn hL hr K hK (2*h) hβ
  refine ⟨E ∪ (F ∪ G),(measureReal_union_le _ _).trans
    ((add_le_add hE ((measureReal_union_le _ _).trans (add_le_add hF hG))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hp₁,hp'⟩ := not_or.mp hp
  obtain ⟨hp₂,hp₃⟩ := not_or.mp hp'
  obtain ⟨y,hy⟩ := bridgeOpt_attained hn hu (-h) p
  obtain ⟨z,hz⟩ := bridgeOpt_attained hn hu h p
  have hl' := zero_lt_one.trans_le hL
  have hy' := (abs_le.mp (he p hp₁ hy (by rwa [abs_neg]))).1
  have hz' := (abs_le.mp (he p hp₁ hz hsmall)).2
  rw [mul_sub] at hd
  change 6*ε < bridgeRate u (-h) - bridgeRate u h at hd
  have hgap : 4*ε*L*t < lineBinsGap (m*k) u h p := by
    unfold lineBinsGap L t
    linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hd hl') ht,hy',hz']
  have hp₀ := priceGain_support hn hu p 0 h
  have hp₁ := priceGain_support hn hu p h (2*h)
  rw [priceGain_zero,show lineBinsGap (m*k) u 0 p = 0 by simp [lineBinsGap],mul_zero] at hp₀
  have hprice : linePrice u h = v/2 := by unfold v linePrice; ring
  rw [hprice] at hp₁
  change _ + (v-v/2)*_ ≤ _ at hp₁
  have hm' := hx.toll_gain_pair (h:=2*h) hu ox
  have h₁ := hf' p hp₂ hx ox
  have h₂ := hg p hp₃ hx ox
  dsimp only at hm' h₁ h₂
  rw [show linePrice u (-(2*h)) = -v by unfold v linePrice; ring,abs_neg,abs_of_pos hv] at h₁
  rw [show linePrice u (2*h) = v from rfl,abs_of_pos hv] at h₂
  by_cases hle : v*(ε/2*L*t) < tollBarrierTail S 0 (linePath p) x j K (-v) (A*K*v)
  · exact ⟨-v,.inl rfl,h₁.1,hle⟩
  refine ⟨v,.inr rfl,h₂.1,?_⟩
  dsimp only [v,S,t,L] at *
  linarith only [mul_lt_mul_of_pos_left hgap hv,hp₀,hp₁,hm',h₁.2.2,h₂.2.2,le_of_not_gt hle]

end OracleCount.GridCone
