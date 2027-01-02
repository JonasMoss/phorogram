module
public import GridCounts.StableTollTotal
import Mathlib.Tactic

/-! # Small savings over intervals of small total reference length

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Control the rival count on the selected intervals by nearby reference
knots. A total length bound counts both endpoints of every interval,
so there is no individual limit on interval length.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem Route.toll_total {B D u t e H r v M : ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ} {j : ℕ}
    (hx : Route (latticeSites 0 u) 0 r x j)
    (ox : BestPath (latticeSites 0 u) (fee W id 0) x j)
    (hu : 0 < u) (ht : 0 < t) (hB : 0 < B) (hD : 0 < D)
    (hc : tollGain (latticeSites 0 u) 0 x (fee W id (2*v)) j ≤ H)
    (hb : (1+4*(1+6*B/D))*M ≤ e)
    (hy : ∀ ⦃y m⦄, turnNear (latticeSites 0 u) 0 r H W y m →
      ((farVisitKnots u r (B/t^2) W y m).card:ℝ) ≤ e ∧ (m:ℝ)-bridgeClip t D y m ≤ e) :
    tollTotal (latticeSites 0 u) W x j M v (3*e) := by
  intro ι I f g hi hM
  have hs := sampleSites_finite 0 0 r hu
  obtain ⟨y,m,hy',hbest,hgain⟩ := hi.cost_sum hx ox hs v
  obtain ⟨hf,hclip⟩ := hy (hx.toll_light_near ox hs hy' hbest hc)
  have hp := hi.pack_sum hx ox hy' hB hD ht
  have hlen : (∑ i ∈ I, (↑(g i-f i) + 1 : ℝ)) ≤ 2*M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hM zero_le_two)
    rw [mul_sum]
    refine sum_le_sum fun i h => ?_
    have h₁ : 1 ≤ (↑(g i-f i):ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (hi.1 i h).1
    linarith only [h₁]
  refine hgain.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hlen (show 0 ≤ 1+6*B/D by positivity)
  linarith only [hp,hf,hclip,hM,hb,hmul]

theorem stable_toll_total {ε q R : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ β : ℝ, |β| ≤ a →
          tollTotal S (linePath p) x j (δ*L*t) (linePrice u β) (ε*L*t) := by
  have hq' : 0 < q/3 := by positivity
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨B,hB,c,hc,hfar⟩ := stable_visit_far hR hε' hq'
  obtain ⟨D,hD,d,hd,hclip⟩ := stable_bridge_clip hR hε' hq'
  obtain ⟨N,hN,hn⟩ := stable_negative_count hR hq'
  let C := 1+4*(1+6*B/D)
  have hC : 0 < C := by unfold C; positivity
  let δ := min c d
  have hδ : 0 < δ := lt_min hc hd
  refine ⟨min (1/4) (δ/N/2),by positivity,ε/3/C,by positivity,?_⟩
  filter_upwards [hfar,hclip,hn,self_mem_nhdsWithin]
    with u hfar hclip hn hu k hk hl hr t L S
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨F,hF,hf⟩ := hfar k hk hl hr
  obtain ⟨G,hG,hh⟩ := hclip k hk hl hr
  obtain ⟨H,hH,hi⟩ := hn k hk hr
  refine ⟨F ∪ (G ∪ H),(measureReal_union_le _ _).trans
    ((add_le_add hF ((measureReal_union_le _ _).trans (add_le_add hG hH))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox β hβ
  obtain ⟨hpf,hp₂⟩ := not_or.mp hp
  obtain ⟨hpg,hph⟩ := not_or.mp hp₂
  obtain ⟨hβ₂,hβ₃⟩ := le_min_iff.mp hβ
  have heq : |2*β| = 2*|β| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht' := hx.toll_gain_bound ox hu hk rfl
    (show |2*β| < 1 by rw [heq]; linarith only [hβ₂]) (hi p hph)
  rw [show linePrice u (2*β) = 2*linePrice u β by unfold linePrice; ring,heq] at ht'
  have h₁ : N*(2*|β|) ≤ δ := (le_div_iff₀' hN).mp (by linarith only [hβ₃])
  have h₂ := mul_le_mul_of_nonneg_right (h₁.trans (le_mul_of_one_le_right hδ.le hl)) hu.le
  rw [show ε*L*t = 3*(ε/3*L*t) by ring]
  intro ι I f g hI hM
  refine hx.toll_total ox hu ht hB hD ht' ?_ ?_ I f g hI hM
  · change C*(ε/3/C*L*t) ≤ ε/3*L*t
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hC.ne']
  intro y m hy
  have hnear : turnNear S 0 (u*k) (δ*L*u) (linePath p) y m := hy.mono h₂
  have hsub (z : ℝ) (hz : δ ≤ z) : δ*L*u ≤ z*L*u := by gcongr
  exact ⟨hf p hpf (hnear.mono (hsub c (min_le_left _ _))),
    (le_abs_self _).trans (hh p hpg (hnear.mono (hsub d (min_le_right _ _))) D hD le_rfl)⟩

end OracleCount.GridCone
