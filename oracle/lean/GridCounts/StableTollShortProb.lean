module
public import GridCounts.StableTollShort
import Mathlib.Tactic

/-! # A price-dependent horizon for local savings

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The same high-probability event works simultaneously for all signs,
prices, horizons, optima and disjoint families.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_toll_short {ε q R : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ K : ℕ, ∀ β : ℝ, ((K:ℝ)+1)*|β| ≤ a →
          tollShort S (linePath p) x j K (linePrice u β) (ε*L*t) := by
  have hq' : 0 < q/4 := by positivity
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨a,ha,g,hg,hlight⟩ := stable_toll_light hR hε' hq'
  obtain ⟨B,hB,c,hc,hfar⟩ := stable_visit_far hR hε' hq'
  obtain ⟨D,hD,d,hd,hclip⟩ := stable_bridge_clip hR hε' hq'
  obtain ⟨N,hN,hn⟩ := stable_negative_count hR hq'
  let C := 1+2*(1+6*B/D)
  have hC : 0 < C := by unfold C; positivity
  let δ := min c d
  have hδ : 0 < δ := lt_min hc hd
  refine ⟨min (min a (1/4)) (min (δ/N/2) (ε/4*g/(C*N*2))),by positivity,?_⟩
  filter_upwards [hlight,hfar,hclip,hn,self_mem_nhdsWithin]
    with u hlight hfar hclip hn hu k hk hl hr t L S
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨E,hE,he⟩ := hlight k hk hl hr
  obtain ⟨F,hF,hf⟩ := hfar k hk hl hr
  obtain ⟨G,hG,hh⟩ := hclip k hk hl hr
  obtain ⟨H,hH,hi⟩ := hn k hk hr
  refine ⟨(E ∪ F) ∪ (G ∪ H),(measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hE hF))
    ((measureReal_union_le _ _).trans (add_le_add hG hH))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox K β hβ
  obtain ⟨hp₁,hp₂⟩ := not_or.mp hp
  obtain ⟨hpe,hpf⟩ := not_or.mp hp₁
  obtain ⟨hpg,hph⟩ := not_or.mp hp₂
  have hhβ := (le_mul_of_one_le_left (abs_nonneg β)
    (show 1 ≤ (K:ℝ)+1 by simp)).trans hβ
  obtain ⟨hβ₁,hβ₂⟩ := le_min_iff.mp (le_min_iff.mp hhβ).1
  have heq : |2*β| = 2*|β| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht' := hx.toll_gain_bound ox hu hk rfl
    (show |2*β| < 1 by rw [heq]; linarith only [hβ₂]) (hi p hph)
  rw [show linePrice u (2*β) = 2*linePrice u β by unfold linePrice; ring,heq] at ht'
  have hβ₃ := (le_min_iff.mp (le_min_iff.mp hhβ).2).1
  have hβ₄ := (le_min_iff.mp (le_min_iff.mp hβ).2).2
  have h₁ : N*(2*|β|) ≤ δ := (le_div_iff₀' hN).mp (by linarith only [hβ₃])
  have h₂ := mul_le_mul_of_nonneg_right (h₁.trans (le_mul_of_one_le_right hδ.le hl)) hu.le
  rw [show ε*L*t = 4*(ε/4*L*t) by ring]
  intro ι I f g' hI hK
  refine tollLight.short (he p hpe hx ox β hβ₁) hu ht hB hD (by positivity) hx ox ht' ?_ ?_ I f g' hI hK
  · have hut : t*(g/t^6) = g*u := by
      have h₅ := (jump_units hu (show t = _ from rfl)).1
      field_simp
      linear_combination -h₅
    rw [mul_assoc (ε/4*L) t,hut]
    have hmul := (le_div_iff₀' (by positivity)).mp hβ₄
    have hle := hmul.trans (le_mul_of_one_le_right (by positivity) hl)
    change C*_ * _ ≤ _
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hle hu.le]
  intro y m hy
  have hnear : turnNear S 0 (u*k) (δ*L*u) (linePath p) y m := hy.mono h₂
  have hsub (z : ℝ) (hz : δ ≤ z) : δ*L*u ≤ z*L*u := by gcongr
  exact ⟨hf p hpf (hnear.mono (hsub c (min_le_left _ _))),
    (le_abs_self _).trans (hh p hpg (hnear.mono (hsub d (min_le_right _ _))) D hD le_rfl)⟩

end OracleCount.GridCone
