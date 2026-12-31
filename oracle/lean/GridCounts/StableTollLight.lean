module
public import GridCounts.StableTollLightSum
import Mathlib.Tactic

/-! # Uniform Gaussian bound on savings from light intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
One exceptional event suffices for every sufficiently small fee, every
zero-price optimum and every disjoint family of intervals.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}

theorem Route.toll_light_near (hx : Route S l r x j)
    (ox : BestPath S (fee W id 0) x j) (hs : (S ∩ Icc l r).Finite)
    (hy : Route S l r y m)
    (hy' : pathCost (fee W id v) y 0 m ≤ pathCost (fee W id v) x 0 j)
    (hh : tollGain S l x (fee W id (2*v)) j ≤ γ) :
    turnNear S l r γ W y m := by
  have hv := (hy.minimum (P:=fun _ _ => True) trivial hs (fee W id (2*v))).2
    (mem_routeCosts.mpr ⟨y,m,hy,trivial,rfl⟩)
  change segmentValue S l r _ ≤ pathCost _ y 0 m at hv
  rw [tollGain,hx.right,fee_path_price] at hh
  rw [fee_path_price] at hv
  rw [fee_path_price,fee_path_price _ _ v x] at hy'
  refine ⟨hy,?_⟩
  change _ ≤ segmentValue S l r (fee W id 0) + γ
  rw [← hx.optimum_cost hs ox]
  linarith only [hh,hv,hy']

theorem stable_toll_cover {ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∃ g > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ β : ℝ, |β| ≤ a → ∃ s B N,
          visitTurnCover S 0 (u*k) 0 s B (g/t^6) (linePath p) N ∧
          ∀ ⦃y m⦄, Route S 0 (u*k) y m →
            pathCost (fee (linePath p) id (linePrice u β)) y 0 m ≤
              pathCost (fee (linePath p) id (linePrice u β)) x 0 j →
            (N.card:ℝ) + (badTriple (linePath p) s B x j).card +
              (badTriple (linePath p) s B y m).card ≤ ε*L*t := by
  have hq' : 0 < q/3 := by positivity
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨s,hs,B,hB,δ,hδ,htri⟩ := stable_triples hR hε' hq'
  obtain ⟨g,hg,hturn⟩ := stable_visit_signed_turns hs hB hε' hq'
  obtain ⟨K,hK,hn⟩ := stable_negative_count hR hq'
  refine ⟨min (1/4) (δ/K/2),by positivity,g,hg,?_⟩
  filter_upwards [htri,hturn,hn,self_mem_nhdsWithin] with u htri hturn hn hu k hk hl hr t L S
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨E,hE,he⟩ := htri k hk hl hr
  obtain ⟨F,hF,hf⟩ := hturn k hk hl 0 (by norm_num)
  obtain ⟨G,hG,hh⟩ := hn k hk hr
  refine ⟨E ∪ (F ∪ G),(measureReal_union_le _ _).trans
    ((add_le_add hE ((measureReal_union_le _ _).trans (add_le_add hF hG))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox β hβ
  obtain ⟨hpe,hp'⟩ := not_or.mp hp
  obtain ⟨hpf,hpg⟩ := not_or.mp hp'
  obtain ⟨N,hN,hc⟩ := hf p hpf
  rw [show linePrice u 0 = 0 by simp [linePrice]] at hc
  have hf' := sampleSites_finite 0 0 (u*k) hu
  refine ⟨_,_,N,hc,?_⟩
  intro y m hy hy'
  obtain ⟨hβ₁,hβ₂⟩ := le_min_iff.mp hβ
  have heq : |2*β| = 2*|β| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht' := hx.toll_gain_bound ox hu hk rfl
    (show |2*β| < 1 by rw [heq]; linarith only [hβ₁]) (hh p hpg)
  rw [show linePrice u (2*β) = 2*linePrice u β by unfold linePrice; ring,heq] at ht'
  have h₁ : K*(2*|β|) ≤ δ := (le_div_iff₀' hK).mp (by linarith only [hβ₂])
  have h₂ := mul_le_mul_of_nonneg_right (h₁.trans (le_mul_of_one_le_right hδ.le hl)) hu.le
  have hx' := he p hpe (hx.turnNear_of_best hf' ox (by positivity : 0 ≤ δ*L*u))
  have hy'' := he p hpe (hx.toll_light_near ox hf' hy hy' (ht'.trans h₂))
  exact (add_le_add (add_le_add hN hx') hy'').trans_eq (by unfold L t; ring)

theorem stable_toll_light {ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∃ g > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ β : ℝ, |β| ≤ a → tollLight S (linePath p) x j (linePrice u β) (g/t^6) (ε*L*t) := by
  obtain ⟨a,ha,g,hg,h⟩ := stable_toll_cover hR hε hq
  refine ⟨a,ha,g,hg,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr t L S
  change 0 < u at hu
  obtain ⟨E,hE,he⟩ := h k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x j hx ox β hβ ι I f g' hi hd
  obtain ⟨_,_,_,hc,hc'⟩ := he p hp hx ox β hβ
  exact hc.toll_light (sampleSites_finite 0 0 (u*k) hu) (by positivity) hx ox hc' I f g' hi hd

end OracleCount.GridCone
