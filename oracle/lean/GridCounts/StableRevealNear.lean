module
public import GridCounts.StableRevealSource
public import GridCounts.StableTollLight
public import GridCounts.StableVisitRange
import Mathlib.Tactic

/-! # Height prediction for all signed prefixes at reference knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Append the unchanged suffix. The new route costs at most the reference
at its assigned fee. A doubled-fee estimate makes the whole route close
enough at zero for the slope and ramp bounds.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {L a b c s g v r η u A B e : ℝ} {N i j m : ℕ}
    {x y : ℕ → ℝ} {W V : ℝ → ℝ} {rule : ℝ → Finset ℝ → ℝ} {p : Path × Path}

theorem Route.reveal_near {d : ℕ} {δ : ℝ}
    (hx : Route S 0 L x j) (ox : BestPath S (fee W id 0) x j)
    (hs : (S ∩ Icc 0 L).Finite)
    (hd : d ≤ j) (hy : Route S 0 (x d) y m) (oy : BestPath S (fee W id v) y m)
    (hg : tollGain S 0 x (fee W id (2*v)) j ≤ δ) :
    ∃ z, turnNear S 0 L δ W z (m+(j-d)) ∧ ∀ k ≤ m, z k = y k := by
  have h₁ := oy.best x d (hx.left.trans hy.left.symm) hy.right.symm
    (fun n hn => hx.mem n (hn.trans hd)) (fun n hn => hx.inc n (hn.trans_le hd))
  obtain ⟨z,hz,hzy,_,he⟩ := hx.toll_append hy hd le_rfl (fee W id v)
  rw [hx.right] at hz
  refine ⟨z,hx.toll_light_near ox hs hz ?_ hg,hzy⟩
  rw [he,← pathCost_add _ _ (Nat.zero_le d) hd]
  exact add_le_add_left h₁ _

theorem stable_reveal_near {R q κ : ℝ} (hR : 1 ≤ R) (hq : 0 < q) (hκ : 0 < κ) :
    ∃ α > (0:ℝ), ∃ D₀ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        uniqueFirst S (fee (linePath p) id 0) ∧
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃β : ℝ⦄ ⦃d : ℕ⦄ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, |β| ≤ α → d ≤ j → Route S 0 (x d) y m →
          BestPath S (fee (linePath p) id (linePrice u β)) y m →
          ∀ ⦃l : ℕ⦄, l < m → ∀ b ∈ x '' Set.Iic j, y l ≤ b → b ≤ y (l+1) →
          ∀ D : ℝ, u ≤ D → D ≤ D₀ →
            (∃ P : ℝ, |linePath p (y (l+1))-linePath p (y l)| ≤ P*|y (l+1)-y l| ∧ P*√D ≤ 1) ∧
            |splitChord (linePath p) b (y l) (y (l+1)) - linePath p b| ≤ min (κ*√u) (√D) := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨P,hP,g,hg,hsl⟩ := stable_cell_slope hR hq'
  obtain ⟨C,hC,hramp⟩ := stable_ramp_whole hR hq'
  obtain ⟨J,hJ,hcost⟩ := stable_negative_count hR hq'
  obtain ⟨δ,hδ,hδ',hprec⟩ := visit_precision hC hκ
  let α := min (1/4) (min g δ/J/2)
  refine ⟨α,by unfold α; positivity,(1/P)^2,by positivity,?_⟩
  filter_upwards [hsl,hramp,hcost,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds one_pos)]
    with u hsl hramp hcost hu hu' k hk hl hr S
  change 0 < u at hu
  have hδu := mul_pos hδ hu
  obtain ⟨E,hE,he⟩ := hsl k hk hl hr
  obtain ⟨F,hF,hf⟩ := hramp k hk hl hr _ hδu ((mul_le_of_le_one_left hu.le hδ').trans hu')
  obtain ⟨G,hG,hh⟩ := hcost k hk hr
  let Z := {p | ¬ uniqueFirst S (fee (linePath p) id 0)}
  have hz : lineLaw.real Z = 0 := by
    have hc : S.Countable := Set.countable_range _
    rw [measureReal_def,show lineLaw Z = 0 from ae_iff.mp (uniqueFirst_ae hc 0),ENNReal.toReal_zero]
  refine ⟨Z ∪ (E ∪ (F ∪ G)),(measureReal_union_le _ _).trans ?_,?_⟩
  · rw [hz,zero_add]
    exact (measureReal_union_le _ _).trans
      ((add_le_add hE ((measureReal_union_le _ _).trans (add_le_add hF hG))).trans_eq (by ring))
  intro p hp
  obtain ⟨hpz,hp⟩ := not_or.mp hp
  obtain ⟨hpe,hp⟩ := not_or.mp hp
  obtain ⟨hpf,hpg⟩ := not_or.mp hp
  refine ⟨@of_not_not (uniqueFirst S (fee (linePath p) id 0)) hpz,?_⟩
  intro x j hx ox β d y m hβ hd hy oy l hlj b hb hlu hru D huD hdD
  obtain ⟨a,ha,rfl⟩ := hb
  change a ≤ j at ha
  obtain ⟨hβ₁,hβ₂⟩ := le_min_iff.mp hβ
  have heq : |2*β| = 2*|β| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht := hx.toll_gain_bound ox hu hk rfl
    (show |2*β| < 1 by rw [heq]; linarith only [hβ₁]) (hh p hpg)
  rw [show linePrice u (2*β) = 2*linePrice u β by unfold linePrice; ring,heq] at ht
  have h₁ : J*(2*|β|) ≤ min g δ := (le_div_iff₀' hJ).mp (by linarith only [hβ₂])
  have hs := sampleSites_finite 0 0 (u*k) hu
  obtain ⟨z,hz,hzy⟩ := hx.reveal_near ox hs hd hy oy ht
  have h₂ := he p hpe (hz.mono (mul_le_mul_of_nonneg_right
    ((h₁.trans (min_le_left ..)).trans (le_mul_of_one_le_right hg.le hl)) hu.le))
    (l+1) (by omega) l (by omega)
  rw [hzy _ hlj,hzy _ hlj.le] at h₂
  refine ⟨⟨P,h₂,(le_div_iff₀' hP).mp
    ((sqrt_le_sqrt hdD).trans_eq (sqrt_sq (by positivity)))⟩,?_⟩
  have h₃ := hf p hpf (hz.mono (mul_le_mul_of_nonneg_right
    (h₁.trans (min_le_right ..)) hu.le)) (hx.turnNear_of_best hs ox hδu.le) _ (hx.site ha).2
  rw [hz.1.rampHeight_chord _ (show l < m+(j-d) by omega)
    (by rwa [hzy _ hlj.le]) (by rwa [hzy _ hlj]),
    hx.rampHeight_knot _ ha,hzy _ hlj.le,hzy _ hlj] at h₃
  exact h₃.trans (le_min_iff.mpr (hprec u D hu huD))

end OracleCount.GridCone
