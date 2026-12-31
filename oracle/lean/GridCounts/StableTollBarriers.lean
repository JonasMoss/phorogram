module
public import GridCounts.StableTollBarrierTail
import Mathlib.Tactic

/-! # Large block barriers carry the signed savings

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The threshold is an arbitrarily large multiple of the total fee on
a block. Positive barriers occupy an arbitrarily small fraction.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_toll_barriers {ε q R A η : ℝ} (hR : 1 ≤ R) (hε : 0 < ε)
    (hq : 0 < q) (hA : 0 < A) (hη : 0 < η) :
    ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ K : ℕ, 0 < K → ∀ β : ℝ, (K:ℝ)*|β| ≤ a →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      let S := latticeSites 0 u
      let v := linePrice u β
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        let W := linePath p
        let gap := tollGain S 0 x (fee W id v) j - tollBarrierTail S 0 W x j K v (A*K*|v|)
        ((tollObstacles S 0 W x j K v).card:ℝ)*K ≤ η*L*t ∧
          0 ≤ gap ∧ gap ≤ ε*L*t*|v| := by
  obtain ⟨b,hb,hlocal⟩ := stable_toll_short hR (show 0 < ε/10 by positivity) (half_pos hq)
  obtain ⟨c,hc,g,hg,hwindow⟩ := stable_toll_window hR
    (show 0 < min η (ε/2/A) by positivity) (half_pos hq)
  refine ⟨min b c/4,by positivity,?_⟩
  filter_upwards [hlocal,hwindow,self_mem_nhdsWithin] with u hl hw hu k hk hL hr K hK β hβ t L S v
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hl' : 0 < L := zero_lt_one.trans_le hL
  have ha : (((3*K:ℕ):ℝ)+1)*|β| ≤ min b c := by
    have hK' : 1 ≤ (K:ℝ) := by exact_mod_cast hK
    push_cast
    linarith only [hβ,le_mul_of_one_le_left (abs_nonneg β) hK']
  obtain ⟨E,hE,he⟩ := hl k hk hL hr
  obtain ⟨F,hF,hf⟩ := hw k hk hL hr (3*K) (by omega) β (ha.trans (min_le_right ..))
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves q)),?_⟩
  intro p hp x j hx ox W gap
  obtain ⟨hpe,hpf⟩ := not_or.mp hp
  obtain ⟨J,hJ,hw⟩ := hf p hpf hx ox
  have hs := sampleSites_finite 0 0 (u*k) hu
  have h₁ := (Nat.cast_le (α:=ℝ)).mpr (hx.toll_obstacles hs hK hw (by positivity))
  rw [Nat.cast_mul] at h₁
  have hsize (d : ℝ) (hd : min η (ε/2/A) ≤ d) :=
    (h₁.trans hJ).trans (show min η (ε/2/A)*L*t ≤ d*L*t by gcongr)
  have h₂ := tollShort.barrier_tail (he p hpe hx ox (3*K) β (ha.trans (min_le_left ..)))
    hx hs hK (by positivity) (by positivity : 0 ≤ A*K*|v|)
  refine ⟨hsize η (min_le_left ..),h₂.1,h₂.2.trans ?_⟩
  have hh := mul_le_mul_of_nonneg_right (hsize _ (min_le_right ..)) (mul_nonneg hA.le (abs_nonneg v))
  rw [show ε/2/A*L*t*(A*|v|) = ε/2*L*t*|v| by field_simp] at hh
  dsimp only [v,L,t] at hh ⊢
  linarith only [hh]

end OracleCount.GridCone
