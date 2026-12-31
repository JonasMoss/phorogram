module
public import GridCounts.StableTollSupport
import Mathlib.Tactic

/-! # Uniform sparsity for every family of prescribed sites

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Take the horizon large before fixing a price cap. The cardinality of
the prescribed set is unrestricted, even on a sample-dependent choice.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_toll_sparse {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ h : ℝ, 0 ≤ h → h ≤ a →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route (latticeSites 0 u) 0 (u*k) x j →
        BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
        ∀ A : Finset ℝ, viaSites A x j →
          ((tollSupport (latticeSites 0 u) 0 (u*k) (linePath p) (linePrice u h) A).card:ℝ)
            ≤ ε*L*t := by
  have hε' : 0 < ε/3 := by positivity
  have hq' : 0 < q/3 := by positivity
  obtain ⟨a,ha,g,hg,hw⟩ := stable_toll_window hR hε' hq'
  obtain ⟨B,hB,hn⟩ := stable_negative_count hR hq'
  obtain ⟨K,hK⟩ := exists_nat_gt (B/(ε/3))
  have hk' : 0 < (K:ℝ) := lt_trans (by positivity) hK
  have hK' := Nat.cast_pos.mp hk'
  refine ⟨a/(K+1),by positivity,?_⟩
  filter_upwards [hw,hn,self_mem_nhdsWithin] with u hw hn hu k hk hl hr h hh hh' t L
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hh₀ := (le_div_iff₀' (by positivity : 0 < (K:ℝ)+1)).mp hh'
  obtain ⟨E,hE,he⟩ := hw k hk hl hr K hK' (-h) (by rwa [abs_neg,abs_of_nonneg hh])
  obtain ⟨F,hF,hf⟩ := hw k hk hl hr K hK' h (by rwa [abs_of_nonneg hh])
  obtain ⟨G,hG,hg'⟩ := hn k hk hr
  refine ⟨E ∪ (F ∪ G),(measureReal_union_le _ _).trans
    ((add_le_add hE ((measureReal_union_le _ _).trans (add_le_add hF hG))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox A hA
  obtain ⟨hp₁,hp'⟩ := not_or.mp hp
  obtain ⟨hp₂,hp₃⟩ := not_or.mp hp'
  obtain ⟨I,hI,hi⟩ := he p hp₁ hx ox
  obtain ⟨J,hJ,hj⟩ := hf p hp₂ hx ox
  rw [show linePrice u (-h) = -linePrice u h by simp [linePrice]] at hi
  have hj' : (j:ℝ) ≤ B*t := (signed_cost hk hu rfl zero_lt_one
    (show |(0:ℝ)| ≤ 0 by simp) (hg' p hp₃) hx (by simpa [linePrice] using ox)).1
  have hc := hx.toll_support (sampleSites_finite 0 0 (u*k) hu) hi hj (by positivity) hA
  have hlong : ((tollLong A (u*k) x j K).card:ℝ) ≤ ε/3*L*t := by
    have hd := (Nat.cast_le (α:=ℝ)).mpr (toll_long_pack A (u*k) x j K)
    rw [Nat.cast_mul] at hd
    apply le_of_mul_le_mul_right _ hk'
    refine (hd.trans hj').trans ?_
    have hB' := (div_lt_iff₀' hε').mp hK
    have hl' : 1 ≤ L := hl
    linarith only [mul_le_mul_of_nonneg_right
      (hB'.le.trans (le_mul_of_one_le_right (by positivity) hl')) ht.le]
  refine ((Nat.cast_le (α:=ℝ)).mpr hc).trans ?_
  push_cast
  exact (add_le_add (add_le_add hI hJ) hlong).trans_eq (by unfold t L; ring)

end OracleCount.GridCone
