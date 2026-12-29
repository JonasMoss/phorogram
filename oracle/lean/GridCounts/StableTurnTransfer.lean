module
public import GridCounts.StableTransfer
public import GridCounts.StablePack
public import GridCounts.StableTurn
import Mathlib.Tactic

/-! # Probability of a disputed, nonflat turn

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use disjoint Gaussian translates toward the local chord. Each
translate of the event forces selection of the same knot and
precludes another near-optimal path avoiding it.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u s R H σ γ : ℝ} {n : ℕ}

theorem disputedTurn_prob (k : ℕ) (hu : 0 < u) (hR : 0 < R) (hH : 0 < H)
    (hn : 0 < n) (hσ : |σ| = 1) (hg : 0 ≤ γ) (hsz : 0 < s)
    (hcost : 2*γ*s < R/n*R) (hsmall : 10*R*H + 20*R^2 ≤ u) (z : ℝ) :
    lineLaw.real {p | disputedTurn (latticeSites 0 u) 0 (u*k) z s R σ γ (linePath p)} ≤
      exp 1 / n * lineLaw.real {p | splitUsed (latticeSites 0 u) 0 (u*k) z (linePath p)} +
        32*u^2/H^4 := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  by_cases hz : z ∈ latticeSites 0 u ∩ Ioo 0 (u*k)
  · obtain ⟨i,j,hij,hshift⟩ := jump_shift hu hz
    let W := fun v : Fin k → ℝ => readGrid (1/u) (gridPath v)
    have hm : ∀ a ∈ latticeSites 0 u ∩ Icc 0 (u*k), Measurable (fun v => W v a) :=
      fun a _ => (by unfold W readGrid; fun_prop)
    have he := measurableSet_disputedTurn hs hm z s R σ γ
    have hf := measurableSet_splitUsed hs hm z
    rw [stable_read hu (disputedTurn _ _ _ z s R σ γ) he (fun h => disputedTurn_congr h),
      stable_read hu (splitUsed _ _ _ z) hf (fun h => splitUsed_congr h)]
    let d := -(σ*(R/n))
    have hd : n*|d| ≤ R := by
      unfold d
      rw [abs_neg,abs_mul,hσ,one_mul,abs_of_pos (by positivity : 0 < R/n),
        mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    refine stable_pack hu hR hH hn hij he hf hd ?_ hsmall
    intro v hv a ha han
    have hz' : 0 < (a:ℝ)*(R/n) := by positivity
    have hl : R/n ≤ (a:ℝ)*(R/n) := le_mul_of_one_le_left (by positivity)
      (show (1:ℝ) ≤ a by exact_mod_cast ha)
    have hr : (a:ℝ)*(R/n) ≤ R := by
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr han) (by positivity : 0 ≤ R/n)).trans_eq ?_
      exact mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)
    have hcost' := hcost.trans_le (mul_le_mul_of_nonneg_right hl hR.le)
    have hv' : ∀ b ∈ latticeSites 0 u ∩ Icc 0 (u*k),
        W (v + stableShift i j (a*d)) b = W v b + if b=z then -(σ*((a:ℝ)*(R/n))) else 0 := by
      rw [show -(σ*((a:ℝ)*(R/n))) = a*d by unfold d; ring]
      exact hshift v (a*d)
    exact disputedTurn_shift hs hσ hg hsz hz' hr hcost' hv' hv
  · have he : {p | disputedTurn (latticeSites 0 u) 0 (u*k) z s R σ γ (linePath p)} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨⟨x,j,hx,i,hi,hp,hl,_⟩,_⟩
      exact hz (hx.1.interior (d := max s (x (i+2)-z))
        ⟨i,hi,hp,hl.trans (le_max_left ..),le_max_right ..⟩)
    rw [he,measureReal_empty]
    positivity

end OracleCount.GridCone
