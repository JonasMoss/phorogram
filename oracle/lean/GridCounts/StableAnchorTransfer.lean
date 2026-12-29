module
public import GridCounts.StableAnchorMeas
public import GridCounts.StableAnchorForce
public import GridCounts.StableTransfer
public import GridCounts.StablePack
import Mathlib.Tactic

/-! # Gaussian comparison for disputed large turns

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
Translate along a single coordinate towards the local chord.
Every translated sample forces an incident long bin, so the
comparison can be summed against the number of long bins.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local

theorem anchor_wide_compare {u T b H σ γ : ℝ} {n : ℕ} (k : ℕ) (hu : 0 < u) (hT : 0 < T) (hb : 0 < b)
    (hH : 0 < H) (hn : 0 < n) (hσ : |σ| = 1) (hg : 0 ≤ γ)
    (hcost : 4*γ < T*(T*b/4/n)) (hsmall : 10*(T*b/4)*H + 20*(T*b/4)^2 ≤ u) (z : ℝ) :
    lineLaw.real {p | anchorWide (latticeSites 0 u) 0 (u*k) z T b σ γ (linePath p)} ≤
      exp 1 / n * lineLaw.real {p | anchorUsed (latticeSites 0 u) 0 (u*k) z T (linePath p)} +
        32*u^2/H^4 := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  by_cases hz : z ∈ latticeSites 0 u ∩ Ioo 0 (u*k)
  · obtain ⟨i,j,hij,hshift⟩ := jump_shift hu hz
    let W := fun v : Fin k → ℝ => readGrid (1/u) (gridPath v)
    have hm : ∀ a ∈ latticeSites 0 u ∩ Icc 0 (u*k), Measurable (fun v => W v a) :=
      fun a _ => (by unfold W readGrid; fun_prop)
    have he := measurableSet_anchorWide hs hm z T b σ γ
    have hf := measurableSet_anchorUsed hs hm z T
    rw [stable_read hu (anchorWide _ _ _ z T b σ γ) he (fun h => anchorWide_congr h),
      stable_read hu (anchorUsed _ _ _ z T) hf (fun h => anchorUsed_congr hs h)]
    let D := T*b/4
    have hD : 0 < D := by unfold D; positivity
    let d := σ*(D/n)
    have hd : n*|d| ≤ D := by
      unfold d
      rw [abs_mul,hσ,one_mul,abs_of_pos (by positivity : 0 < D/n),
        mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    refine stable_pack hu hD hH hn hij he hf hd ?_ hsmall
    intro v hv a ha han
    have hz' : 0 < (a:ℝ)*(D/n) := by positivity
    have hl : D/n ≤ (a:ℝ)*(D/n) := le_mul_of_one_le_left (by positivity)
      (show (1:ℝ) ≤ a by exact_mod_cast ha)
    have hr : (a:ℝ)*(D/n) ≤ D := by
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr han) (by positivity : 0 ≤ D/n)).trans_eq ?_
      exact mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)
    have hcost' := hcost.trans_le (mul_le_mul_of_nonneg_left hl hT.le)
    have hv' : ∀ b ∈ latticeSites 0 u ∩ Icc 0 (u*k),
        W (v + stableShift i j (a*d)) b = W v b + if b=z then σ*((a:ℝ)*(D/n)) else 0 := by
      rw [show σ*((a:ℝ)*(D/n)) = a*d by unfold d; ring]
      exact hshift v (a*d)
    obtain ⟨⟨x,m,hx,t,ht,hp,h₁,h₂,hturn⟩,_⟩ := hv
    obtain ⟨hu',hn'⟩ := anchor_shift_local hs hσ hg hT hb hz' hr hcost' hv' hx ht hp h₁ h₂ hturn
    exact ⟨hu',fun h => hn' (anchorWide.dispute h)⟩
  · have he : {p | anchorWide (latticeSites 0 u) 0 (u*k) z T b σ γ (linePath p)} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨⟨x,j,hx,i,hi,hp,_⟩,_⟩
      exact hz (hx.1.interior (d := max (z-x i) (x (i+2)-z))
        ⟨i,hi,hp,le_max_left ..,le_max_right ..⟩)
    rw [he,measureReal_empty]
    positivity

theorem anchor_compare {u T H σ γ : ℝ} {n : ℕ} (k : ℕ) (hu : 0 < u) (hT : 0 < T)
    (hH : 0 < H) (hn : 0 < n) (hσ : |σ| = 1) (hg : 0 ≤ γ)
    (hcost : 4*γ < T*(T*u/4/n)) (hsmall : 10*(T*u/4)*H + 20*(T*u/4)^2 ≤ u) (z : ℝ) :
    lineLaw.real {p | anchorDispute (latticeSites 0 u) 0 (u*k) z T σ γ (linePath p)} ≤
      exp 1 / n * lineLaw.real {p | anchorUsed (latticeSites 0 u) 0 (u*k) z T (linePath p)} +
        32*u^2/H^4 := by
  simp_rw [← anchorWide_iff (lattice_sep 0 hu)]
  exact anchor_wide_compare k hu hT hu hH hn hσ hg hcost hsmall z

end OracleCount.GridCone
