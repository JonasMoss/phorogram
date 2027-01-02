module
public import GridCounts.TieUniform
import Mathlib.Tactic

/-! # Oracle and reflected fits on the same window law

For oracle/notes/ratio-one-general.md, §5, Step 3a.
A Lipschitz derivative gives the oracle oscillation bound directly.
Choose one window kernel for both comparisons and all cutoffs.
-/

open MeasureTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G b : ℕ → ℝ}
  {ζ R : ℝ} {L : ℝ≥0}

theorem oracle_gap (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hfine : Tendsto (fun n => G n/cubeTime n) atTop atTop)
    (hu : Tendsto (fun n => (G n/cubeTime n)^((17:ℝ)/5)*(log (n:ℝ)/cubeTime n)) atTop (𝓝 0))
    (hz : 0 < ζ) (hR : 0 < R) :
    FixedGap f (fun _ => f) G ζ R := by
  obtain ⟨_,hD⟩ := visit_density_slope hf
  refine fixed_gap hf hp hfine hu hz hR (Eventually.of_forall fun _ => hD) ?_
  intro η hη
  have h := hu.const_mul ((L:ℝ)*(2*R))
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hη),(tie_regime hfine hu).root,
    hfine.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with n hn ht hΛ hlog x hx y hy hxy
  have hi {z : ℝ} (hz' : z ∈ Icc ζ (1-ζ)) : z ∈ Ioo (0:ℝ) 1 :=
    ⟨hz.trans_le hz'.1,hz'.2.trans_lt (sub_lt_self _ hz)⟩
  have hd := hl.dist_le_mul x (Ioo_subset_Icc_self (hi hx)) y (Ioo_subset_Icc_self (hi hy))
  rw [Real.dist_eq,Real.dist_eq,derivWithin_of_mem_nhds (Icc_mem_nhds (hi hx).1 (hi hx).2),
    derivWithin_of_mem_nhds (Icc_mem_nhds (hi hy).1 (hi hy).2)] at hd
  change 1 ≤ log (n:ℝ) at hlog
  refine le_trans ?_ (le_of_lt hn)
  have hw : |x-y| ≤ 2*R*(log (n:ℝ)/cubeTime n) := by
    rw [← mul_div_assoc,le_div_iff₀' ht]
    exact hxy.trans (le_mul_of_one_le_right (by positivity) hlog)
  exact (mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hw L.coe_nonneg))
    (Real.rpow_pos_of_pos hΛ ((17:ℝ)/5)).le).trans_eq (by ring)

omit [IsProbabilityMeasure (densLaw f)] in
theorem shared_gap (ha : FixedGap f (fun _ => f) G ζ R) (hb : ReflectedGap f b G ζ R) :
    ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      let T := cubeTime n
      ∀ {k : ℕ} {x l r : ℝ} {t : Fin (k+1) → Icc l r},
        x ∈ Icc ζ (1-ζ) → ζ ≤ l → r ≤ 1-ζ → WindowGrid T (G n/T) x R t → 0 < k →
        ∃ (J : Measure (LocalPoints × WindowPath l r)) (_ : IsProbabilityMeasure J),
          StrongWindow f n l r C (K/T) (K/T) J ∧
          WindowGapBound f n (G n) l r x ε (fun _ => f) (fun _ => deriv f x) J ∧
          ∀ χ, LocalCutoff ζ x χ → WindowGapBound f n (G n) l r x ε
            (kernelPilot (b n)) (cutSlope χ (b n) x) J := by
  obtain ⟨C,hC,K,hK,hj⟩ := ha.1
  refine ⟨C,hC,K,hK,fun ε he => ?_⟩
  filter_upwards [hj,ha.2 C hC K hK ε he,hb.2 C hC K hK ε he] with n h ha' hb'
  intro T k x l r t hx hl hr ht hk
  obtain ⟨hlr,hsize⟩ := ht.length_bound hk
  obtain ⟨J,hJ,hc⟩ := h ht.left hlr.le ht.right hsize
  exact ⟨J,hJ,hc,ha' hx hl hr ht hk hc rfl,fun χ hχ => hb' hx hl hr ht hk hc ⟨χ,hχ,rfl⟩⟩

end OracleCount.GridCone
