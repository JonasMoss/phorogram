module
public import GridCounts.PriceGapFinite
public import GridCounts.PriceMean
import Mathlib.Tactic

/-! # Uniform small-price bounds on the steep windows

For oracle/notes/ratio-one-general.md §5, conclusion of Theorem 2.
The density and slope bounds control the coordinate change on all
retained windows. Choose the tilt in (J) before shrinking the mesh.
A sufficiently large radius absorbs the boundary term in (3.2).
-/

open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f : ℝ → ℝ} {G : ℕ → ℝ} {δ : ℝ}

private theorem price_gap_bounds (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hδ : 0 < δ) :
    ∃ a > (0:ℝ), ∃ A > (0:ℝ), ∃ M > (0:ℝ),
    ∀ x ∈ Ioo (0:ℝ) 1, δ ≤ |deriv f x| →
      ((deriv f x)^2/f x)^((1:ℝ)/3) ∈ Icc a A ∧
      (f x)^(-(3:ℝ)/5) * |deriv f x|^(-(4:ℝ)/5) ≤ M := by
  obtain ⟨l,hl,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hf.continuousOn
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hf.continuousOn
  obtain ⟨D,hD⟩ := visit_density_slope hf
  have hl' := hp l hl
  have hr' := hp r hr
  have hD' := hD.nonneg
  refine ⟨(δ^2/f r)^((1:ℝ)/3),by positivity,((D+1)^2/f l)^((1:ℝ)/3),by positivity,
    (f l)^(-(3:ℝ)/5) * δ^(-(4:ℝ)/5),by positivity,?_⟩
  intro x hx hs
  have hx' := Ioo_subset_Icc_self hx
  have hfx := hp x hx'
  have hlo : f l ≤ f x := hmin hx'
  have hhi : f x ≤ f r := hmax hx'
  have hu : |deriv f x| ≤ D+1 := (hD.bound x hx).trans (le_add_of_nonneg_right zero_le_one)
  rw [← sq_abs (deriv f x)]
  refine ⟨⟨?_,?_⟩,?_⟩
  · gcongr
  · gcongr
  exact mul_le_mul (rpow_le_rpow_of_nonpos hl' hlo (by norm_num))
    (rpow_le_rpow_of_nonpos hδ hs (by norm_num)) (by positivity) (by positivity)

/-- Deduce the spread estimate from (3.2) and hypothesis (J). -/
theorem price_spread (hj : NoJump) (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hg : Tendsto (fun n => G n/cubeTime n) atTop atTop) : PriceSpread f G := by
  intro δ hδ ε hε
  obtain ⟨a,ha,A,hA,M,hM,hu⟩ := price_gap_bounds hf hp hδ
  obtain ⟨B,hB,hm⟩ := line_mean
  have hγ : 0 < ε/(4*A^((4:ℝ)/5)) := by positivity
  obtain ⟨b,hb,hψ⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0:ℝ) 1 from
    Ioo_mem_nhdsGT zero_lt_one).and (hj _ hγ)).exists
  obtain ⟨u₀,hu₀,hu₀'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hm
  obtain ⟨θ₀,hθ₀,hθ₀'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hψ
  let h := b/(2*M)
  have hh : 0 < h := by have := hb.1; unfold h; positivity
  let E := 2*B*(1/a)^((1:ℝ)/5)
  refine ⟨max 1 (E/ε),one_pos.trans_le (le_max_left _ _),?_⟩
  intro R hR
  have hR' := (le_max_left _ _).trans hR
  have he : E ≤ ε*R := (div_le_iff₀' hε).mp ((le_max_right _ _).trans hR)
  refine ⟨h,hh,?_⟩
  have ht := hg.const_div_atTop A
  have ht' := ht.pow 3
  rw [zero_pow (by decide : 3 ≠ 0)] at ht'
  filter_upwards [ht.eventually (gt_mem_nhds hu₀),ht'.eventually (gt_mem_nhds hθ₀)]
    with n hn hn'
  intro w hx hs
  obtain ⟨hd,hM'⟩ := hu w.x hx hs
  let d := ((deriv f w.x)^2/f w.x)^((1:ℝ)/3)
  let Λ := G n/cubeTime n
  have hΛ : 0 < Λ := w.grid.mesh
  have hd' : 0 < d := ha.trans_le hd.1
  have hu' := div_pos hd' hΛ
  have huA : d/Λ ≤ A/Λ := div_le_div_of_nonneg_right hd.2 hΛ.le
  have hm' := hu₀' (show d/Λ ∈ Ioo 0 u₀ from ⟨hu',huA.trans_lt hn⟩)
  have hj' := hθ₀' (show (d/Λ)^3 ∈ Ioo 0 θ₀ from
    ⟨pow_pos hu' _,(pow_le_pow_left₀ hu'.le huA 3).trans_lt hn'⟩)
  have htilt : priceTilt (f w.x) (deriv f w.x) (2*h) ≤ b := by
    rw [priceTilt,mul_assoc]
    refine (mul_le_mul_of_nonneg_left hM' (by positivity : 0 ≤ 2*h)).trans_eq ?_
    unfold h
    field_simp
  refine (price_gap_finite w (hp _ (Ioo_subset_Icc_self hx)) (abs_pos.mp (hδ.trans_le hs))
    hh hb.2.le htilt (d := d) rfl (u := d/Λ) rfl
    (B := B) (fun β hβ => hm' β hβ w.k w.pos) (γ := ε/(4*A^((4:ℝ)/5))) hj').trans ?_
  have hk : (w.k:ℝ)/Λ ≤ 4*R := by
    have hh' := (div_le_iff₀ hΛ).mpr w.grid.size
    linarith only [hh',hR']
  have hw : (w.k:ℝ)/Λ * (ε/(4*A^((4:ℝ)/5))) * d^((4:ℝ)/5) ≤ ε*R := by
    calc
      _ ≤ 4*R * (ε/(4*A^((4:ℝ)/5))) * A^((4:ℝ)/5) := by
        have hR₀ := one_pos.trans_le hR'
        have hdA : d ≤ A := hd.2
        gcongr
      _ = _ := by field_simp
  have hbnd : 2*B*(1/d)^((1:ℝ)/5) ≤ E := mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (one_div_le_one_div_of_le ha hd.1) (by norm_num))
    (by positivity)
  exact (add_le_add hw (hbnd.trans he)).trans_eq (by ring)

end OracleCount.GridCone
