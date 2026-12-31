module
public import GridCounts.PriceScaleDefs
public import GridCounts.PriceBins
public import GridCounts.PriceUnitMax
import Mathlib.Tactic

/-! # Finite-window minimizers in the unit-slope model

For oracle/notes/ratio-one-general.md §3, (3.2), and §5, Theorem 2.
Each candidate edge has cost v times its counterpart after dilation.
The correspondence preserves the full set of optimal knot counts.
-/

open Real Set OracleCount.Penalised.Local
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S T : Set ℝ} {F H : ℝ → ℝ → ℝ} {d v r s : ℝ}

private theorem dilation_counts (hd : 0 < d) (hv : 0 < v) (hr : d*r = s)
    (hs : ∀ a, a ∈ S ↔ d*a ∈ T)
    (he : ∀ a ∈ S ∩ Icc 0 r, ∀ b ∈ S ∩ Icc 0 r, a < b → F a b = v * H (d*a) (d*b)) :
    optimalCounts S F 0 r ⊆ optimalCounts T H 0 s := by
  have cost {x : ℕ → ℝ} {n : ℕ} (h : Route S 0 r x n) :
      pathCost F x 0 n = v * pathCost H (fun i => d*x i) 0 n := by
    unfold pathCost
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hlt := (Finset.mem_Ico.mp hi).2
    exact he _ (h.site hlt.le) _ (h.site hlt) (h.inc i hlt)
  rintro _ ⟨x,n,h₀,hn,hx,rfl⟩
  have hu := hx.route h₀ hn
  have hw : Route T 0 s (fun i => d*x i) n :=
    ⟨by simp [h₀],by rw [hn,hr],fun i hi => (hs _).mp (hx.mem i hi),
      fun i hi => mul_lt_mul_of_pos_left (hx.inc i hi) hd⟩
  refine ⟨_,n,hw.left,hw.right,⟨hw.mem,hw.inc,?_⟩,?_⟩
  · intro y m hyl hyr hm hi
    have hy : Route S 0 r (fun i => y i/d) m := by
      refine ⟨by simp [hyl.trans hw.left],?_,?_,fun i h => div_lt_div_of_pos_right (hi i h) hd⟩
      · rw [hyr.trans hw.right,← hr,mul_div_cancel_left₀ _ hd.ne']
      intro i h
      rw [hs,mul_div_cancel₀ _ hd.ne']
      exact hm i h
    have hb := hx.best _ m (hy.left.trans h₀.symm) (hy.right.trans hn.symm) hy.mem hy.inc
    rw [cost hu,cost hy,mul_le_mul_iff_right₀ hv] at hb
    simpa only [mul_div_cancel₀ _ hd.ne'] using hb
  rw [hw.mono.injOn.ncard_image,hu.mono.injOn.ncard_image]

theorem leastBins_dilation (hd : 0 < d) (hv : 0 < v) (hr : d*r = s)
    (hs : ∀ a, a ∈ S ↔ d*a ∈ T)
    (he : ∀ a ∈ S ∩ Icc 0 r, ∀ b ∈ S ∩ Icc 0 r, a < b → F a b = v * H (d*a) (d*b)) :
    leastBins S F 0 r = leastBins T H 0 s := by
  suffices optimalCounts S F 0 r = optimalCounts T H 0 s by rw [leastBins,leastBins,this]
  refine Subset.antisymm (dilation_counts hd hv hr hs he)
    (dilation_counts (inv_pos.mpr hd) (inv_pos.mpr hv) ?_ ?_ ?_)
  · rw [← hr,inv_mul_cancel_left₀ hd.ne']
  · intro a
    rw [hs,mul_inv_cancel_left₀ hd.ne']
  have site {a : ℝ} (ha : a ∈ T ∩ Icc 0 s) : d⁻¹*a ∈ S ∩ Icc 0 r := by
    rw [mem_inter_iff,hs,mul_inv_cancel_left₀ hd.ne']
    exact ⟨ha.1,mul_nonneg (inv_pos.mpr hd).le ha.2.1,
      (inv_mul_le_iff₀ hd).mpr (ha.2.2.trans_eq hr.symm)⟩
  intro a ha b hb hab
  rw [he _ (site ha) _ (site hb) (mul_lt_mul_of_pos_left hab (inv_pos.mpr hd)),
    mul_inv_cancel_left₀ hd.ne',mul_inv_cancel_left₀ hd.ne',inv_mul_cancel_left₀ hv.ne']

variable {k : ℕ} {Λ σ : ℝ}

/-- Heights have to be matched only at knots inside the finite window. -/
theorem gaussBins_line (hΛ : 0 < Λ) (hv : 0 < v) (hσ : σ ≠ 0) (β : ℝ)
    (hd : 0 < d) (hd' : d = (σ^2/v)^((1:ℝ)/3)) (p : Path × Path) :
    gaussBins Λ σ (β*Λ^(-(6:ℝ)/5))
        (√(v/d) • lineGrid k 0 (priceMesh Λ v σ) p) =
      Λ^(-(1:ℝ)/5) * (lineBins k (priceMesh Λ v σ) (priceTilt v σ β) p:ℝ) := by
  have hd₃ : d^3 = σ^2/v := by
    rw [hd',← rpow_mul_natCast (by positivity)]
    norm_num
  let u := priceMesh Λ v σ
  have hu : u = d/Λ := by rw [hd']; rfl
  let Y := readGrid Λ (√(v/d) • lineGrid k 0 u p)
  have hY {a} (ha : a ∈ latticeSites 0 (1/Λ) ∩ Icc 0 ((k:ℝ)/Λ)) :
      Y a = √(v/d)*(linePath p (d*a) - linePath p 0) := by
    obtain ⟨i,rfl⟩ := unit_site_idx hΛ ha.1 ha.2
    unfold Y
    rw [readGrid_knot hΛ,Pi.smul_apply,smul_eq_mul,lineGrid,zero_add,hu,
      show d/Λ*(i.val:ℝ) = d*(i.val/Λ) by ring]
  rw [show -(1:ℝ)/5 = -(1/5:ℝ) by norm_num,rpow_neg hΛ.le,inv_mul_eq_div,gaussBins,lineBins]
  congr 2
  refine leastBins_dilation hd hv ?_ ?_ ?_
  · rw [show priceMesh Λ v σ = d/Λ from hu]
    ring
  · intro a
    simp only [latticeSites,mem_range,zero_add]
    refine exists_congr fun j => ?_
    rw [show priceMesh Λ v σ = d/Λ from hu,show d/Λ*(j:ℝ) = d*(1/Λ*j) by ring,
      mul_right_inj' hd.ne']
  intro a ha b hb hab
  have hpos := (sub_pos.mpr hab).ne'
  unfold Y u at hY
  rw [fee,fee,energy,energy,linear_bias,targetBias_id hab,
    targetBias_id (mul_lt_mul_of_pos_left hab hd),hY hb,hY ha,← mul_sub,
    sub_sub_sub_cancel_right,mul_pow,sq_sqrt (by positivity),← mul_sub,mul_pow,hd₃,
    priceTilt_scale hΛ hv hσ]
  field_simp

end OracleCount.GridCone
