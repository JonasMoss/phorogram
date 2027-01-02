module
public import GridCounts.PriceUnitLimit
public import GridCounts.PriceShift
public import GridCounts.RatioPhysical
import Mathlib.Tactic

/-! # Gaussian unit-interval second moment

For oracle/notes/ratio-one-general.md §3, Corollary 3, (3.2).
Translate a unit interval into the finite grid starting at the preceding
site. A single square-integrable envelope controls the knots of every
optimal subpath of the two-sided Brownian lattice in this interval.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


private theorem unit_rebase {k j : ℕ} {u b p : ℝ} {ω : Path × Path} {x : ℕ → ℝ}
    (hu : 0 < u) (hx : BestPath (latticeSites b u) (fee (linePath ω) id p) x j)
    (hl : b ≤ x 0) (hr : x j - b ≤ (k:ℝ)/(1/u)) :
    (j:ℝ)/(1/u)^((1:ℝ)/5) ≤ unitMax (1/u) p (lineGrid k b u ω) := by
  have hh := hx.price_shift b (linePath ω b)
  rw [sub_self,← one_div_one_div u] at hh
  have hi : 0 < 1/u := one_div_pos.mpr hu
  let y := fun i => x i-b
  let S := latticeSites 0 (1/(1/u))
  let Y := fun z => linePath ω (b+z) - linePath ω b
  let W := readGrid (1/u) (lineGrid k b u ω)
  have he (v : ℝ) (hv : v ∈ S ∩ Icc (y 0) (y j)) : W v = Y v := by
    obtain ⟨i,rfl⟩ := unit_site_idx hi hv.1 (Icc_subset_Icc (sub_nonneg.mpr hl) hr hv.2)
    unfold W Y
    rw [readGrid_knot hi,lineGrid,show (i.val:ℝ)/(1/u) = u*i.val by simp [div_eq_mul_inv,mul_comm]]
  have hf : ∀ v ∈ S ∩ Icc (y 0) (y j), ∀ w ∈ S ∩ Icc (y 0) (y j), v < w →
      fee W id p v w = fee Y id p v w := by
    intro v hv w hw _
    rw [fee,fee,energy,energy,he v hv,he w hw]
  have h : BestPath S (fee W id p) y j := by
    refine ⟨hh.mem,hh.inc,?_⟩
    intro z m h₀ hm hmem hinc
    have hz : Route S (y 0) (y j) z m := ⟨h₀,hm,hmem,hinc⟩
    rw [(hh.route rfl rfl).cost_eq hf,hz.cost_eq hf]
    exact hh.best z m h₀ hm hmem hinc
  exact h.le_unitMax hi (sub_nonneg.mpr hl) hr

private theorem unit_start (a L : ℝ) {u : ℝ} (hu : 0 < u) :
    ∃ b ∈ latticeSites a u, b ≤ L ∧ L < b+u := by
  let i := ⌊(L-a)/u⌋
  have h₁ := (le_div_iff₀ hu).mp (Int.floor_le ((L-a)/u))
  have h₂ := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one ((L-a)/u))
  exact ⟨a+u*i,⟨i,rfl⟩,by unfold i; linarith,by unfold i; linarith⟩

/-- The constant is uniform in the offset, interval and signed price.
The endpoints and minimizing path can depend arbitrarily on the noise. -/
theorem price_unit :
    ∃ B > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ a L β : ℝ, |β| ≤ 1 →
      ∃ V : Path × Path → ℝ, Measurable V ∧ Integrable (fun p => V p ^ 2) lineLaw ∧
        (∫ p, V p ^ 2 ∂lineLaw) ≤ B ∧ ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧
          ∀ {x : ℕ → ℝ} {j : ℕ}, BestPath (latticeSites a u)
            (fee (linePath p) id (β*(u^3)^((2:ℝ)/5))) x j →
            L ≤ x 0 → x j ≤ L+1 → (j:ℝ)+1 ≤ (1/u)^((1:ℝ)/5)*V p := by
  obtain ⟨B,hB,hm⟩ := unit_limit
  have ht : Tendsto (fun u : ℝ => 1/u) (𝓝[>] 0) atTop := by
    simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine ⟨2*B+2,by positivity,?_⟩
  filter_upwards [ht.eventually hm,ht.eventually_ge_atTop 1,self_mem_nhdsWithin] with u h h1 hu
  change 0 < u at hu
  intro a L β hβ
  obtain ⟨b,hb,hl,hr⟩ := unit_start a L hu
  let Λ := 1/u
  let k := ⌈Λ⌉₊+1
  have hΛ : 0 < Λ := one_div_pos.mpr hu
  have hk : 0 < k := Nat.succ_pos _
  have hk' : (k:ℝ) ≤ 3*Λ := by
    unfold k
    push_cast
    change 1 ≤ Λ at h1
    linarith [Nat.ceil_lt_add_one hΛ.le]
  have hw : 1+u ≤ (k:ℝ)/Λ := by
    rw [le_div_iff₀ hΛ,add_mul,one_mul,show u*Λ = 1 by unfold Λ; field_simp]
    simpa only [k,Nat.cast_add,Nat.cast_one] using add_le_add_left (Nat.le_ceil Λ) 1
  have hp : (u^3)^((2:ℝ)/5) = Λ^(-(6:ℝ)/5) := by
    rw [← rpow_natCast_mul hu.le,show Λ = u⁻¹ from one_div _,inv_rpow hu.le,← rpow_neg hu.le]
    norm_num
  let q := β*Λ^(-(6:ℝ)/5)
  let F := unitMax (k := k) Λ q
  let V := fun ω => F (lineGrid k b u ω)
  have hg := lineGrid_law k b hu
  have hf := measurable_unitMax (k := k) hΛ q
  have hv : Measurable V := hf.comp hg.measurable
  have hv₀ (ω) : 0 ≤ V ω := unitMax_nonneg hΛ q _
  let Q := (normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)).map gridPath
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_gridPath.aemeasurable).mpr inferInstance
  have hi : Integrable (fun ω => V ω ^ 2) lineLaw :=
    hg.integrable_comp_of_integrable (unitMax_integrable h1 q Q)
  have he : (∫ ω, V ω ^ 2 ∂lineLaw) ≤ B := by
    have hs := h hk hk' hβ
    simp only [one_div_one_div] at hs
    change (∫ z, F z ^ 2 ∂Q) ≤ B at hs
    unfold Q at hs
    rw [← hg.map_eq,integral_map hg.measurable.aemeasurable
      (hf.pow_const 2).aestronglyMeasurable] at hs
    exact hs
  have hbound (ω) : (V ω+1)^2 ≤ 2*V ω^2+2 := by nlinarith [sq_nonneg (V ω-1)]
  have hi' : Integrable (fun ω => 2*V ω^2+2) lineLaw :=
    (hi.const_mul 2).add (integrable_const _)
  have hvi : Integrable (fun ω => (V ω+1)^2) lineLaw := by
    refine hi'.mono' ((hv.add_const 1).pow_const 2).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hbound ω
  refine ⟨fun ω => V ω+1,hv.add_const _,hvi,(integral_mono hvi hi' hbound).trans ?_,?_⟩
  · rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul, integral_const,
      probReal_univ,one_smul]
    linarith
  filter_upwards with ω
  refine ⟨add_nonneg (hv₀ ω) zero_le_one,?_⟩
  intro x j hx hxl hxr
  rw [← latticeSites_eq_of_mem hb,hp] at hx
  have hj := unit_rebase hu hx (hl.trans hxl) (show x j-b ≤ (k:ℝ)/Λ by linarith)
  rw [mul_add,mul_one]
  exact add_le_add ((div_le_iff₀' (rpow_pos_of_pos hΛ _)).mp hj)
    (one_le_rpow h1 (by norm_num))

end OracleCount.GridCone
