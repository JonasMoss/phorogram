module
public import GridCounts.StableVariation
public import GridCounts.StableVariationWidth
public import GridCounts.StableAnchor
public import GridCounts.StableFar
import Mathlib.Tactic

/-! # Small total variation at missed optimal knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At loss δ L u the sum of absolute slope changes at the knots of
an optimum omitted by any near optimizer is small, uniformly in
the mesh. The count of these knots may still be large.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {R u ε q C T : ℝ} {k : ℕ}

theorem stable_width_tail (hε : 0 < ε) (he : C * √T ≤ ε/2*(q/2))
    (h : ∃ V : Path × Path → ℝ, Integrable V lineLaw ∧ (∫ p, V p ∂lineLaw) ≤ C * √T ∧
        ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧ ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
          (∑ i ∈ Finset.range j, min T (x (i+1)-x i)) ≤ V p) :
    ∃ E : Set (Path × Path), lineLaw.real E ≤ q/2 ∧ ∀ p ∉ E,
      ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
        2*(∑ i ∈ Finset.range j, min T (x (i+1)-x i)) ≤ ε := by
  obtain ⟨V,hV,hm,hv⟩ := h
  have ht : lineLaw.real {p | ε/2 ≤ V p} ≤ q/2 :=
    le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
      (hv.mono fun p hp => hp.1) hV _).trans (hm.trans he)) (half_pos hε)
  let Z := {p | ¬ ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
    turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
      (∑ i ∈ Finset.range j, min T (x (i+1)-x i)) ≤ V p}
  have hn : lineLaw.real Z = 0 := by
    have hZ : lineLaw Z = 0 := ae_iff.mp (hv.mono fun p hp => hp.2)
    rw [measureReal_def,hZ,ENNReal.toReal_zero]
  refine ⟨{p | ε/2 ≤ V p} ∪ Z,(measureReal_union_le _ _).trans (by rw [hn,add_zero]; exact ht),?_⟩
  intro p hp x j hx
  have hp' : p ∉ Z := fun hz => hp (Or.inr hz)
  have hV' : V p < ε/2 := not_le.mp fun hv => hp (Or.inl hv)
  linarith only [(not_not.mp hp') hx,hV']

theorem stable_subset_variation (hR : 1 ≤ R) :
    ∃ c > (0:ℝ), ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let L := (k:ℝ)*u
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, turnNear S 0 (u*k) (c*q^6*ε^5*L*u) (linePath p) x j →
          ∀ ⦃A : Set ℝ⦄, BestPath A (fee (linePath p) id 0) x j →
          turnNear S 0 (u*k) (c*q^6*ε^5*L*u) (linePath p) y m →
          missedTurn (linePath p) x j y m ≤ ε := by
  obtain ⟨C,hC,h⟩ := stable_variation_width R hR
  obtain ⟨D,hD,ha⟩ := stable_anchor hR
  let c := D/(2*(1+4*C)^5)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,fun q hq hq' => ?_⟩
  have hu₀ : ∀ᶠ u in 𝓝[>] (0:ℝ), c*R*u ≤ 1/4 := by
    have hl := (show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (c*R)
    rw [mul_zero] at hl
    exact hl.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hu₀,h,ha (q/2) (half_pos hq) (by linarith),self_mem_nhdsWithin]
    with u hu₀ h ha hu k hk hl hr ε hε hε'
  change 0 < u at hu
  let s := q*ε/(1+4*C)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := (div_le_one (by positivity : 0 < 1+4*C)).mpr
    ((mul_le_of_le_one_left hε.le hq').trans (by linarith))
  have hT : 0 < s^2 := by positivity
  have hT' : s^2 ≤ 1 := pow_le_one₀ hs.le hs'
  have he : C * √(s^2) ≤ ε/2*(q/2) := by
    rw [sqrt_sq hs.le]
    unfold s
    field_simp
    linarith
  obtain ⟨E,hE,hb⟩ := stable_width_tail hε he (h k hk hl hr _ hT hT')
  let L := (k:ℝ)*u
  let γ := c*q^6*ε^5*L*u
  have hγ : γ ≤ 1/4 := by
    have hh : c*q^6*ε^5 ≤ c := (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hε.le hε')).trans (mul_le_of_le_one_right hc.le (pow_le_one₀ hq.le hq'))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hh hr (zero_le_one.trans hl) hc.le) hu.le).trans hu₀
  have heq : D*(q/2)*((s^2)^2*√(s^2))*L*u = γ := by
    rw [sqrt_sq hs.le]
    unfold γ s c
    field_simp
  have hf := ha k hk hl hr _ hT hT'
  dsimp only at hf
  rw [heq] at hf
  let F := {p | ¬commonTurns k u (s^2) γ p}
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hf).trans_eq (add_halves q)),?_⟩
  intro p hp x y j m hx A hbest hy
  have ht : commonTurns k u (s^2) γ p := Classical.byContradiction fun h => hp (Or.inr h)
  refine (hbest.missedTurn_le hT ?_).trans (hb p (fun h => hp (Or.inl h))
    (hx.mono hγ))
  intro i hi
  obtain ⟨_,hi,hmiss⟩ := Finset.mem_filter.mp hi
  exact le_of_not_ge fun hlt => hmiss (ht hx hy i hi hlt)

theorem stable_variation (hR : 1 ≤ R) :
    ∃ c > (0:ℝ), ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let L := (k:ℝ)*u
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
          BestPath S (fee (linePath p) id 0) x j →
          turnNear S 0 (u*k) (c*q^6*ε^5*L*u) (linePath p) y m →
          missedTurn (linePath p) x j y m ≤ ε := by
  obtain ⟨c,hc,h⟩ := stable_subset_variation hR
  refine ⟨c,hc,fun q hq hq' => ?_⟩
  filter_upwards [h q hq hq',self_mem_nhdsWithin] with u h hu k hk hl hr ε hε hε'
  change 0 < u at hu
  obtain ⟨E,hE,he⟩ := h k hk hl hr ε hε hε'
  refine ⟨E,hE,?_⟩
  intro p hp x y j m hx hb hy
  exact he p hp (hx.turnNear_of_best (sampleSites_finite _ _ _ hu) hb (by positivity)) hb hy

end OracleCount.GridCone
