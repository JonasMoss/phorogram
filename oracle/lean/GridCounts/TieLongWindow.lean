module
public import GridCounts.TieLong
public import GridCounts.TieGap
public import GridCounts.TieSplit
import Mathlib.Tactic

/-! # From cost comparison to a near-tie count plus one sample envelope

For oracle/notes/ratio-one-general.md, §5, Step 3a(a,b,e). On a fixed
window, the sample bound for long bins applies simultaneously to both
fits once the comparison error is at most half a unit of scaled loss.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {n j k : ℕ} {a T G A B β₀ H K u ω ε : ℝ} {N g q : ℝ → ℝ}
  {x y : ℕ → ℝ} {z : Fin n → ℝ}

private theorem one_bin {S : Set ℝ} {L : ℝ → ℝ}
    (hx : BestPath S (histogramFee L g 0) x j) (hl : x 0 = A) (hr : x j = B) :
    pathCost (histogramFee L g 0) x 0 j ≤ histogramFee L g 0 A B := by
  rw [← hl,← hr]
  by_cases hj : j = 0
  · subst j
    simp [histogramFee,pathCost]
  let v := fun i : ℕ => if i = 0 then x 0 else x j
  have hm (i) (_ : i ≤ 1) : v i ∈ S := by
    unfold v
    split <;> exact hx.mem _ (by omega)
  have hi (i : ℕ) (h : i < 1) : v i < v (i+1) := by
    have : i = 0 := by omega
    subst i
    exact hx.mono (Nat.pos_of_ne_zero hj) le_rfl
  have hb := hx.best v 1 rfl rfl hm hi
  rw [pathCost_single] at hb
  exact hb

theorem StepWindow.tie_excess (h : StepWindow n T G a A B β₀ H K u ω (leftCDF z) N g q)
    (hz : EqOn (leftCDF z) (observedMass n (draw n z)) (latticeSites a (1/G)))
    (hb : 0 ≤ β₀) (he : H*K*stepRate (G/T) 0 u ω ≤ ε) (hε : 2*ε ≤ 1)
    (hx : BestPath (latticeSites a (1/G)) (histogramFee (leftCDF z) g 0) x j)
    (hy : BestPath (latticeSites a (1/G)) (histogramFee N q 0) y k)
    (hxl : x 0 = A) (hxr : x j = B) (hyl : y 0 = A) (hyr : y k = B) :
    let F := histogramFee (observedMass n (draw n z)) g 0
    (n:ℝ)*(pathCost F x 0 j - F A B) ≤ 1 ∧ (n:ℝ)*(pathCost F y 0 k - F A B) ≤ 1 := by
  let F := histogramFee (observedMass n (draw n z)) g 0
  have hcost (p r : ℝ) (hp : p ∈ latticeSites a (1/G)) (hr : r ∈ latticeSites a (1/G)) :
      histogramFee (leftCDF z) g 0 p r = F p r := by
    unfold F histogramFee
    rw [hz hp,hz hr]
  have hpath {v : ℕ → ℝ} {i : ℕ} (hv : Route (latticeSites a (1/G)) A B v i) :
      pathCost (histogramFee (leftCDF z) g 0) v 0 i = pathCost F v 0 i :=
    hv.cost_eq (fun p hp r hr _ => hcost p r hp.1 hr.1)
  have ha := hx.route hxl hxr
  have h₁ := one_bin hx hxl hxr
  have h₂ := (h.zero_gaps hb he hx hy hxl hxr hyl hyr).2
  rw [hpath ha,hcost A B (hxl ▸ hx.mem _ (Nat.zero_le j)) (hxr ▸ hx.mem _ le_rfl)] at h₁
  rw [tieFee_cost,tieFee_cost,hpath ha,hpath (hy.route hyl hyr)] at h₂
  have hu := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n)
  change (n:ℝ)*(pathCost F x 0 j - F A B) ≤ 1 ∧ (n:ℝ)*(pathCost F y 0 k - F A B) ≤ 1
  constructor <;> linarith only [hu,h₂,hε]

theorem tie_long_window {m M E D R : ℝ} (hm : 0 < m) (hM : m ≤ M) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
      {n : ℕ} {a T G A B w : ℝ}, VisitData f n T G A B m M E R →
      M*R/T ≤ 1/2 → 0 < w → w ≤ R → 2 ≤ (n:ℝ)*(m*w/T) →
      ∃ V : (Fin n → ℝ) → ℝ, Measurable V ∧ (∀ z, 0 ≤ V z) ∧
        Integrable (fun z => V z ^ 2) (iidLaw (densLaw f) n) ∧
        (∫ z, V z ^ 2 ∂iidLaw (densLaw f) n) ≤ C/w ∧
        ∀ᵐ z ∂iidLaw (densLaw f) n, ∀ {β₀ H K u ω ε : ℝ} {N g q : ℝ → ℝ}
          {x y : ℕ → ℝ} {j k : ℕ} (hs : (latticeSites a (1/G) ∩ Icc A B).Finite),
          StepWindow n T G a A B β₀ H K u ω (leftCDF z) N g q →
          0 ≤ β₀ → H*K*stepRate (G/T) 0 u ω ≤ ε → 2*ε ≤ 1 → BoundedSlope A B D g →
          BestPath (latticeSites a (1/G)) (histogramFee (leftCDF z) g 0) x j →
          BestPath (latticeSites a (1/G)) (histogramFee N q 0) y k →
          x 0 = A → x j = B → y 0 = A → y k = B →
          |(j:ℝ)-k| ≤ (tieSites hs (w/T) ε (tieFee n N q)).card + 4*V z := by
  obtain ⟨C,hC,h⟩ := tie_long (D := D) (E := E) hm hM hR
  refine ⟨C,hC,?_⟩
  intro f _ n a T G A B w hd hbig hw hwR hc
  obtain ⟨V,hv,hv₀,hi,hv',hbound⟩ := h hd hbig hw hwR hc
  refine ⟨V,hv,hv₀,hi,hv',?_⟩
  filter_upwards [hbound,step_budget_ae f n a G] with z hlong hz
  intro β₀ H K u ω ε N g q x y j k hs hstep hb he hε hg hx hy hxl hxr hyl hyr
  obtain ⟨h₁,h₂⟩ := hstep.tie_excess hz hb he hε hx hy hxl hxr hyl hyr
  refine (hstep.tie_count hs hb he hx hy hxl hxr hyl hyr (w/T)).trans (add_le_add le_rfl ?_)
  linarith only [hlong hx hxl hxr hg h₁,hlong hy hyl hyr hg h₂]

end OracleCount.GridCone
