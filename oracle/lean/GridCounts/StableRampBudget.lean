module
public import GridCounts.StableRampBad
public import GridCounts.StableRampMean
public import GridCounts.StableVariationWidth
import Mathlib.Tactic

/-! # An integrable bound for the simultaneous interval test

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The deterministic correction uses only one optimum for all intervals. Its mean is bounded by the expected total width after truncation at the grid spacing.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_ramp_mean {R : ℝ} (hR : 1 ≤ R) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ {γ H d h : ℝ} {n : ℕ}, 0 < d → d ≤ 1 → (n:ℝ)*d ≤ u*k → 0 < γ → 0 ≤ h →
        3*γ + 2*h^2*d ≤ 2*h*H →
        ∃ V : Path × Path → ℝ, Integrable V lineLaw ∧
          (∫ p, V p ∂lineLaw) ≤ K*(1+h)*h^2*√d ∧ ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧
          γ*((rampBad (latticeSites 0 u) (u*k) γ H d n (linePath p)).card:ℝ) ≤ V p := by
  obtain ⟨C,hC,hw⟩ := stable_variation_width R hR
  have hR' := zero_lt_one.trans_le hR
  refine ⟨4*(2*R+1)*R+2*C,by positivity,?_⟩
  filter_upwards [hw,self_mem_nhdsWithin] with u hw hu k hk hl hr γ H d h n hd hd' hn hγ hh he
  change 0 < u at hu
  rw [mul_comm] at hr
  obtain ⟨V,hV,hm,hv⟩ := hw k hk hl (by rwa [mul_comm]) d hd hd'
  let S := latticeSites 0 u
  let f := fun (i : ℕ) p => rampLoss S (u*k) (i*d) (((i:ℝ)+1)*d) h (linePath p)
  have h₁ (i) (hi : i ∈ range n) : Integrable (f i) lineLaw ∧
      (∫ p, f i p ∂lineLaw) ≤ 4*(2*(u*k)+h)*h^2*√d*d := by
    obtain ⟨ha,hab,hb⟩ := ramp_grid_in hd hn hi
    have h' := rampLoss_mean hu hk ha hab hb hh
    rw [show ((i:ℝ)+1)*d-i*d = d by ring] at h'
    exact h'
  have hi := integrable_finsetSum (range n) fun i hi => (h₁ i hi).1
  refine ⟨fun p => (∑ i ∈ range n, f i p) + 2*h^2*V p,hi.add (hV.const_mul _),?_,?_⟩
  · rw [integral_add hi (hV.const_mul _),integral_const_mul,
      integral_finsetSum _ fun i hi => (h₁ i hi).1]
    refine (add_le_add (sum_le_sum fun i hi => (h₁ i hi).2)
      (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*h^2))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    have hm' : 2*(u*k)+h ≤ (2*R+1)*(1+h) := by nlinarith [mul_nonneg hR'.le hh]
    calc
      _ = 4*(2*(u*k)+h)*h^2*√d*(n*d)+2*h^2*(C*√d) := by ring
      _ ≤ 4*((2*R+1)*(1+h))*h^2*√d*R+2*h^2*(C*√d)*(1+h) := by
        apply add_le_add
        · gcongr
          exact hn.trans hr
        · exact le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring
  · filter_upwards [hv] with p hp
    obtain ⟨x,j,h₀,hr',ht⟩ := lattice_best_path (a:=0) (l:=0) (r:=u*k)
      (fee (linePath p) id 0) hu ⟨0,by simp⟩ ⟨k,by simp⟩ (by positivity)
    have hx := ht.route h₀ hr'
    have hf := sampleSites_finite 0 0 (u*k) hu
    have hb := hp.2 (hx.turnNear_of_best hf ht (by norm_num))
    have hc := (hx.rampBad_le ht hf hd hn hh he).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*h^2)))
    exact ⟨(by positivity : 0 ≤ γ*((rampBad S (u*k) γ H d n (linePath p)).card:ℝ)).trans hc,hc⟩

end OracleCount.GridCone
