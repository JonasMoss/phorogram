module
public import GridCounts.VisitEnergyPath
public import GridCounts.ConeLattice
public import GridCounts.ConeSamplePrice
import Mathlib.Tactic

/-! # Local energy of sample minimizers

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). On an interval
of natural length at most R, the path energy through the centred knots
is bounded by the energy of the end-to-end chord plus a constant. The
constant is uniform in the density and target subject to the indicated
slope bounds, both signs of the price, and all choices in ties.
-/

open Real Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {a T G β β₀ R A B D E : ℝ} {n j : ℕ} {x : ℕ → ℝ}
  {M Y f q : ℝ → ℝ}

theorem BestPath.visit_subsidy {F : ℝ → ℝ → ℝ}
    (hx : BestPath (latticeSites a (1/G)) F x j)
    (ht : 0 < T) (hg : 0 < G) (hn : T^3 = (n:ℝ))
    (hgrid : 1 ≤ G/T) (hβ : |β| ≤ β₀) :
    (n:ℝ)*(2*j*max (-samplePrice n T G β) 0) ≤ 2*β₀*(T*(x j-x 0)) := by
  have h₀ := (abs_nonneg β).trans hβ
  have h₁ : (j:ℝ)*(1/G) ≤ x j-x 0 := by
    have hs (i) (hi : i ∈ Finset.range j) : 1/G ≤ x (i+1)-x i :=
      lattice_sep a (by positivity) _ (hx.mem _ (Finset.mem_range.mp hi).le)
        _ (hx.mem _ (Finset.mem_range.mp hi)) (hx.inc _ (Finset.mem_range.mp hi))
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_range_sub]
      using Finset.sum_le_sum hs
  have h₂ : (G/T)^(-(6:ℝ)/5) ≤ T/G := by
    calc
      _ ≤ (G/T)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hgrid (by norm_num)
      _ = _ := by rw [Real.rpow_neg_one,inv_div]
  have hn' : 0 < (n:ℝ) := hn ▸ pow_pos ht 3
  have hp : max (-samplePrice n T G β) 0 ≤ β₀*(T/G)/(n:ℝ) := by
    refine max_le ?_ (by positivity)
    rw [samplePrice,← neg_div,← neg_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul ((neg_le_abs β).trans hβ)
      h₂ (by positivity) h₀) hn'.le
  calc
    _ ≤ (n:ℝ)*(2*j*(β₀*(T/G)/(n:ℝ))) := by gcongr
    _ = 2*β₀*(T*((j:ℝ)*(1/G))) := by field_simp
    _ ≤ _ := by gcongr

theorem BestPath.visit_energy
    (hx : BestPath (latticeSites a (1/G)) (histogramFee M q (samplePrice n T G β)) x j)
    (h : CentredOn (latticeSites a (1/G) ∩ Icc A B) M f Y)
    (hf : BoundedSlope A B E f) (hq : BoundedSlope A B D q)
    (hA : A ≤ x 0) (hB : x j ≤ B) (ht : 0 < T) (hg : 0 < G) (hn : T^3 = (n:ℝ))
    (hgrid : 1 ≤ G/T) (hβ : |β| ≤ β₀) (hR : T*(x j-x 0) ≤ R) :
    (n:ℝ) * ∑ i ∈ Finset.range j, (Y (x (i+1))-Y (x i))^2/(x (i+1)-x i) ≤
      (n:ℝ) * ((Y (x j)-Y (x 0))^2/(x j-x 0)) + (2*D^2+2*E^2)*R^3 + 2*β₀*R := by
  have h₀ := (abs_nonneg β).trans hβ
  have hw := sub_nonneg.mpr (hx.ordered (Nat.zero_le j) le_rfl)
  have hs := hx.visit_subsidy ht hg hn hgrid hβ
  have hi := mul_le_mul_of_nonneg_left (hx.visit_energy_price h hf hq hA hB)
    (Nat.cast_nonneg n)
  rw [mul_add,mul_add,← mul_assoc,mul_comm (n:ℝ) (2*D^2+2*E^2),mul_assoc,
    ← hn,← mul_pow] at hi
  rw [← hn] at hs ⊢
  refine hi.trans (add_le_add (add_le_add le_rfl ?_) (hs.trans ?_)) <;> gcongr

end OracleCount.GridCone
