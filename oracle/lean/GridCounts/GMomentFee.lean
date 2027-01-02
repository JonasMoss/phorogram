module
public import GridCounts.GMomentFeeLinear
public import GridCounts.GMomentFeeDrift
public import GridCounts.GaussBins
public import GridCounts.CostPhysical
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic

/-! # Bounding the Gaussian grid count by a physical histogram fit

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). Every physical
minimizer yields a natural minimizer, even with an affine correction
to the Gaussian cumulative path. It therefore bounds the smallest
possible bin count on the finite grid.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f : ℝ → ℝ} {k n j : ℕ} {l r T G x R : ℝ} {t : Fin (k+1) → Icc l r}

theorem BestPath.leastBins_le {F : ℝ → ℝ → ℝ} {S : Set ℝ} {y : ℕ → ℝ}
    (hy : BestPath S F y j) (hl : y 0 = l) (hr : y j = r) :
    leastBins S F l r ≤ j := by
  have hm : StrictMonoOn y (Iic j) := fun _ _ _ hb hab => hy.mono hab hb
  have he : j+1 ∈ optimalCounts S F l r :=
    ⟨y,j,hl,hr,hy,by rw [hm.injOn.ncard_image,ncard_Iic_nat]⟩
  have hu := csInf_le (OrderBot.bddBelow _) he
  unfold leastBins
  omega

private theorem lattice_preimage (l : ℝ) (ht : 0 < T) (hg : 0 < G) :
    (fun u => l+u/T) ⁻¹' latticeSites l (1/G) = latticeSites 0 (1/(G/T)) := by
  ext u
  simp only [mem_preimage,latticeSites,mem_range,zero_add,add_right_inj]
  refine exists_congr fun i => ?_
  field_simp

theorem moment_fee (hf : H1Density f) (ht : 0 < T) (hn : T^3 = (n:ℝ))
    (hg : 0 < G) (hw : WindowGrid T (G/T) x R t) (hk : 0 < k)
    (Z : WindowPath l r) (s β c : ℝ) :
    ∃ y j, y 0 = l ∧ y j = r ∧ BestPath (latticeSites l (1/G))
      (histogramFee (fun u => stepGaussian f T Z u + c*u) (stepLine f x s)
        (samplePrice n T G β)) y j ∧
      gaussBins (G/T) s (β*(G/T)^(-(6:ℝ)/5)) (driftPath f T x s t Z) ≤ stepCount (G/T) j := by
  have hwidth := hw.width
  have hlr : l < r := by
    have hpos : 0 < T*(r-l) := hwidth.symm ▸ (by positivity : 0 < (k:ℝ)/(G/T))
    exact sub_pos.mp (pos_of_mul_pos_right hpos ht.le)
  have hr : r ∈ latticeSites l (1/G) := by
    refine ⟨(k:ℤ),?_⟩
    push_cast
    field_simp at hwidth ⊢
    linarith
  obtain ⟨y,j,hy,hy',hbest⟩ := lattice_best_path
    (histogramFee (fun u => stepGaussian f T Z u + c*u) (stepLine f x s)
      (samplePrice n T G β)) (by positivity) ⟨0,by simp⟩ hr hlr
  refine ⟨y,j,hy,hy',hbest,?_⟩
  have hz := hbest.step_scale l ht
  have hp : T^3 * samplePrice n T G β = β*(G/T)^(-(6:ℝ)/5) := by
    rw [samplePrice,← hn,mul_div_cancel₀ _ (by positivity : T^3 ≠ 0)]
  rw [hp,lattice_preimage l ht hg] at hz
  have hq (u : ℝ) : stepTarget T l (stepLine f x s) u =
      stepTarget T l (stepLine f x s) 0 + s*u := by
    unfold stepTarget stepLine
    field_simp
    ring
  have hfit := hz.fee_of_linear (by simp [hy]) (by simp [hy']) hq (hw.centred hf Z s c)
  have hcount := hfit.leastBins_le (l := 0) (r := (k:ℝ)/(G/T))
    (by simp [hy]) (by simpa only [hy'] using hwidth)
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (by positivity)).trans
    (le_add_of_nonneg_left zero_le_one)

end OracleCount.GridCone
