module
public import GridCounts.RatioFee
public import GridCounts.LLNWindow
public import GridCounts.TieWindow
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic

/-! # The Gaussian window statistic is a physical bin count

For oracle/notes/ratio-one-general.md §5, conclusion of Theorem 1.
Return a minimizer with the smallest natural bin count to the physical
grid. This permits comparison with every sample minimizer using the
same maximum discrepancy, including when either problem has ties.
-/

open Real Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem latticeSites_eq_of_mem {a l u : ℝ} (hl : l ∈ latticeSites a u) :
    latticeSites l u = latticeSites a u := by
  obtain ⟨k,rfl⟩ := hl
  rw [latticeSites,latticeSites,← (Equiv.addLeft k).surjective.range_comp (fun j : ℤ => a+u*j)]
  congr 1
  funext j
  simp [mul_add,add_assoc]

namespace CountWindow

variable {f : ℝ → ℝ} {n : ℕ} {G R T a : ℝ}

/-- Conversion to the physical grid multiplies the price by the
same factor as the integrated error. -/
theorem count_at_price (w : CountWindow T (G/T) R) (hf : H1Density f) (Y : w.Path)
    (s β p : ℝ) (hp : T^3*p = β*(G/T)^(-(6:ℝ)/5)) :
    ∃ j ∈ optimalBins (latticeSites w.l (1/G)) w.l w.r
      (histogramFee (stepGaussian f T Y) (stepLine f w.x s) p),
      w.count f β (Y,s) = (G/T)^(-(1:ℝ)/5) * j := by
  have ht := w.grid.time
  obtain ⟨ha,hb,hab,hs⟩ := grid_sites w.pos w.grid.mesh
  let F := fee (readGrid (G/T) (driftPath f T w.x s w.t Y)) (fun z => s*z) (β*(G/T)^(-(6:ℝ)/5))
  let j := leastBins (latticeSites 0 (1/(G/T))) F 0 ((w.k:ℝ)/(G/T))
  obtain ⟨x,hxl,hxr,hx⟩ := leastBins_attained F ha hb hab hs
  have hr : x j = T*(w.r-w.l) := hxr.trans w.grid.width.symm
  have hc := w.grid.centred hf Y s 0
  simp only [mul_zero,zero_mul,add_zero] at hc
  have hq (z : ℝ) : stepTarget T w.l (stepLine f w.x s) z =
      stepTarget T w.l (stepLine f w.x s) 0 + s*z := by
    unfold stepTarget stepLine
    field_simp
    ring
  have hh := hx.histogram_of_centred hxl hr hc (by fun_prop) hq
  have he : ((fun z => w.l+z/T) ⁻¹' latticeSites w.l (1/G)) = latticeSites 0 (1/(G/T)) := by
    ext z
    simpa only [mem_preimage,sub_self,zero_div,show 1/T*z = z/T by ring,
      show 1/G/(1/T) = 1/(G/T) by rw [div_div_div_comm,div_one]] using
      (mem_lattice_normalize (a := w.l) (δ := 1/G) (x₀ := w.l) (z := z)
        (one_div_pos.mpr ht)).symm
  refine ⟨j,⟨fun i => w.l+x i/T,?_,by simp [hxl],?_⟩,?_⟩
  · apply BestPath.step_unscale ht
    rwa [he,hp]
  · simp only [hr,mul_div_cancel_left₀ _ ht.ne',add_sub_cancel]
  · rw [neg_div,rpow_neg w.grid.mesh.le,inv_mul_eq_div]
    rfl

/-- The statistic at price zero is attained without any uniqueness assumption. -/
theorem count_attained (w : CountWindow T (G/T) R) (hf : H1Density f) (Y : w.Path) (s : ℝ) :
    ∃ j ∈ optimalBins (latticeSites w.l (1/G)) w.l w.r
      (histogramFee (stepGaussian f T Y) (stepLine f w.x s) 0),
      w.count f 0 (Y,s) = (G/T)^(-(1:ℝ)/5) * j :=
  w.count_at_price hf Y s 0 0 (by simp)

/-- Closed windows count both endpoints. Removing one knot gives the
bin count used in the Step 3a discrepancy and the Step 4 statistic. -/
theorem gap (w : CountWindow (cubeTime n) (G/cubeTime n) R)
    (hf : H1Density f) (hl : w.l ∈ latticeSites a (1/G))
    {g : (Fin n → ℝ) → ℝ → ℝ} {S : (Fin n → ℝ) → ℝ}
    {X : Fin n → ℝ} {Y : w.Path} {m : ℕ}
    (hm : m ∈ optimalCounts (latticeSites a (1/G))
      (histogramFee (leftCDF X) (g X) 0) w.l w.r) :
    |(G/cubeTime n)^(-(1:ℝ)/5)*((m:ℝ)-1) - w.count f 0 (Y,S X)| ≤
      windowGap f n G w.l w.r w.x g S (X,Y) := by
  rw [← latticeSites_eq_of_mem hl] at hm
  obtain ⟨x,j,hxl,hxr,hx,rfl⟩ := hm
  obtain ⟨k,⟨y,hy,hyl,hyr⟩,he⟩ := w.count_attained hf Y (S X)
  have hmono : StrictMonoOn x (Iic j) := (hx.route hxl hxr).mono
  have hp := (rpow_pos_of_pos w.grid.mesh (-(1:ℝ)/5)).le
  rw [he,hmono.injOn.ncard_image,ncard_Iic_nat,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
    ← mul_sub,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (le_countGap w.grid.endpoints.1 hx hy hxl hxr hyl hyr) hp

end CountWindow
end OracleCount.GridCone
