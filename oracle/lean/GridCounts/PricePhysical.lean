module
public import GridCounts.RatioPhysical
public import GridCounts.CostSandwich
public import GridCounts.LLNFlags
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic

/-! # Comparing a sample window to the two priced Gaussian counts

For oracle/notes/ratio-one-general.md §5, Step 3b, (5.4).
Apply the physical price inequalities to the smallest Gaussian minimizer
at each price. On good windows one error bound covers every optimal
sample knot count, with both endpoints included.
-/

open Real Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone.CountWindow

variable {n : ℕ} {G R : ℝ} {f : ℝ → ℝ}

variable (w : CountWindow (cubeTime n) (G/cubeTime n) R)

theorem price_attained (hf : H1Density f) (Y : w.Path) (s β : ℝ) :
    ∃ j ∈ optimalBins (latticeSites w.l (1/G)) w.l w.r
      (histogramFee (stepGaussian f (cubeTime n) Y) (stepLine f w.x s)
        (samplePrice n (cubeTime n) G β)),
      w.count f β (Y,s) = (G/cubeTime n)^(-(1:ℝ)/5) * j := by
  apply w.count_at_price hf
  have ht := w.grid.time
  rw [samplePrice,← cubeTime_cube n,mul_div_cancel₀ _ (by positivity)]

variable {m : ℕ} {g : ℝ → ℝ} {X : Fin n → ℝ} {Y : w.Path}
  {s h H D β₀ ω ε : ℝ}

/-- A closed-window count on the original lattice gives an actual
sample minimizer on the same lattice based at the left endpoint. -/
theorem sample_bins (hl : w.l ∈ latticeSites 0 (1/G))
    (he : EqOn (leftCDF X) (observedMass n (draw n X)) (latticeSites 0 (1/G)))
    (hm : m ∈ optimalCounts (latticeSites 0 (1/G))
      (windowFee X (cubeTime n) G g 0) w.l w.r) :
    m-1 ∈ optimalBins (latticeSites w.l (1/G)) w.l w.r
      (histogramFee (leftCDF X) g (samplePrice n (cubeTime n) G 0)) ∧
      ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by
  obtain ⟨x,j,hxl,hxr,hx,rfl⟩ := hm
  have hmono := (hx.route hxl hxr).mono
  rw [hmono.injOn.ncard_image,ncard_Iic_nat,Nat.add_sub_cancel,latticeSites_eq_of_mem hl]
  refine ⟨⟨x,hx.recost ?_,hxl,hxr⟩,by simp⟩
  intro u hu v hv _
  simp only [windowFee,histogramFee,he hu,he hv]

theorem price_sandwich_of_step (hf : H1Density f) (hΛ : 1 ≤ G/cubeTime n)
    (hH : 0 ≤ H) (hω : 0 ≤ ω) (hh : 0 < h) (hb : h ≤ β₀)
    (hl : w.l ∈ latticeSites 0 (1/G))
    (he : EqOn (leftCDF X) (observedMass n (draw n X)) (latticeSites 0 (1/G)))
    (hc : let T := cubeTime n
          let K := stepBudget n T G w.l w.l w.r D β₀ X
          let u := log (n:ℝ)/T
          (G/T)*(H*K*stepRate (G/T) 1 u ω) ≤ h*ε/2 ∧
          StepWindow n T G w.l w.l w.r β₀ H K u ω (leftCDF X) (stepGaussian f T Y)
            g (stepLine f w.x s))
    (hm : m ∈ optimalCounts (latticeSites 0 (1/G))
      (windowFee X (cubeTime n) G g 0) w.l w.r) :
    w.count f h (Y,s) - ε ≤ (G/cubeTime n)^(-(1:ℝ)/5)*((m:ℝ)-1) ∧
      (G/cubeTime n)^(-(1:ℝ)/5)*((m:ℝ)-1) ≤ w.count f (-h) (Y,s) + ε := by
  have ht := w.grid.time
  have hn : 0 < n := Nat.cast_pos.mp (show (0:ℝ) < n by rw [← cubeTime_cube n]; positivity)
  have hG := ht.trans_le ((one_le_div ht).mp hΛ)
  obtain ⟨⟨x,hx,hxl,hxr⟩,hcard⟩ := w.sample_bins hl he hm
  obtain ⟨k,⟨y,hy,hyl,hyr⟩,hpos⟩ := w.price_attained hf Y s h
  obtain ⟨j,⟨z,hz,hzl,hzr⟩,hneg⟩ := w.price_attained hf Y s (-h)
  obtain ⟨hcost,hwindow⟩ := hc
  obtain ⟨h₁,h₂⟩ := hwindow.sandwich_scaled hn hΛ hH
    (zero_le_one.trans (step_budget_one hG ht X)) (div_nonneg (log_natCast_nonneg n) ht.le)
    hω hh hb hx hy hz hxl hxr hyl hyr hzl hzr
  have hsmall : ∀ e : ℝ, (G/cubeTime n)*e ≤ h*ε/2 → 2*(G/cubeTime n)*e/h ≤ ε :=
    fun e he' => (div_le_iff₀ hh).mpr (by linarith only [he'])
  rw [hpos,hneg,← hcard]
  exact ⟨(sub_le_sub_left (hsmall _ hcost) _).trans h₁,
    h₂.trans (add_le_add_right (hsmall _ hcost) _)⟩

/-- The Step 3b price inequalities with error at most ε, for all ties. -/
theorem price_sandwich (hf : H1Density f) (hΛ : 1 ≤ G/cubeTime n)
    (hH : 0 ≤ H) (hh : 0 < h) (hb : h ≤ β₀)
    (hl : w.l ∈ latticeSites 0 (1/G))
    (he : EqOn (leftCDF X) (observedMass n (draw n X)) (latticeSites 0 (1/G)))
    (hc : PriceControl f G R D β₀ H ω (h*ε/2) w X Y)
    (hg : BoundedSlope w.l w.r D g) (hq : BoundedSlope w.l w.r D (stepLine f w.x s))
    (hdiff : BoundedSlope w.l w.r ω (g-stepLine f w.x s))
    (hm : m ∈ optimalCounts (latticeSites 0 (1/G))
      (windowFee X (cubeTime n) G g 0) w.l w.r) :
    w.count f h (Y,s) - ε ≤ (G/cubeTime n)^(-(1:ℝ)/5)*((m:ℝ)-1) ∧
      (G/cubeTime n)^(-(1:ℝ)/5)*((m:ℝ)-1) ≤ w.count f (-h) (Y,s) + ε :=
  w.price_sandwich_of_step (D := D) hf hΛ hH hdiff.nonneg hh hb hl he
    ⟨hc.1,hc.2 hg hq hdiff⟩ hm

end OracleCount.GridCone.CountWindow
