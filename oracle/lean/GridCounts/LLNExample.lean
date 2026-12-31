module
public import GridCounts.LLNLimsup
public import GridCounts.LLNGeometry
public import GridCounts.GaussExample
import Mathlib.Tactic

/-! # A growing family of adjacent windows for the quadratic density

For oracle/notes/ratio-one-general.md §5, Step 4. Take G = floor(n^a),
1/3 < a < 7/11, and b = n^(-1/5). The oracle and reflected scores
use the same joint law on the global lattice.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology ContDiff Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {a β₀ : ℝ}

theorem lln_power_grid (ha : 1/3 < a) (hu : a < 7/11) : LLNGrid (floorPowerGrid a) := by
  refine ⟨(power_sample_regime ha (by linarith)).fine,?_⟩
  simpa only [cubeTime,mul_div_assoc] using (osc_grid_scale
    (Eventually.of_forall (floorPowerGrid_le a)) (by norm_num : (0:ℝ) < 11/10)
    (by linarith) (by linarith)).2.1

theorem quadratic_window_lln (ha : 1/3 < a) (hu : a < 7/11) (hb : 0 ≤ β₀) :
    WindowLLN quadraticDensity fifthBandwidth (floorPowerGrid a) 1 (1/16) 2 β₀ :=
  window_lln quadratic_smooth quadratic_positive (lln_power_grid ha hu)
    fifth_range.bandwidth.1 fifth_range.log_small fifth_range.bandwidth.2
    one_pos (by norm_num) (by norm_num) hb

/-- For every sufficiently large n, both deviation bounds on the
same block, with explicit lattice addresses and a smooth cutoff. -/
theorem quadratic_lln_block (ha : 1/3 < a) (hu : a < 7/11) (hb : 0 ≤ β₀) :
    ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∃ L > (0:ℝ), ∀ ζ η ε : ℝ,
      0 < ζ → ζ ≤ 1/4 → 0 < η → 0 < ε → ∀ᶠ n in atTop,
      let T := cubeTime n
      let G := floorPowerGrid a n
      ∃ m : ℕ, 0 < m ∧ ∃ d > (0:ℝ), d ≤ ζ ∧ 1/16 ≤ (m:ℝ)*d ∧
      ∃ w : Fin m → CountWindow T (G/T) 1, LatticeBlock T G d w ∧
      ∃ (q : CountExperiment quadraticDensity n C A w) (χ : Fin m → ℝ → ℝ),
        (∀ i, LocalCutoff ζ (w i).x (χ i) ∧ ContDiff ℝ ∞ (χ i)) ∧
        ∀ β : Fin m → ℝ, (∀ i, |β i| ≤ β₀) →
          q.risk (fun i _ => deriv quadraticDensity (w i).x) β η ≤ L*ζ/η^2+ε ∧
          q.risk (fun i => cutSlope (χ i) (fifthBandwidth n) (w i).x) β η ≤ L*ζ/η^2+ε := by
  obtain ⟨C,hC,A,hA,L,hL,h⟩ := quadratic_window_lln ha hu hb
  refine ⟨C,hC,A,hA,L,hL,?_⟩
  intro ζ η ε hz hz' hη hε
  filter_upwards [lln_geometry (lln_power_grid ha hu).fine hz,h ζ η ε hz hη hε] with n hg hn
  intro T G
  obtain ⟨m,hm,d,hd,hd',hlen,w,hx,hs,hw⟩ := hg
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hx' (i) : (w i).x ∈ Icc ζ (1-ζ) :=
    Icc_subset_Icc hz' (sub_le_sub_left hz' _) (hx i)
  obtain ⟨⟨q⟩,hq⟩ := hn w hd hd' (by simpa using hlen) hs hx'
  choose χ hχ hsm using fun i => smooth_local_cutoff hz (w i).x
  refine ⟨m,hm,d,hd,hd',hlen,w,hw,q,χ,fun i => ⟨hχ i,hsm i⟩,?_⟩
  intro β hβ
  obtain ⟨hor,hp⟩ := hq q β hβ
  refine ⟨hor _ ?_,hp χ hχ⟩
  intro i
  rw [quadratic_deriv,abs_le]
  constructor <;> linarith [(hx i).1,(hx i).2]

end OracleCount.GridCone
