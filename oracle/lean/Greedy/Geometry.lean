import Greedy.Limits
import Greedy.NominalLimit
import Mathlib.Tactic.FieldSimp

/-! # Scale selection for the pooled trees -/
open Filter GreedyLimits GreedyStarts
open scoped Topology
noncomputable section
namespace GreedyGeometry

/-- The maximum starting count is little-oh of the rescaled length.
Equivalently, every fixed rescaled parent width is eventually available. -/
def Small (js : ℕ → List ℕ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, ∀ j ∈ js n, 0 < j ∧ L*j ≤ scale n

def Diverse (js : ℕ → List ℕ) : Prop :=
  Tendsto (fun n => ((js n).map oddPart).eraseDups.length) atTop atTop

def band (n : ℕ) (L : ℝ) := ⌊scale n / L⌋₊

theorem band_spec {n j : ℕ} {L : ℝ} (hL : 0 < L) (hj : 0 < j ∧ L*j ≤ scale n) :
    0 < j ∧ j ≤ band n L := by
  refine ⟨hj.1,Nat.le_floor ((le_div_iff₀ hL).mpr ?_)⟩
  rw [mul_comm]
  exact hj.2

/-- The last nominal parents are between L and 2L in physical units. -/
theorem widths {n j : ℕ} {L : ℝ} (hL : 0 < L) (hj : 0 < j ∧ L*j ≤ scale n) :
    let m := bandCount (band n L) j
    L ≤ scale n / m ∧ scale n / m < 2*L := by
  let m := bandCount (band n L) j
  have hjb := band_spec hL hj
  obtain ⟨hle,hlt⟩ := bandCount_spec hjb.1 hjb.2
  have hm : 0 < m := by unfold m; omega
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hs : 0 ≤ scale n := by unfold scale; positivity
  have h1 : (m:ℝ) ≤ scale n / L :=
    (Nat.cast_le.mpr hle).trans (Nat.floor_le (div_nonneg hs hL.le))
  have h2 : scale n / L < (2:ℝ)*m := by
    have hlt' : ⌊scale n / L⌋₊ + 1 ≤ 2*m := hlt
    have h' : (⌊scale n / L⌋₊ : ℝ) + 1 ≤ (2:ℝ)*m := by exact_mod_cast hlt'
    exact (Nat.lt_floor_add_one _).trans_le h'
  exact ⟨(le_div_iff₀ hmr).mpr (by linarith only [(le_div_iff₀ hL).mp h1]),
    (div_lt_iff₀ hmr).mpr (by linarith only [(div_lt_iff₀ hL).mp h2])⟩

def missed (js : ℕ → List ℕ) (k D : ℕ) (L : ℝ) (n : ℕ) : List ℕ :=
  GreedyNominal.farSites D (cells n k) ((js n).map (bandCount (band n L)))

theorem missed_limit {js : ℕ → List ℕ} (hs : Small js) (hd : Diverse js)
    (k : ℕ) {D : ℕ} (hD : 2 ≤ D) {L : ℝ} (hL : 1 ≤ L) :
    Tendsto (fun n => ((missed js k D L n).length : ℝ) / cells n k) atTop (𝓝 0) := by
  have hl : 0 < L := by linarith
  have hg : ∀ᶠ n in atTop, 0 < cells n k :=
    (eventually_gt_atTop 0).mono (fun _ hn => cells_pos hn k)
  have hb : ∀ᶠ n in atTop, band n L ≤ cells n k := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have ht := (scale_pos hn).le
    apply Nat.cast_le (α := ℝ) |>.mp
    calc
      (band n L:ℝ) ≤ scale n / L := Nat.floor_le (by positivity)
      _ ≤ scale n := div_le_self ht hL
      _ ≤ ((k:ℝ)+1)*scale n := le_mul_of_one_le_left ht (by simp)
      _ ≤ (cells n k:ℝ) := Nat.le_ceil _
  exact GreedyNominal.coverage_limit hD hg hb
    ((hs L hl).mono fun _ h j hj => band_spec hl (h j hj)) hd

theorem density_bound {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (cells n k : ℝ) / scale n ≤ (k : ℝ) + 2 := by
  have h1 : 1 ≤ scale n := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  apply (div_le_iff₀ (scale_pos hn)).mpr
  have h : (cells n k : ℝ) < ((k:ℝ)+1)*scale n + 1 := Nat.ceil_lt_add_one (by
    have := scale_pos hn
    positivity)
  linarith

end GreedyGeometry
