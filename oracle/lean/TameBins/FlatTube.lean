module

public import TameBins.FlatWindow
public import SharpCount.SampleCell
public import SharpCount.Envelope
import Mathlib.Tactic

/-!
# Up-crossings of a uniform sample over all lines at once

`ups v Y I` is the number of observations in `I` at which the counting function `N` jumps over `v`.
In a cell of length `1/K` it is, for all lines at once, close to a tube mass (`SharpCount.unit_tube`),
which changes little if the line is moved a little. So in all cells at once the number of up-crossings
changes by a small multiple of `√k` if the line is moved by a small multiple of `√k` (`tube_stable`).
`tube_moment` bounds the number for all lines of a given steepness.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open OracleCount (draw iidLaw HasEnergyOn DisjointIntervals preState windowJumps before times prim
  densLaw Dens tubeMass uniformLaw)
open OracleCount.SharpCount
open FreeCuts (below upto)

variable {k K : ℕ} {Y : Fin k → ℝ} {v v' : ℝ → ℝ} {a b c d h p ε : ℝ} {I : Set ℝ}

/-- The observations in `I` at which the counting function jumps over `v`. -/
def ups (v : ℝ → ℝ) (Y : Fin k → ℝ) (I : Set ℝ) : ℕ :=
  Set.ncard {i | Y i ∈ I ∧ (below Y (Y i) : ℝ) - v (Y i) ∈ Ioc (-1:ℝ) 0}

theorem ups_le (v : ℝ → ℝ) (Y : Fin k → ℝ) (I : Set ℝ) : ups v Y I ≤ k :=
  (Set.ncard_le_card _).trans_eq (by simp)

theorem before_eq (Y : Fin k → ℝ) (x : ℝ) : before (draw k Y) x = below Y x := by
  rw [before, below, Finset.card_filter]; push_cast; rfl

/-- The curve in the coordinates of a cell. -/
def cellCurve (v : ℝ → ℝ) (Y : Fin k → ℝ) (p h x : ℝ) : ℝ :=
  (v (p+h*x) - k*(p+h*x) - ((∑ i, if Y i ≤ p then (1:ℝ) else 0) - k*p))/√(k*h)

theorem cell_diff (hY : Function.Injective Y) (hh : 0 < h) (hk : 1 ≤ (k:ℝ)*h) {x : ℝ}
    (hx : x ∈ Ioc p (p+h)) :
    preState (1/√(k*h)) (windowJumps p h (draw k Y)) ((x-p)/h) - cellCurve v Y p h ((x-p)/h) =
      ((below Y x : ℝ) - v x)/√(k*h) := by
  have h1 := OracleCount.window_preState (w := draw k Y) hY hh hk hx
  rw [before_eq] at h1
  change preState (1/√((k:ℝ)*h)) _ _ = ((below Y x : ℝ) - k*x -
    ((∑ i : Fin k, if Y i ≤ p then (1:ℝ) else 0) - k*p))/√(k*h) at h1
  rw [h1, cellCurve, ← sub_div, show p+h*((x-p)/h) = x by field_simp; ring]
  congr 1; ring

theorem ups_cell (hY : Function.Injective Y) (hh : 0 < h) (hk : 1 ≤ (k:ℝ)*h) :
    ups v Y (Ioc p (p+h)) = unitUps (1/√(k*h)) 0 (windowJumps p h (draw k Y))
      (cellCurve v Y p h) univ := by
  classical
  have hs : 0 < √((k:ℝ)*h) := Real.sqrt_pos.mpr (by linarith)
  have hw : windowJumps p h (draw k Y) =
      (Finset.univ.filter fun i => Y i ∈ Ioc p (p+h)).image fun i => (Y i - p)/h := ite_eq_left hY
  have key (i : Fin k) (hi : Y i ∈ Ioc p (p+h)) :
      (preState (1/√(k*h)) (windowJumps p h (draw k Y)) ((Y i-p)/h) -
        cellCurve v Y p h ((Y i-p)/h) ∈ Ioc (-(1/√(k*h))) 0 ↔
      (below Y (Y i) : ℝ) - v (Y i) ∈ Ioc (-1:ℝ) 0) := by
    rw [cell_diff hY hh hk hi, mem_Ioc, mem_Ioc, ← neg_div, div_lt_div_iff_of_pos_right hs,
      div_le_iff₀ hs, zero_mul]
  refine Set.ncard_congr (fun i _ => (Y i - p)/h) ?_ ?_ ?_
  · rintro i ⟨h1, h2⟩
    refine ⟨?_, mem_univ _, (key i h1).mpr h2, .inl rfl⟩
    rw [hw]; exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
  · intro i j _ _ hij
    exact hY (sub_left_injective ((div_left_inj₀ hh.ne').mp hij))
  · rintro t ⟨h1, -, h2, -⟩
    rw [hw] at h1
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    have hi := (Finset.mem_filter.mp hi).2
    exact ⟨i, ⟨hi, (key i hi).mp h2⟩, rfl⟩

/-! ### Lines -/

/-- A line. -/
def line (c d t : ℝ) : ℝ := c + d*t

theorem line_energy (h : c^2 ≤ 1) (e : ℝ) : HasEnergyOn (fun x => e + c*x) 0 1 1 := by
  refine ⟨zero_le_one, fun {ι} _ {s t} hd => ?_⟩
  calc _ = c^2 * ∑ i, (t i - s i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := (sub_pos.mpr (hd.lt i)).ne'
        field_simp; ring
    _ ≤ 1 * (1 - 0) := mul_le_mul h (hd.sum_width_le zero_le_one)
        (Finset.sum_nonneg fun i _ => (sub_pos.mpr (hd.lt i)).le) zero_le_one
    _ = 1 := by ring

/-- In a cell a line of slope near `k` has a small energy. -/
theorem cell_energy (hh : 0 < h) (hk : 0 < (k:ℝ)) (hd : (d-k)^2*h ≤ k) :
    HasEnergyOn (cellCurve (line c d) Y p h) 0 1 1 := by
  have hs : 0 < √((k:ℝ)*h) := Real.sqrt_pos.mpr (by positivity)
  have e : cellCurve (line c d) Y p h = fun x =>
      (c + d*p - (∑ i, if Y i ≤ p then (1:ℝ) else 0))/√(k*h) + ((d-k)*h/√(k*h))*x := by
    funext x; simp only [cellCurve, line]; field_simp; ring
  rw [e]
  refine line_energy ?_ _
  rw [div_pow, Real.sq_sqrt (by positivity), div_le_one (by positivity)]
  nlinarith

theorem dens_one' : Dens (fun _ => 1) (fun _ => 0) :=
  ⟨continuous_const, fun _ => zero_le_one, fun _ _ => by simp, fun _ _ => by simp,
    fun _ _ => by simp, by simp⟩

theorem times_one (Y : Fin k → ℝ) : times (fun _ => 1) Y = draw k Y := by
  simp [times, prim]

theorem ae_inj (k : ℕ) : ∀ᵐ Y ∂iidLaw uniformLaw k, Function.Injective Y := by
  have h := dens_one'.reg k
  rw [dens_one] at h
  refine h.mono fun Y hY => ?_
  have h1 := hY.inj
  rw [times_one] at h1; exact h1

/-- The bound for all curves of energy one in a cell, with all moments. -/
theorem cell_charge : ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧ ∀ (k : ℕ) (p h : ℝ), 0 ≤ p → 0 < h → p+h ≤ 1 →
    h ≤ 1/2 → 1 ≤ (k:ℝ)*h → ∃ Q : (Fin k → ℝ) → ℝ, Measurable Q ∧ (∀ Y, 0 ≤ Q Y) ∧
      (∀ j : ℕ, Integrable (fun Y => Q Y ^ j) (iidLaw uniformLaw k) ∧
        ∫ Y, Q Y ^ j ∂iidLaw uniformLaw k ≤ M j) ∧
      ∀ᵐ Y ∂iidLaw uniformLaw k, ∀ v, HasEnergyOn (cellCurve v Y p h) 0 1 1 →
        (ups v Y (Ioc p (p+h)) : ℝ) ≤ √(k*h) * Q Y := by
  obtain ⟨M, hM, H⟩ := window_constant
  refine ⟨M, hM, fun k p h hp hh hph hh2 hkh => ?_⟩
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hkh; linarith
    · exact hk
  obtain ⟨Q, h1, h2, h3, -, h5⟩ := H _ _ dens_one' k hk p h hp hh hph hh2 hkh
  rw [dens_one] at h3 h5
  refine ⟨Q, h1, fun Y => zero_le_two.trans (h2 Y), h3, ?_⟩
  filter_upwards [h5, ae_inj k] with Y h5 hY v hv
  have hs : 1 ≤ √((k:ℝ)*h) := Real.one_le_sqrt.mpr hkh
  have hs0 : 0 < √((k:ℝ)*h) := by linarith
  set ε := 1/√((k:ℝ)*h) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (div_le_one hs0).mpr hs
  have h6 := h5 _ hv ε ⟨le_rfl, hε1⟩
  rw [times_one] at h6
  set τ := windowJumps p h (draw k Y)
  set u := cellCurve v Y p h
  have h7 : (unitUps ε 0 τ u univ : ℝ) * ε^2 ≤ tubeMass ε τ u ε := by
    classical
    have e : unitUps ε 0 τ u univ ≤ (τ.filter fun t => |preState ε τ t - u t| ≤ ε).card := by
      rw [unitUps, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun t ht => ?_) (Finset.finite_toSet _)
      obtain ⟨g1, -, g2, -⟩ := ht
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨g1, abs_le.mpr ⟨g2.1.le, g2.2.trans hε0.le⟩⟩)
    calc _ ≤ ((τ.filter fun t => |preState ε τ t - u t| ≤ ε).card : ℝ) * ε^2 := by gcongr
      _ = ∑ t ∈ τ, if |preState ε τ t - u t| ≤ ε then ε^2 else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := le_add_of_nonneg_left measureReal_nonneg
  rw [ups_cell hY hh hkh]
  have h8 : (unitUps ε 0 τ u univ : ℝ) * ε^2 ≤ Q Y * ε := by linarith
  have h9 : (unitUps ε 0 τ u univ : ℝ) * ε ≤ Q Y := by
    refine le_of_mul_le_mul_right ?_ hε0
    linarith
  rw [hε, mul_one_div, div_le_iff₀ hs0] at h9
  linarith

end TameBins.FlatPiece
