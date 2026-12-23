module

public import SharpCount.SampleGrid
public import SharpCount.UnitWindow
import Mathlib.Tactic

/-! # Shifted levels

A curve of energy one passes the levels b and 0 almost equally often if b is small. This holds for
all curves at once (`unit_shift`, a corollary of `level_event`). So a cell of the sample in which
the level b is not passed contains few up-crossings (`quiet_cell`). -/

open MeasureTheory ProbabilityTheory Set Filter OracleCount.Dyadic
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T h p b β δ : ℝ}

/-- The numbers of up-crossings of all small translates agree up to δ. -/
def ShiftGood (β δ ε : ℝ) (τ : Finset ℝ) : Prop := ∀ u, HasEnergyOn u 0 1 1 → ∀ b : ℝ, |b| ≤ β →
  ε * (unitUps ε 0 τ u univ : ℝ) ≤ ε * unitUps ε 0 τ (fun t => u t + b) univ + δ

/-- Lemma 1 of the note. -/
theorem unit_shift {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) : ∃ β ε₀ : ℝ, 0 < β ∧ 0 < ε₀ ∧
    Likely (ShiftGood β δ) ε₀ ν := by
  obtain ⟨θ, y, m, hθ, -, h⟩ := level_event.{0} (half_pos hδ) hν
  obtain ⟨ε₀, hε₀, h⟩ := h m le_rfl
  have hw := width_pos m
  refine ⟨width m/4, ε₀, by positivity, hε₀, ?_⟩
  intro Ω _ P _ ε τ hM hε
  obtain ⟨G, hg, hp, hG⟩ := h hM hε univ weight_univ
  refine ⟨G, hg, hp, fun ω hω u hu b hb => ?_⟩
  obtain ⟨-, -, h1⟩ := hG ω hω
  obtain ⟨v, hv, hv1⟩ := exists_rounded_strong hu m
  obtain ⟨v', hv', hv1'⟩ := exists_rounded_strong (energy_reflect hu (preState ε (τ ω) 1)) m
  have h2 := (h1 u hu v v' hv hv1 hv' hv1' 0 (by rw [abs_zero]; positivity)).2
  have h3 := (h1 u hu v v' hv hv1 hv' hv1' b hb).1
  simp only [add_zero] at h2
  have h4 : (unitUps ε θ (τ ω) (fun t => u t + b) univ : ℝ) ≤
      unitUps ε 0 (τ ω) (fun t => u t + b) univ := by
    exact_mod_cast unitUps_anti hθ.le hθ hM.positive.le
  have h5 := mul_le_mul_of_nonneg_left h4 hM.positive.le
  linarith

/-- Lemma 2 of the note. If no observation of the cell has a gap in (bT-1, bT], then the cell
contains few up-crossings. -/
theorem quiet_cell (hD : Dens f g) (hr : Reg f X) (hpos : ∀ i, 0 < f (X i)) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hB : FreePartition B) (hh : 0 < h) (hnh : 1 ≤ (n:ℝ)*h)
    (hu : HasEnergyOn (timeCurve f X B T) p (p+h) 1)
    (hG : ShiftGood β δ (1/√((n:ℝ)*h)) (windowJumps p h (times f X)))
    (hb : |b*T| ≤ β*√((n:ℝ)*h))
    (h0 : ∀ i, prim f (X i) ∈ Ioc p (p+h) → gap X B (X i) ∉ Ioc (b*T-1) (b*T)) :
    (ups X B (prim f ⁻¹' Ioc p (p+h)) : ℝ) ≤ √((n:ℝ)*h)*δ := by
  classical
  obtain ⟨u, hu1, hgap⟩ := window_gap hD hr hT hn hB hh hnh hu
  have hs : 0 < √((n:ℝ)*h) := Real.sqrt_pos.mpr (by linarith)
  set s := √((n:ℝ)*h) with hsdef
  let ε := 1/s
  have he : 0 < ε := by unfold ε; positivity
  have h1 := cell_ups hr hpos hh hnh hgap univ
  have h2 : ups X B (prim f ⁻¹' Ioc p (p+h)) =
      unitUps ε 0 (windowJumps p h (times f X)) u univ := by
    rw [← h1]; simp only [mem_univ, and_true]; rfl
  have hb' : |b*T/s| ≤ β := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact hb
  have h3 : unitUps ε 0 (windowJumps p h (times f X)) (fun t => u t + b*T/s) univ = 0 := by
    have h4 := cell_ncard hr hpos hh hnh hgap fun _ y => y ∈ Ioc (b*T-1) (b*T)
    have h5 : {i : Fin n | prim f (X i) ∈ Ioc p (p+h) ∧ gap X B (X i) ∈ Ioc (b*T-1) (b*T)} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun i hi => h0 i hi.1 hi.2
    rw [h5, ncard_empty] at h4
    unfold unitUps
    refine Nat.eq_zero_of_le_zero ((Set.ncard_le_ncard ?_ ?_).trans h4.symm.le)
    · rintro t ⟨h6, -, ⟨h7, h8⟩, -⟩
      refine ⟨h6, ?_, ?_⟩
      · have := mul_lt_mul_of_pos_left h7 hs
        have e1 : s * -ε = -1 := by unfold ε; field_simp
        have e2 : s*(b*T/s) = b*T := by field_simp
        rw [e1, mul_sub, mul_add, e2] at this
        rw [mul_sub]; linarith
      · have := mul_le_mul_of_nonneg_left h8 hs.le
        have e2 : s*(b*T/s) = b*T := by field_simp
        rw [mul_zero, mul_sub, mul_add, e2] at this
        rw [mul_sub]; linarith
    · exact (Finset.finite_toSet _).subset fun t ht => ht.1
  have h6 := hG u hu1 _ hb'
  change ε * _ ≤ ε * _ + δ at h6
  rw [h3, Nat.cast_zero, mul_zero, zero_add] at h6
  rw [h2]
  have := mul_le_mul_of_nonneg_left h6 hs.le
  rwa [← mul_assoc, show s*ε = 1 by unfold ε; field_simp, one_mul] at this

end OracleCount.Threshold
