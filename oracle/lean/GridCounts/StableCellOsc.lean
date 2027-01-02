module
public import GridCounts.StableCellTrace
public import GridCounts.ConeOuterGuard
public import GridCounts.ConeSampleSites
import Mathlib.Tactic

/-! # A Gaussian oscillation bound on one cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Start the clock at the left endpoint, even if it lies off the lattice.
Scale elapsed time by the square root of the cell length in the
two-sided exponential bound.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def cellOsc (u a D r : ℝ) (W : ℝ → ℝ) : Prop :=
  ∃ z ∈ latticeSites 0 u ∩ Icc a (a+D), r*√D ≤ |W z - W a|

theorem cellOsc_measurable {u : ℝ} (hu : 0 < u) (a D r : ℝ) :
    MeasurableSet {W | cellOsc u a D r W} := by
  unfold cellOsc
  rw [ofPred_exists]
  simp_rw [← exists_prop,ofPred_exists]
  refine MeasurableSet.biUnion (sampleSites_finite 0 a (a+D) hu).countable fun z _ => ?_
  exact measurableSet_le measurable_const (by fun_prop)

theorem cellOsc_trace {u a D r l b : ℝ} (hl : l ≤ a) (h : a+D ≤ b) (p : Path × Path) :
    cellOsc u a D r (slopeTrace l b p) ↔ cellOsc u a D r (linePath p) := by
  refine exists_congr fun z => and_congr_right fun hz => ?_
  have hzb := hz.2.2.trans h
  simp only [slopeTrace,max_eq_right (hl.trans hz.2.1),min_eq_right hzb,
    max_eq_right hl,min_eq_right (hz.2.1.trans hzb),sub_sub_sub_cancel_right]

private theorem osc_grid {u : ℝ} (hu : 0 < u) (a : ℝ) :
    ∃ v : ℕ → ℝ, v 0 = a ∧ Monotone v ∧
      ∀ z ∈ latticeSites 0 u, a ≤ z → ∃ i, v i = z := by
  let k := ⌊a/u⌋
  have hk : u*k ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ hu).mp (Int.floor_le _)
  let v (i : ℕ) := max a (u*((k+i:ℤ):ℝ))
  refine ⟨v,by simp [v,max_eq_left hk],?_,?_⟩
  · intro i j hij
    unfold v
    gcongr
  rintro z ⟨m,rfl⟩ hz
  simp only [zero_add] at hz ⊢
  have hkm : k ≤ m := by
    exact_mod_cast (le_of_mul_le_mul_left (hk.trans hz) hu)
  refine ⟨(m-k).toNat,?_⟩
  unfold v
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hkm),add_sub_cancel,max_eq_right hz]

private theorem osc_guard {D a : ℝ} (hD : 0 < D) (v : ℕ → ℝ) (h₀ : v 0 = a)
    (hv : Monotone v) (r : ℝ) :
    lineLaw.real {p | ∃ i, v i ≤ a+D ∧ r*√D ≤ |linePath p (v i) - linePath p a|} ≤
      2 * exp (1-r) := by
  let X (i : ℕ) (p : Path × Path) := linePath p (v i)
  let s (i : ℕ) := (v i-a)/√D
  have hs : Monotone s := fun _ _ hij =>
    div_le_div_of_nonneg_right (sub_le_sub_right (hv hij) a) (sqrt_nonneg _)
  have hs₀ : s 0 = 0 := by simp [s,h₀]
  have hm (i) : Measurable (step X i) := by unfold step X linePath; fun_prop
  let t (i : ℕ) := (v i-a).toNNReal
  have ht : Monotone t := fun _ _ hij => Real.toNNReal_mono (sub_le_sub_right (hv hij) a)
  have he (i) : a + (t i:ℝ) = v i := by
    have hvi : a ≤ v i := h₀ ▸ hv (Nat.zero_le i)
    rw [show (t i:ℝ) = v i-a from coe_toNNReal _ (sub_nonneg.mpr hvi), add_sub_cancel]
  have hi : iIndepFun (step X) lineLaw := by
    have h := (linePath_brownian a).toIsPreBrownianReal.hasIndepIncrements.nat ht
    change iIndepFun (fun i p => linePath p (v (i+1)) - linePath p (v i)) lineLaw
    simpa only [he,Pi.sub_def,sub_sub_sub_cancel_right] using h
  have hp := sqrt_pos.mpr hD
  have hg (i : ℕ) (y : ℝ) : GuardMGF lineLaw (step X i) (s (i+1)-s i) y (√D/2) := by
    have hd := sub_nonneg.mpr (hv (Nat.le_succ i))
    have hl := (linePath_brownian (v i)).hasLaw_eval (v (i+1)-v i).toNNReal
    rw [coe_toNNReal _ hd,add_sub_cancel] at hl
    refine GuardMGF.gaussian hl ?_
    rw [coe_toNNReal _ hd]
    unfold s
    apply le_of_eq
    field_simp
    ring
  have hb := GuardMGF.infinite hm hi hs hs₀ (by positivity : 0 < 1/√D)
    (by field_simp; norm_num : √D/2 * (1/√D) ≤ 1/2) (fun i y _ => hg i y) ((r-1)*√D) 0
  rw [show -(1/√D) * ((r-1)*√D + 0/2) = 1-r by field_simp; ring] at hb
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hb
  rintro p ⟨i,hv',h⟩
  refine ⟨i,hs₀ ▸ hs (Nat.zero_le i),?_⟩
  have hs' : s i ≤ √D := by
    unfold s
    rw [div_le_iff₀ hp, mul_self_sqrt hD.le]
    linarith only [hv']
  simp only [X,h₀]
  linarith only [hs',h]

theorem cellOsc_bound {u D : ℝ} (hu : 0 < u) (hD : 0 < D) (a r : ℝ) :
    lineLaw.real {p | cellOsc u a D r (linePath p)} ≤ 2 * exp (1-r) := by
  obtain ⟨v,h₀,hv,hz⟩ := osc_grid hu a
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (osc_guard hD v h₀ hv r)
  rintro p ⟨z,⟨hs,h₁,h₂⟩,h⟩
  obtain ⟨i,rfl⟩ := hz z hs h₁
  exact ⟨i,h₂,h⟩

end OracleCount.GridCone
