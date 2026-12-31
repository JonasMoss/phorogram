module

public import WeakTrend.BridgeSign
public import WeakTrend.BridgeInt
import Mathlib.Tactic

/-! # The two zeros of a Brownian bridge around a point

`bridge W t` = (1-t) W(t/(1-t)) is a Brownian bridge. `lastZero W x` and `nextZero W x` are its last
zero before x and its first zero after x. `zeros_law`: they have the joint density `inten` on
0 < s < x < t < 1. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

open Penalised.Local (Path wiener)

variable {W : Path} {s t x y : ℝ}

/-- A Brownian bridge on [0,1], made from a Brownian motion. -/
def bridge (W : Path) (t : ℝ) : ℝ := (1-t) * W (t/(1-t))

/-- The last zero of the bridge on [0,x]. -/
def lastZero (W : Path) (x : ℝ) : ℝ := sSup {s | s ∈ Icc 0 x ∧ bridge W s = 0}

/-- The first zero of the bridge on [x,1]. -/
def nextZero (W : Path) (x : ℝ) : ℝ := sInf {t | t ∈ Icc x 1 ∧ bridge W t = 0}

/-- The bridge has no zero on [s,t]. -/
def Free (s t : ℝ) (W : Path) : Prop := ∀ u ∈ Icc s t, bridge W u ≠ 0

theorem bridge_one (W : Path) : bridge W 1 = 0 := by simp [bridge]

theorem bridge_cont (W : Path) (hy : y < 1) : ContinuousAt (bridge W) y := by
  have : 1 - y ≠ 0 := by linarith
  unfold bridge
  exact (by fun_prop : ContinuousAt (fun t : ℝ => 1-t) y).mul
    (W.continuous.continuousAt.comp ((continuousAt_id).div (by fun_prop) this))

theorem free_near (hy : y < 1) (h : bridge W y ≠ 0) :
    ∃ ε > 0, ∀ u, |u - y| < ε → bridge W u ≠ 0 := by
  have := (bridge_cont W hy).eventually_ne h
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.mp this
  exact ⟨ε, hε, fun u hu => h1 (by rwa [Real.dist_eq])⟩

theorem lastZero_lt (hs : 0 < s) (hsx : s ≤ x) (hx : x < 1) : lastZero W x < s ↔ Free s x W := by
  constructor
  · intro h u hu h0
    have : u ≤ lastZero W x :=
      le_csSup ⟨x, fun _ h => h.1.2⟩ ⟨⟨hs.le.trans hu.1, hu.2⟩, h0⟩
    linarith [hu.1]
  · intro h
    obtain ⟨ε, hε, h1⟩ := free_near (hsx.trans_lt hx) (h s ⟨le_rfl, hsx⟩)
    have h2 : lastZero W x ≤ max 0 (s-ε) := by
      refine Real.sSup_le (fun u hu => ?_) (le_max_left _ _)
      by_contra hne
      have h3 := (max_lt_iff.mp (not_le.mp hne)).2
      rcases le_total s u with h4 | h4
      · exact h u ⟨h4, hu.1.2⟩ hu.2
      · exact h1 u (abs_lt.mpr ⟨by linarith, by linarith⟩) hu.2
    exact h2.trans_lt (max_lt hs (by linarith))

theorem lt_nextZero (hxt : x ≤ t) (ht : t < 1) : t < nextZero W x ↔ Free x t W := by
  constructor
  · intro h u hu h0
    have : nextZero W x ≤ u := csInf_le ⟨x, fun _ h => h.1.1⟩ ⟨⟨hu.1, hu.2.trans ht.le⟩, h0⟩
    linarith [hu.2]
  · intro h
    obtain ⟨ε, hε, h1⟩ := free_near ht (h t ⟨hxt, le_rfl⟩)
    have h2 : min 1 (t+ε) ≤ nextZero W x := by
      refine le_csInf ⟨1, ⟨by linarith, le_rfl⟩, bridge_one W⟩ fun u hu => ?_
      by_contra hne
      have h3 := (lt_min_iff.mp (not_le.mp hne)).2
      rcases le_total u t with h4 | h4
      · exact h u ⟨hu.1.1, h4⟩ hu.2
      · exact h1 u (abs_lt.mpr ⟨by linarith, by linarith⟩) hu.2
    exact (lt_min ht (by linarith)).trans_le h2

theorem lastZero_mem (hx : 0 ≤ x) : lastZero W x ∈ Icc 0 x :=
  ⟨Real.sSup_nonneg fun _ h => h.1.1, Real.sSup_le (fun _ h => h.1.2) hx⟩

theorem nextZero_mem (hx : x ≤ 1) : nextZero W x ∈ Icc x 1 :=
  ⟨le_csInf ⟨1, ⟨hx, le_rfl⟩, bridge_one W⟩ fun _ h => h.1.1,
    csInf_le ⟨x, fun _ h => h.1.1⟩ ⟨⟨hx, le_rfl⟩, bridge_one W⟩⟩

/-- The bridge has no zero on [s,t] when the Brownian motion has none on [s/(1-s),t/(1-t)]. -/
theorem free_iff (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    Free s t W ↔ ∀ v ∈ Icc (s/(1-s)) (t/(1-t)), W v ≠ 0 := by
  constructor
  · intro h v hv h0
    have h1s : 0 < 1-s := by linarith
    have h1t : 0 < 1-t := by linarith
    have hv0 : 0 ≤ v := (div_nonneg hs h1s.le).trans hv.1
    have h1v : 0 < 1+v := by linarith
    refine h (v/(1+v)) ⟨?_, ?_⟩ ?_
    · have := (div_le_iff₀ h1s).mp hv.1
      rw [le_div_iff₀ h1v]; linarith
    · have := (le_div_iff₀ h1t).mp hv.2
      rw [div_le_iff₀ h1v]; linarith
    · have e : v/(1+v)/(1-v/(1+v)) = v := by
        have : 1 - v/(1+v) = 1/(1+v) := by field_simp; ring
        rw [this]; field_simp
      rw [bridge, e, h0, mul_zero]
  · intro h u hu h0
    have h1 : 0 < 1-u := by linarith [hu.2]
    have h1s : 0 < 1-s := by linarith [hu.1]
    refine h (u/(1-u)) ⟨?_, ?_⟩ ((mul_eq_zero.mp h0).resolve_left h1.ne')
    · rw [div_le_div_iff₀ h1s h1]; linarith [hu.1]
    · rw [div_le_div_iff₀ h1 (by linarith)]; linarith [hu.2]

theorem free_meas (hs : 0 ≤ s) (ht : t < 1) : MeasurableSet {W | Free s t W} := by
  rcases le_total s t with hst | hst
  · simp only [free_iff hs hst ht]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_Icc (a := s/(1-s)) (b := t/(1-t)))
      (isOpen_compl_singleton (x := (0:ℝ)))).measurableSet
  · rcases hst.eq_or_lt with rfl | hst
    · simp only [free_iff hs le_rfl ht]
      exact (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_Icc (a := t/(1-t)) (b := t/(1-t)))
        (isOpen_compl_singleton (x := (0:ℝ)))).measurableSet
    · have : {W : Path | Free s t W} = univ :=
        eq_univ_of_forall fun W u hu => absurd (hu.1.trans hu.2) (not_le.mpr hst)
      rw [this]; exact MeasurableSet.univ

/-- **The bridge has no zero on [s,t] with probability 2·arcsin(√(s(1-t)/(t(1-s))))/π.** -/
theorem free_prob (hs : 0 < s) (hst : s < t) (ht : t < 1) : wiener {W | Free s t W} =
    ENNReal.ofReal (2*Real.arcsin √(s*(1-t)/(t*(1-s)))/Real.pi) := by
  have h1s : 0 < 1-s := by linarith
  have h1t : 0 < 1-t := by linarith
  have ht0 : 0 < t := hs.trans hst
  simp only [free_iff hs.le hst.le ht]
  rw [no_zero (div_pos hs h1s) (by rw [div_lt_div_iff₀ h1s h1t]; linarith)]
  congr 5
  field_simp

end OracleCount.WeakTrend
