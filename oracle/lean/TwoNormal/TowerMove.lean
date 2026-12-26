module

public import TwoNormal.TowerShape
public import TwoNormal.JoinFlat
import Mathlib.Tactic

/-!
# One move of the tower

A move adds small steps on the flat intervals, and then a harmless change: nothing, or the bumps
(`Harmless`). The new density meets one more requirement at one more sample size (`Req`). This is
`exists_move`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins
open CantorBins.Bumps (dens dens_eq dens_zero dens_integral)

variable {U V β : ℝ → ℝ} {K : ℕ} {J : Fin K → Set ℝ} {S : Set ℝ} {x y a b η r : ℝ}

/-- A change for each density with flat intervals and each number `j`. -/
abbrev Change := (ℝ → ℝ) → ∀ K : ℕ, (Fin K → Set ℝ) → ℕ → ℝ → ℝ

/-- The change is smooth, small, and 0 outside of the flat intervals. -/
def Harmless (β : Change) : Prop := ∀ (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ), Level h →
  Flats h J → (∀ j, ContDiff ℝ ∞ (β h K J j)) ∧
  (∀ (i : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ j in atTop, ∀ x, ‖iteratedFDeriv ℝ i (β h K J j) x‖ ≤ ε) ∧
  (∀ σ : ℝ, 0 < σ → ∀ᶠ j in atTop, volume.real (active (β h K J j)) ≤ σ) ∧
  ∀ᶠ j in atTop, Shape (fun x => h x + β h K J j x) ∧ ∀ x, (∀ k, x ∉ J k) → β h K J j x = 0

/-- The requirement for the stages with this change. -/
def Req (β : Change) (N : ℕ → ℕ) (w : ℝ → ℝ≥0) : Prop := ∀ ε : ℝ, 0 < ε → ∃ ϖ : ℝ, 0 < ϖ ∧
  ∀ (h : ℝ → ℝ) (K : ℕ) (J : Fin K → Set ℝ), Level h → Flats h J →
    (∀ k, (law h).real (J k) ≤ ϖ) → ∀ᶠ j in atTop, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ f, Tilted (fun x => h x + β h K J j x) ρ f → Good ε (w (slopeMass h)) f (N j)

theorem Tilted.mono {g f : ℝ → ℝ} {ρ ρ' : ℝ} (h : Tilted g ρ f) (hρ : ρ ≤ ρ') : Tilted g ρ' f :=
  ⟨h.density, h.domain, fun x hx => (h.close x hx).trans hρ, h.slope, fun S hS => by
    obtain ⟨κ, δ, h0, h1⟩ := h.flat S hS
    exact ⟨κ, δ, h0, fun x hx => (h1 x hx).trans (by gcongr)⟩⟩

/-! ## The state and the move -/

/-- The function and the radius after `k` moves. Each flat interval is part of one that is long
against the radius. -/
structure State (η : ℝ) (k : ℕ) (U : ℝ → ℝ) (r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ U
  mean : ∫ t in (0 : ℝ)..1, U t = 0
  size : ∀ x, |U x| ≤ η * (1 - (1 / 2) ^ k)
  shape : Shape (dens U)
  pos : 0 < r
  long : ∀ S, IsFlat (dens U) S → ∃ S', IsFlat (dens U) S' ∧ S ⊆ S' ∧
    ∃ x ∈ S', ∃ y ∈ S', 2 * r < y - x

/-- The change `φ` from `U` to the next function, whose radius is `r'`. -/
structure Move (η : ℝ) (w : ℝ → ℝ≥0) (k : ℕ) (U : ℝ → ℝ) (r : ℝ) (φ : ℝ → ℝ) (r' : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  small : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ η * (1 / 2) ^ (k + 1)
  size : ∀ x, |φ x| ≤ r / 4
  half : r' ≤ r / 2
  free : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → Free U a b → ∃ c, ∀ x ∈ Ioo a b, φ x = c
  tilt : ∃ δ, 0 < δ ∧ r' ≤ r / 2 * δ ∧
    ∀ S, IsFlat (dens U) S → ∃ κ, ∀ x ∈ S, |φ x - (κ + δ * x)| ≤ r / 2 * δ
  act : volume.real (active φ) ≤ η * (1 / 2) ^ (k + 3)
  short : ∀ S, IsFlat (dens fun x => U x + φ x) S → ∀ x ∈ S, ∀ y ∈ S, y - x ≤ 1 / ((k : ℝ) + 1)
  good : ∃ (V : ℝ → ℝ) (n : ℕ), Mild V ∧ k ≤ n ∧ (∀ x, |U x + φ x - V x| ≤ (1 / 2) ^ k) ∧
    volume.real (active fun x => U x + φ x - V x) ≤ η * (1 / 2) ^ (k + 3) ∧
    ∀ f, Tilted (dens fun x => U x + φ x) r' f →
      Good (1 / ((k : ℝ) + 1)) (w (slopeMass (dens V))) f n

theorem State.mild {k : ℕ} (h : State η k U r) (h0 : 0 < η) (h1 : η ≤ 1 / 2) : Mild U :=
  ⟨h.smooth, h.mean, fun x => (h.size x).trans (by
    have : (0 : ℝ) < (1 / 2) ^ k := by positivity
    nlinarith)⟩

/-! ## Tools -/

/-- Two maximal flat intervals that meet are equal. -/
theorem flats_unique {f : ℝ → ℝ} (hJ : Flats f J) {i j : Fin K} (h : (J i ∩ J j).Nonempty) :
    i = j := by
  have hu := (hJ.flat i).union (hJ.flat j) h
  obtain ⟨k, hk, -⟩ := hJ.all _ hu
  exact ((hJ.all _ (hJ.flat i)).unique subset_rfl (subset_union_left.trans hk)).trans
    ((hJ.all _ (hJ.flat j)).unique subset_rfl (subset_union_right.trans hk)).symm

/-- A flat interval is an open interval in (0,1). -/
theorem Mild.flat_ends (h : Mild U) (hS : IsFlat (dens U) S) :
    sInf S < sSup S ∧ S = Ioo (sInf S) (sSup S) := by
  obtain ⟨-, -, h1, h2, -⟩ := hS.shape h.density
  exact ⟨h1, h2⟩

theorem Mild.flat_law (h : Mild U) (hS : IsFlat (dens U) S) {L : ℝ} (hL : 0 ≤ L)
    (h1 : ∀ x ∈ S, ∀ y ∈ S, y - x ≤ L) : (law (dens U)).real S ≤ 2 * L := by
  refine (h.law_le hS.isOpen.measurableSet
    ((h.flat_const hS).1.trans Ioo_subset_Icc_self)).trans ?_
  gcongr
  refine ENNReal.toReal_le_of_le_ofReal hL ((Real.volume_le_diam S).trans
    (Metric.ediam_le fun x hx y hy => ?_))
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith [h1 x hx y hy], h1 y hy x hx⟩)

/-- **A change on the flat intervals makes no longer flat intervals.** -/
theorem Mild.short_add (h : Mild V) (hW : Mild fun x => V x + β x) (hJ : Flats (dens V) J)
    (h0 : ∀ x, (∀ k, x ∉ J k) → β x = 0) {L : ℝ}
    (hL : ∀ S, IsFlat (dens V) S → ∀ x ∈ S, ∀ y ∈ S, y - x ≤ L)
    (hS : IsFlat (dens fun x => V x + β x) S) (hx : x ∈ S) (hy : y ∈ S) (hL0 : 0 ≤ L) :
    y - x ≤ L := by
  by_contra! hlt
  obtain ⟨h1, c, hc⟩ := hW.flat_const hS
  have sub : Icc x y ⊆ S := hS.interval.out hx hy
  have key : ∀ z ∈ Ioo x y, V z = c := by
    intro z hz
    by_cases hzJ : ∀ k, z ∉ J k
    · have := hc z (sub (Ioo_subset_Icc_self hz)); rwa [h0 z hzJ, add_zero] at this
    push Not at hzJ
    obtain ⟨k, hk⟩ := hzJ
    obtain ⟨-, d, hd⟩ := h.flat_const (hJ.flat k)
    obtain ⟨e1, e2⟩ := h.flat_ends (hJ.flat k)
    rw [hd z hk]
    rw [e2] at hk
    have hcl : EqOn V (fun _ => d) (Icc (sInf (J k)) (sSup (J k))) := by
      rw [← closure_Ioo e1.ne, ← e2]
      exact EqOn.closure hd h.smooth.continuous continuous_const
    -- an end of the flat interval lies in `S`
    have fin {p : ℝ} (hp : p ∈ S) (hp1 : p ∉ J k) (hp2 : p ∈ Icc (sInf (J k)) (sSup (J k)))
        (hp3 : ∀ U : Set ℝ, IsOpen U → p ∈ U → (U ∩ J k).Nonempty) : d = c := by
      have h2 : ∀ i, p ∉ J i := fun i hi => by
        obtain ⟨q, hq⟩ := hp3 _ (hJ.flat i).isOpen hi
        exact hp1 (flats_unique hJ ⟨q, hq⟩ ▸ hi)
      have := hc p hp
      rw [h0 p h2, add_zero, hcl hp2] at this
      exact this
    have near {p : ℝ} (hp : p ∈ closure (J k)) (U : Set ℝ) (hU : IsOpen U) (hpU : p ∈ U) :
        (U ∩ J k).Nonempty := mem_closure_iff.1 hp U hU hpU
    have cl : closure (J k) = Icc (sInf (J k)) (sSup (J k)) := by
      conv_lhs => rw [e2]
      exact closure_Ioo e1.ne
    by_cases h3 : x ≤ sInf (J k)
    · have hm := left_mem_Icc.2 e1.le
      refine fin (sub ⟨h3, (hk.1.trans hz.2).le⟩) (fun h => ?_) hm (near (cl ▸ hm))
      exact (e2.subset h).1.ne rfl
    by_cases h4 : sSup (J k) ≤ y
    · have hm := right_mem_Icc.2 e1.le
      refine fin (sub ⟨(hz.1.trans hk.2).le, h4⟩) (fun h => ?_) hm (near (cl ▸ hm))
      exact (e2.subset h).2.ne rfl
    push Not at h3 h4
    have := hL _ (hJ.flat k) x (by rw [e2]; exact ⟨h3, (hz.1.trans hz.2).trans h4⟩) y
      (by rw [e2]; exact ⟨h3.trans (hz.1.trans hz.2), h4⟩)
    linarith
  have hxy : x < y := by linarith
  have h5 := h.flat_of_const (h1 hx).1.le hxy (h1 hy).2.le key
  have := hL _ h5 (x + (y - x - L) / 3) ⟨by linarith, by linarith⟩ (y - (y - x - L) / 3)
    ⟨by linarith, by linarith⟩
  linarith

/-- A radius that is small against all maximal flat intervals. -/
theorem Mild.exists_long (h : Mild U) (hs : Shape (dens U)) : ∃ r : ℝ, 0 < r ∧
    ∀ S, IsFlat (dens U) S → ∃ S', IsFlat (dens U) S' ∧ S ⊆ S' ∧
      ∃ x ∈ S', ∃ y ∈ S', 2 * r < y - x := by
  obtain ⟨K, J, hJ⟩ := exists_flats hs
  obtain ⟨c, c0, hc⟩ := exists_below (fun k => sSup (J k) - sInf (J k))
    fun k => sub_pos.2 (h.flat_ends (hJ.flat k)).1
  refine ⟨c / 4, by positivity, fun S hS => ?_⟩
  obtain ⟨k, hk, -⟩ := hJ.all S hS
  obtain ⟨e1, e2⟩ := h.flat_ends (hJ.flat k)
  have := hc k
  set p := sInf (J k)
  set q := sSup (J k)
  refine ⟨J k, hJ.flat k, hk, p + (q - p) / 8, ?_, q - (q - p) / 8, ?_, by linarith⟩ <;> rw [e2]
    <;> constructor <;> linarith

end TwoNormal
