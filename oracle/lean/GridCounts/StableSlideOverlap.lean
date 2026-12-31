module
public import GridCounts.StableSlideDir
public import GridCounts.StableSlideMass
public import GridCounts.StableSlideMeas
public import GridCounts.StableSlideVariance
import Mathlib.Tactic

/-! # How many near ties can land at the same height?

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Translate a candidate along a rounded outgoing slope. All its images give a cost improvement. Apply the slope and time bounds separately to control the multiplicity, regardless of the number of directions tested.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r D γ η z p u : ℝ} {W : ℝ → ℝ}

def slideLand (S : Set ℝ) (l r D γ z : ℝ) (W : ℝ → ℝ) (p : ℝ) (i : ℤ) : Set ℝ :=
  {Y | (W,Y-(z-p)*slideDir D i) ∈ slideEvent S l r D γ p (slideBand D i)}

theorem slideLand_meas (hf : (S ∩ Icc l r).Finite) (hD : 0 < D) (i : ℤ) :
    MeasurableSet (slideLand S l r D γ z W p i) :=
  (measurableSet_slideEvent hf D γ p hD (measurableSet_slideBand D i)).preimage
    (show Measurable (fun Y : ℝ => (W,Y-(z-p)*slideDir D i)) by fun_prop)

theorem slideLand_gain (hD : 0 < D) (hp : p < z) (hp' : z-p ≤ D/4)
    (hgain : 16*(γ+η) < D^2*(z-p)) (i : ℤ) :
    slideLand S l r D γ z W p i ⊆ {Y | ¬ slideFloor S l r η W z Y} := by
  rintro Y ⟨a,b,s,h,hi⟩ he
  have h₁ := he a h.left b h.right (h.before.trans hp) (by linarith only [h.long,hp',hD])
  have h₂ := (slideValue_move (Y := Y) h.before h.short h.long hD h.slope hp hp'
    (slideBand.cone hi hp (sub_add_cancel _ _).symm)).trans h.cost
  linarith only [h₁,h₂,hgain]

theorem slideLand_mass (hf : (S ∩ Icc l r).Finite) (hl : l ∈ S) (hr : r ∈ S)
    (hD : 0 < D) (hu : 0 < u) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (I : Finset ℝ) (J : Finset ℤ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsep : ∀ p ∈ I, ∀ q ∈ I, p < q → u ≤ q-p)
    (hs : ∀ p ∈ I, p < z ∧ z-p ≤ D/4 ∧ 16*(γ+η) < D^2*(z-p)) :
    (∑ p ∈ I, ∑ i ∈ J, μ.real (slideLand S l r D γ z W p i)) ≤
      ↑(803*(⌊32*γ/(D^2*u)⌋₊+1) : ℕ) * μ.real {Y | ¬ slideFloor S l r η W z Y} := by
  refine slide_mass μ I J _ _ _ (fun _ _ _ _ => slideLand_meas hf hD _) ?_ ?_ ?_
  · exact ((measurableSet_slideFloor hf η z).preimage
      (measurable_prodMk_left (x := W))).compl
  · exact fun p hp i _ => slideLand_gain hD (hs p hp).1 (hs p hp).2.1 (hs p hp).2.2 i
  intro Y
  refine slide_card I J (fun p i => Y ∈ slideLand S l r D γ z W p i) hu hγ hD hsep ?_ ?_
  · rintro p hp i _ ⟨a,b,s,h,hi⟩ q hq j _ ⟨c,d,t,h',hj⟩
    exact slideDir_spread hf hl hr hD (hs p hp).1 (hs q hq).1 (hs p hp).2.1 (hs q hq).2.1
      (by linarith only [hγ,hη,(hs p hp).2.2]) (by linarith only [hγ,hη,(hs q hq).2.2]) h hi h' hj
  rintro p hp q hq i _ ⟨a,b,s,h,hi⟩ ⟨c,d,t,h',_⟩ hpq
  exact slideDir_span hD (hs p hp).2.1 hpq (hs q hq).1 h hi h'.lower

end OracleCount.GridCone
