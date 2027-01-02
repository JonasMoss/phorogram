module

public import TwoNormal.DecideZone
public import TwoNormal.DecideNone
import Mathlib.Tactic

/-!
# A nearly best row as a chain of knots

`row_chain`: either the relief is below `η'`, or a nearly best row of places near the bump gives a
chain of knots in the zone whose cost is at most `-n c (relief - η')`.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open TameBins
open FreeCuts (Knot below upto)
open FreeCuts.Notch (Rel)
open TameBins.Gap (IsCore IsBest knots)
open TameBins.FlatPiece (dv at' at_mem num' smp)

variable {h : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {X : Fin n → ℝ}

/-- The places of a row lie in the zone. -/
theorem row_place (hθ : 0 < θ n) {p : ℝ} (hp : 0 < p) {u : ℚ}
    (hu : |(u : ℝ)| ≤ θ n ^ (-(3 / 4) : ℝ)) :
    1 / 2 + u * θ n / p ∈ Icc (1 / 2 - reach n p) (1 / 2 + reach n p) := by
  have e := (reach_unit hθ hp).1
  unfold unit at e
  have er : reach n p = θ n ^ (-(3 / 4) : ℝ) * θ n / p := by
    rw [← e]; field_simp; ring
  have : |(u : ℝ) * θ n / p| ≤ reach n p := by
    rw [er, abs_div, abs_mul, abs_of_pos hθ, abs_of_pos hp]
    gcongr
  rw [abs_le] at this
  constructor <;> linarith [this.1, this.2]

/-- **A nearly best row** as a chain of knots in the zone. -/
theorem row_chain (R : Bump.Ready h J n) (hh : Level h) (hJ : Flats h J) (k : Fin K)
    (hz : sInf (J k) ≤ zoneL (J k) n ((law h).real (J k)) ∧
      zoneR (J k) n ((law h).real (J k)) ≤ sSup (J k)) {η' : ℝ} (hη : 0 < η') :
    relief n ((law h).real (J k)) (part (J k) X) < η' ∨ ∃ r : List Knot, r ≠ [] ∧
      r.Pairwise Rel ∧ (∀ z ∈ r, z ∈ knots (Icc 0 1) X ∧
        z.1 ∈ Icc (zoneL (J k) n ((law h).real (J k))) (zoneR (J k) n ((law h).real (J k)))) ∧
      bins (tau (bumped h J n) n (h (mid (J k)))) r ≤
        -(n * h (mid (J k)) * (relief n ((law h).real (J k)) (part (J k) X) - η')) := by
  obtain ⟨hlt, -, -⟩ := Bump.flat_level hh hJ k
  set α := sInf (J k)
  set β := sSup (J k)
  set p := (law h).real (J k)
  set Y := part (J k) X
  have hc : 0 < h (mid (J k)) := by linarith [Bump.height hh hJ k]
  have g := sub_pos.2 hlt
  have hp : 0 < p := by
    have e : p = h (mid (J k)) * (β - α) := Bump.mass hh hJ k
    rw [e]; exact mul_pos hc g
  have hθ := R.θ_pos
  obtain ⟨l, hl, hgain⟩ := exists_row n p Y hη
  rcases l with _ | ⟨u₀, l'⟩
  · left; change relief n p Y - η' < 0 at hgain; linarith
  right
  set l := u₀ :: l'
  set pl : ℚ → ℝ := fun u => 1 / 2 + u * θ n / p
  set r := l.map fun u => at' X (α + (β - α) * pl u)
  have hpl : ∀ u ∈ l, pl u ∈ Icc (1 / 2 - reach n p) (1 / 2 + reach n p) :=
    fun u hu => row_place hθ hp (hl.2 u hu)
  have hz' := hz
  simp only [zoneL, zoneR] at hz'
  have h01 : ∀ u ∈ l, pl u ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    have := hpl u hu
    have a : 0 ≤ 1 / 2 - reach n p := by
      by_contra hc'; push_neg at hc'; nlinarith [hz'.1]
    have b : 1 / 2 + reach n p ≤ 1 := by
      by_contra hc'; push_neg at hc'; nlinarith [hz'.2]
    exact ⟨a.trans this.1, this.2.trans b⟩
  have hmem : ∀ z ∈ r, z ∈ knots (Icc 0 1) X ∧ z.1 ∈ Icc (zoneL (J k) n p) (zoneR (J k) n p) ∧
      z.1 ∈ Icc α β := by
    intro z hz0
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz0
    have a := hpl u hu
    have b := h01 u hu
    have hα0 : α ∈ Icc (0 : ℝ) 1 := ((Bump.flat_level hh hJ k).2.2 α ⟨le_rfl, hlt.le⟩).1
    have hβ0 : β ∈ Icc (0 : ℝ) 1 := ((Bump.flat_level hh hJ k).2.2 β ⟨hlt.le, le_rfl⟩).1
    have c1 : α ≤ α + (β - α) * pl u := by nlinarith [b.1]
    have c2 : α + (β - α) * pl u ≤ β := by nlinarith [b.2]
    refine ⟨at_mem ⟨hα0.1.trans c1, c2.trans hβ0.2⟩, ?_, c1, c2⟩
    simp only [zoneL, zoneR, at']
    constructor <;> nlinarith [a.1, a.2]
  have hsort : r.Pairwise (·.1 < ·.1) := by
    rw [List.pairwise_map]
    refine hl.1.imp fun {a b} hab => ?_
    simp only [at', pl]
    have : (a : ℝ) < b := by exact_mod_cast hab
    have : (a : ℝ) * θ n / p < b * θ n / p :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right this hθ) hp
    nlinarith
  refine ⟨r, by simp only [r, l, List.map_cons]; exact List.cons_ne_nil _ _,
    hsort.imp_of_mem fun ha hb hab =>
    knots_rel (hmem _ ha).1 (hmem _ hb).1 hab, fun z hz0 => ⟨(hmem z hz0).1, (hmem z hz0).2.1⟩, ?_⟩
  rw [tau_row R hh hJ k (o := below X α) hsort fun a ha => ⟨(hmem a ha).2.2, by
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha
    exact FreeCuts.below_mono X (hmem _ ha).2.2.1⟩]
  have e : (r.map fun a => ((a.1 - α) / (β - α), a.2 - below X α)) =
      l.map fun u => (pl u, below Y (pl u)) := by
    simp only [r, List.map_map]
    apply List.map_congr_left
    intro u hu
    have b := TameBins.FlatPiece.below_part hlt X (h01 u hu)
    change below Y (pl u) + below X α = below X (α + (β - α) * pl u) at b
    simp only [Function.comp, at']
    refine Prod.ext ?_ ?_
    · field_simp; ring
    · simp only; omega
  rw [e, ← gain_eq hθ hp Y l]
  have : (0 : ℝ) ≤ n * h (mid (J k)) := by positivity
  nlinarith

end TwoNormal.Decide
