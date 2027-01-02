module

public import TwoNormal.DecideSetup
import Mathlib.Tactic

/-!
# Chains in the zone

The scaled sample of a flat interval has no ties and no point at the ends of the zone, if the sample
has none (`smp_inj`, `smp_ne`). So a chain of knots in the zone costs at least `-n c relief`
(`zone_low`), by `tau_row` and `rgain_le`.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open TameBins
open FreeCuts (Knot below upto)
open FreeCuts.Notch (Rel)
open TameBins.Gap (IsCore IsBest knots)
open TameBins.FlatPiece (dv at' num' smp)

variable {h : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {X : Fin n → ℝ} {α β : ℝ}

theorem smp_inj (h : α < β) (hX : Function.Injective X) : Function.Injective (smp α β X) := by
  intro i j e
  have g := (sub_pos.2 h).ne'
  change (X _ - α) / (β - α) = (X _ - α) / (β - α) at e
  rw [div_left_inj' g, sub_left_inj] at e
  exact (Finset.orderEmbOfFin _ rfl).injective (hX e)

theorem smp_ne (h : α < β) {x : ℝ} (hx : ∀ i, X i ≠ α + (β - α) * x) (j) : smp α β X j ≠ x := by
  have g := (sub_pos.2 h).ne'
  intro e
  change (X _ - α) / (β - α) = x at e
  rw [div_eq_iff g] at e
  exact hx _ (by linarith)

/-- The counts of a knot in the scaled sample. -/
theorem counts_scaled (h : α < β) (hβ : ∀ i, X i ≠ β) {z : Knot} (hz : z ∈ knots (Icc 0 1) X)
    (h1 : α ≤ z.1) (h2 : z.1 ≤ β) :
    below (smp α β X) ((z.1 - α) / (β - α)) ≤ z.2 - below X α ∧
      z.2 - below X α ≤ upto (smp α β X) ((z.1 - α) / (β - α)) := by
  have g := sub_pos.2 h
  have ht : (z.1 - α) / (β - α) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) g.le, (div_le_one g).2 (by linarith)⟩
  have e : α + (β - α) * ((z.1 - α) / (β - α)) = z.1 := by field_simp; ring
  have b1 := TameBins.FlatPiece.below_part h X ht
  have b2 := TameBins.FlatPiece.upto_part h X ht (TameBins.FlatPiece.upto_eq hβ)
  simp only [OracleCount.CLT.aff, e] at b1 b2
  obtain ⟨-, k1, k2⟩ := hz
  have := FreeCuts.below_mono X h1
  constructor <;> omega

/-- **A chain in the zone** costs at least `-n c relief`. -/
theorem zone_low (R : Bump.Ready h J n) (hh : Level h) (hJ : Flats h J) (k : Fin K)
    (hX : Function.Injective X)
    (hno : ∀ i, X i ≠ zoneL (J k) n ((law h).real (J k)) ∧ X i ≠ zoneR (J k) n ((law h).real (J k))
      ∧ X i ≠ sSup (J k))
    (hz : sInf (J k) ≤ zoneL (J k) n ((law h).real (J k)) ∧
      zoneR (J k) n ((law h).real (J k)) ≤ sSup (J k))
    {l : List Knot} (hl : l.Pairwise Rel)
    (hk : ∀ z ∈ l, z ∈ knots (Icc 0 1) X ∧
      z.1 ∈ Icc (zoneL (J k) n ((law h).real (J k))) (zoneR (J k) n ((law h).real (J k)))) :
    -(n * h (mid (J k)) * relief n ((law h).real (J k)) (part (J k) X)) ≤
      bins (tau (bumped h J n) n (h (mid (J k)))) l := by
  obtain ⟨hlt, -, -⟩ := Bump.flat_level hh hJ k
  set α := sInf (J k)
  set β := sSup (J k)
  set p := (law h).real (J k)
  have hc : 0 < h (mid (J k)) := by linarith [Bump.height hh hJ k]
  have g := sub_pos.2 hlt
  have hp : 0 < p := by
    have e : p = h (mid (J k)) * (β - α) := Bump.mass hh hJ k
    rw [e]; exact mul_pos hc g
  have hI : ∀ z ∈ l, z.1 ∈ Icc α β := fun z hz' =>
    ⟨hz.1.trans (hk z hz').2.1, (hk z hz').2.2.trans hz.2⟩
  rw [tau_row R hh hJ k (o := below X α) (hl.imp fun h => h.1) fun a ha =>
    ⟨hI a ha, (FreeCuts.below_mono X (hI a ha).1).trans (hk a ha).1.2.1⟩]
  have hn : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans R.one
  have key : rgain n p (l.map fun a => ((a.1 - α) / (β - α), a.2 - below X α)) ≤
      relief n p (part (J k) X) := by
    refine rgain_le R.θ_pos hp (smp_inj hlt hX) (smp_ne hlt fun i => (hno i).1)
      (smp_ne hlt fun i => (hno i).2.1) ?_ ?_ ?_
    · rw [List.pairwise_map]
      exact hl.imp fun h => div_lt_div_of_pos_right (by linarith [h.1]) g
    · intro a ha
      obtain ⟨z, hz', rfl⟩ := List.mem_map.1 ha
      have k1 := (hk z hz').2
      simp only [zoneL, zoneR] at k1
      constructor
      · rw [le_div_iff₀ g]; linarith [k1.1]
      · rw [div_le_iff₀ g]; linarith [k1.2]
    · intro a ha
      obtain ⟨z, hz', rfl⟩ := List.mem_map.1 ha
      exact counts_scaled hlt (fun i => (hno i).2.2) (hk z hz').1 (hI z hz').1 (hI z hz').2
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ n * h (mid (J k)))
  linarith

end TwoNormal.Decide
