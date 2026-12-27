module

public import HaarRisk.KnotExample
import Mathlib.Tactic

/-! See `oracle/notes/knot-stein.md`, "How much width cost must remain?"
and "Sharpness and negative excess noise at a fixed count". -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot

open MeasureTheory

/-- The cubic lower bound (3), allowing an arbitrary common baseline. -/
def CubicBound : Prop :=
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι] (M : Menu ι) {base target L : ℝ}
    (pick : (ι → ℝ) → Finset ι), (∀ z, M.Wins z (pick z)) →
    (∀ A : Finset (Finset ι), A.Nonempty → A ⊆ M.sets →
      target ≤ M.fixed base (A.biUnion id)) →
    (∀ S ∈ M.sets, (S.card : ℝ) ≤ M.fixed base S) → 0 < L → target ≤ L →
    (let w := ((∫ z, M.fixed base (pick z) ∂law ι) - target) / L
     w * min w 1 ^ 2 / 4096 ≤ (∫ z, M.loss base z (pick z) ∂law ι) / L - target / L)

/-- On `n` blocks of length `2d`, the complete grid costs `rL`, while every
candidate uses `2n - 1` bins and costs `rL + 2` under independent refitting.
For every tie rule, the fitted excess risk per length has order `w³`, and
the expected excess noise differs from `-2` by a positive term of order at
most `n⁻²`. The common block averages cancel in the excess noise. -/
def MidpointSharpness : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, d^3 = 6 → ∀ (n : ℕ) (hn : 2 ≤ n),
    let M := midpointMenu n hn
    let L := 2 * n * d
    let r := 3 / (2*d)
    let w := 1 / (n*d)
    0 < w ∧ w ≤ 1 ∧
    M.fixed (5*n) (M.sets.biUnion id) = r*L ∧
    (∀ S ∈ M.sets, n + S.card = 2*n - 1 ∧ M.fixed (5*n) S = r*L + 2) ∧
    (∃ pick : (Fin n → ℝ) → Finset (Fin n), ∀ z, M.Wins z (pick z)) ∧
    ∀ pick : (Fin n → ℝ) → Finset (Fin n), (∀ z, M.Wins z (pick z)) →
      let excess := (∫ z, M.loss (5*n) z (pick z) ∂law (Fin n)) / L - r
      let noise := ∫ z : Fin n → ℝ, ∑ i ∈ pick z, ((z i)^2 - 1) ∂law (Fin n)
      ((∫ z, M.fixed (5*n) (pick z) ∂law (Fin n)) - r*L) / L = w ∧
      w^3 / 4096 ≤ excess ∧ excess ≤ C * w^3 ∧
      -2 < noise ∧ noise ≤ -2 + C / (n : ℝ)^2

/-- A single unsplit block costs five and its midpoint contrast has energy three. -/
theorem midpoint_block {d : ℝ} (hd : d^3 = 6) :
    (2*d)^3/12 + 1 = 5 ∧ (2*d)^3/16 = 3 := by
  constructor <;> linarith

theorem sandwich (h : CubicBound) : MidpointSharpness := by
  obtain ⟨C, hC, hupper⟩ := midpointMenu_upper
  refine ⟨2*C, by positivity, ?_⟩
  intro d hd n hn M L r w
  have hodd : Odd 3 := by decide
  have hd₁ : 3/2 < d := hodd.pow_lt_pow.mp (by rw [hd]; norm_num)
  have hd₂ : d < 2 := hodd.pow_lt_pow.mp (by rw [hd]; norm_num)
  have hd₀ : 0 < d := by linarith
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hL : 0 < L := by unfold L; positivity
  have ht : 3 * (n : ℝ) ≤ L := by unfold L; nlinarith
  have hr : r*L = 3 * (n : ℝ) := by unfold r L; field_simp
  have hw : 0 < w := by unfold w; positivity
  have hw₁ : w ≤ 1 := by
    unfold w
    apply (div_le_iff₀ (by positivity : 0 < n*d)).mpr
    nlinarith
  refine ⟨hw, hw₁, ?_, ?_, midpointMenu_has_winner n hn, ?_⟩
  · have hall : M.sets.biUnion id = Finset.univ := by
      ext i
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact M.cover i
    rw [hall, hr]
    unfold M
    rw [midpointMenu_fixed, Finset.card_univ, Fintype.card_fin]
    ring
  · intro S hS
    obtain ⟨hc, hf⟩ := midpointMenu_member n hn S hS
    rw [hr]
    exact ⟨by omega, hf⟩
  intro pick hp excess noise
  have hf (z : Fin n → ℝ) := (midpointMenu_member n hn _ (hp z).1).2
  have hw' : ((∫ z, M.fixed (5*n) (pick z) ∂law (Fin n)) - 3*n) / L = w := by
    unfold M
    simp_rw [hf]
    rw [integral_const, probReal_univ, one_smul]
    unfold w L
    field_simp
    ring
  have hlo : w^3 / 4096 ≤ excess := by
    have hs (S : Finset (Fin n)) (_ : S ∈ M.sets) : (S.card : ℝ) ≤ M.fixed (5*n) S := by
      have hc : S.card ≤ n := by simpa using Finset.card_le_univ S
      have hc' : (S.card : ℝ) ≤ n := by exact_mod_cast hc
      exact le_trans (by linarith : (S.card : ℝ) ≤ 3*n) (midpointMenu_lower n hn S)
    have hb := h M pick hp (fun _ _ _ => midpointMenu_lower n hn _) hs hL ht
    have hr' : 3 * (n : ℝ) / L = r := (div_eq_iff hL.ne').mpr hr.symm
    dsimp only at hb
    rw [hw', min_eq_left hw₁, hr', ← pow_succ' w 2] at hb
    exact hb
  have hu := hupper n hn pick hp
  refine ⟨by rw [hr]; exact hw', hlo, ?_, ?_, ?_⟩
  · calc
      excess ≤ (3*n + C/(n : ℝ)^2) / L - r :=
        sub_le_sub (div_le_div_of_nonneg_right hu hL.le) le_rfl
      _ = C * d^2 / 2 * w^3 := by unfold L r w; field_simp; ring
      _ ≤ 2*C * w^3 := by
        have hsq : d^2 ≤ 4 := by nlinarith
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · have he : 0 < excess := lt_of_lt_of_le (by positivity) hlo
    have hp' := (lt_div_iff₀ hL).mp (sub_pos.mp he)
    rw [hr] at hp'
    unfold noise
    rw [midpointMenu_noise n hn pick hp]
    unfold M at hp'
    linarith only [hp']
  · unfold noise
    rw [midpointMenu_noise n hn pick hp]
    linarith only [hu, show 0 < C / (n : ℝ)^2 by positivity,
      mul_div_assoc (2 : ℝ) C ((n : ℝ)^2)]

end OracleCount.Knot
