module

public import HaarRisk.KnotMenu
public import HaarRisk.KnotSlice
import HaarRisk.KnotSharp
import Mathlib.Tactic

/-! See `oracle/notes/knot-stein.md`, "Sharpness and negative excess noise at a fixed count". -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot

open MeasureTheory ProbabilityTheory

/-- Fit exactly `n - 1` midpoint splits in `n` blocks. The unsplit blocks have
total risk `5*n`, including the mean noise of the forced block averages. -/
def midpointMenu (n : ℕ) (hn : 2 ≤ n) : Menu (Fin n) where
  sets := Finset.univ.image fun i => Finset.univ.erase i
  ne := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact Finset.univ_nonempty.image _
  cover := by
    have : Nontrivial (Fin n) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨Finset.univ.erase j, Finset.mem_image_of_mem _ (Finset.mem_univ j),
      Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ i⟩⟩
  μ := fun _ => Real.sqrt 3
  price := fun _ => 0

variable (n : ℕ) (hn : 2 ≤ n)

theorem midpointMenu_fixed (S : Finset (Fin n)) :
    (midpointMenu n hn).fixed (5*n) S = 5 * (n : ℝ) - 2 * S.card := by
  simp only [Menu.fixed, midpointMenu, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- All competitors have the same fixed risk, two above the full grid. -/
theorem midpointMenu_member (S : Finset (Fin n)) (hS : S ∈ (midpointMenu n hn).sets) :
    S.card = n - 1 ∧ (midpointMenu n hn).fixed (5*n) S = 3*n + 2 := by
  have hc : S.card = n - 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    simp
  refine ⟨hc, ?_⟩
  rw [midpointMenu_fixed, hc, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem midpointMenu_lower (S : Finset (Fin n)) :
    3 * (n : ℝ) ≤ (midpointMenu n hn).fixed (5*n) S := by
  have hc : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hc' : (S.card : ℝ) ≤ n := by exact_mod_cast hc
  rw [midpointMenu_fixed]
  linarith

/-- Omitting the smallest squared observation is exactly score maximization. -/
theorem midpointMenu_wins_iff (z : Fin n → ℝ) (i : Fin n) :
    (midpointMenu n hn).Wins z (Finset.univ.erase i) ↔
      ∀ j, (Real.sqrt 3 + z i)^2 ≤ (Real.sqrt 3 + z j)^2 := by
  have hs (j : Fin n) :
      (midpointMenu n hn).score z (Finset.univ.erase j) + (Real.sqrt 3 + z j)^2 =
      ∑ k, (Real.sqrt 3 + z k)^2 := by
    simp only [Menu.score, midpointMenu, sub_zero]
    exact Finset.sum_erase_add _ (fun k => (Real.sqrt 3 + z k)^2) (Finset.mem_univ j)
  have hm (j : Fin n) : Finset.univ.erase j ∈ (midpointMenu n hn).sets :=
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  constructor
  · intro h j
    linarith only [hs i, hs j, h.2 _ (hm j)]
  · intro h
    refine ⟨hm i, fun S hS => ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
    linarith only [hs i, hs j, h j]

private theorem split_moment (i : Fin n) :
    Integrable (fun z : Fin n → ℝ => (z i)^2 - 3) (law (Fin n)) ∧
      (∫ z : Fin n → ℝ, ((z i)^2 - 3) ∂law (Fin n)) = -2 := by
  have he := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  have h : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq
  have h₂ : (∫ z : ℝ, z^2 ∂gaussianReal 0 1) = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simpa only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hv
  refine ⟨(he.integrable_comp_of_integrable h).sub (integrable_const _), ?_⟩
  change (∫ z, ((Function.eval i z)^2 - 3) ∂law (Fin n)) = -2
  rw [← integral_map he.measurable.aemeasurable
    (f := fun x : ℝ => x^2 - 3) (by fun_prop), he.map_eq,
    integral_sub h (integrable_const _), h₂]
  norm_num

private theorem midpointMenu_omission (pick : (Fin n → ℝ) → Finset (Fin n))
    (hp : ∀ z, (midpointMenu n hn).Wins z (pick z)) :
    ∃ I : (Fin n → ℝ) → Fin n, (∀ z, pick z = Finset.univ.erase (I z)) ∧
      ∀ (z : Fin n → ℝ) j, (Real.sqrt 3 + z (I z))^2 ≤ (Real.sqrt 3 + z j)^2 := by
  have hex (z : Fin n → ℝ) : ∃ i, pick z = Finset.univ.erase i := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hp z).1
    exact ⟨i, hi.symm⟩
  choose I hI using hex
  exact ⟨I, hI, fun z => (midpointMenu_wins_iff n hn z (I z)).mp (hI z ▸ hp z)⟩

/-- The selected loss equals the full grid loss plus the cost of the omitted split. -/
theorem midpointMenu_integral (I : (Fin n → ℝ) → Fin n)
    (hI : ∀ (z : Fin n → ℝ) j, (Real.sqrt 3 + z (I z))^2 ≤ (Real.sqrt 3 + z j)^2) :
    Integrable (fun z => (midpointMenu n hn).loss (5*n) z (Finset.univ.erase (I z)))
      (law (Fin n)) ∧
    (∫ z, (midpointMenu n hn).loss (5*n) z (Finset.univ.erase (I z)) ∂law (Fin n)) =
      3 * n + ∫ z, (3 - (z (I z))^2) ∂law (Fin n) := by
  have he (z : Fin n → ℝ) :
      (midpointMenu n hn).loss (5*n) z (Finset.univ.erase (I z)) =
      (5 * (n : ℝ) + ∑ i, ((z i)^2 - 3)) + (3 - (z (I z))^2) := by
    simp only [Menu.loss, midpointMenu, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    rw [← Finset.sum_erase_add _ (fun i => (z i)^2 - 3) (Finset.mem_univ (I z))]
    ring
  have hi := integrable_finsetSum Finset.univ fun i _ => (split_moment n i).1
  have hf : Integrable (fun z : Fin n → ℝ => 5 * (n : ℝ) + ∑ i, ((z i)^2 - 3))
      (law (Fin n)) := (integrable_const _).add hi
  simp_rw [he]
  refine ⟨hf.add (sharp_integrable I hI), ?_⟩
  rw [integral_add hf (sharp_integrable I hI),
    integral_add (integrable_const _) hi,
    integral_finsetSum _ (fun i _ => (split_moment n i).1)]
  simp only [(split_moment n _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, integral_const, probReal_univ, one_smul]
  ring

/-- On this menu, any score winner has total excess risk at most `C/n²`
above the full grid, uniformly in the tie rule. -/
theorem midpointMenu_upper : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
    (pick : (Fin n → ℝ) → Finset (Fin n)), (∀ z, (midpointMenu n hn).Wins z (pick z)) →
    (∫ z, (midpointMenu n hn).loss (5*n) z (pick z) ∂law (Fin n)) ≤
      3*n + C / (n : ℝ)^2 := by
  obtain ⟨C, hC, h⟩ := sharp_upper
  refine ⟨C, hC, fun n hn pick hp => ?_⟩
  obtain ⟨I, hI, hmin⟩ := midpointMenu_omission n hn pick hp
  simp_rw [hI]
  rw [(midpointMenu_integral n hn I hmin).2]
  exact add_le_add_right (h n hn I hmin) _

theorem midpointMenu_has_winner :
    ∃ pick : (Fin n → ℝ) → Finset (Fin n), ∀ z, (midpointMenu n hn).Wins z (pick z) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hex (z : Fin n → ℝ) : ∃ i, ∀ j, (Real.sqrt 3 + z i)^2 ≤ (Real.sqrt 3 + z j)^2 := by
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image
      (fun i => (Real.sqrt 3 + z i)^2) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose I hI using hex
  have hp (z : Fin n → ℝ) := (midpointMenu_wins_iff n hn z (I z)).mpr (hI z)
  exact ⟨fun z => Finset.univ.erase (I z), hp⟩

/-- Finite menus with all competitors at deterministic gap two but selected
excess risk of order at most `n⁻²`. Dividing by length `2*n*d_*` gives a
cubic bound in the width gap per unit length. -/
theorem example_upper : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
    ∃ (M : Menu (Fin n)) (pick : (Fin n → ℝ) → Finset (Fin n)),
    (∀ z, M.Wins z (pick z)) ∧
    (∀ S ∈ M.sets, S.card = n - 1 ∧ M.fixed (5*n) S = 3*n + 2) ∧
    (∀ S, 3 * (n : ℝ) ≤ M.fixed (5*n) S) ∧
    (∫ z, M.loss (5*n) z (pick z) ∂law (Fin n)) ≤ 3*n + C / (n : ℝ)^2 := by
  obtain ⟨C, hC, h⟩ := midpointMenu_upper
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨pick, hp⟩ := midpointMenu_has_winner n hn
  exact ⟨midpointMenu n hn, pick, hp, midpointMenu_member n hn,
    midpointMenu_lower n hn, h n hn pick hp⟩

/-- The fitted excess noise is precisely the loss above the full grid, minus two. -/
theorem midpointMenu_noise (pick : (Fin n → ℝ) → Finset (Fin n))
    (hp : ∀ z, (midpointMenu n hn).Wins z (pick z)) :
    (∫ z : Fin n → ℝ, ∑ i ∈ pick z, ((z i)^2 - 1) ∂law (Fin n)) =
      (∫ z, (midpointMenu n hn).loss (5*n) z (pick z) ∂law (Fin n)) - (3*n + 2) := by
  have he (z : Fin n → ℝ) : (∑ i ∈ pick z, ((z i)^2 - 1)) =
      (midpointMenu n hn).loss (5*n) z (pick z) - (3*n + 2) := by
    rw [← (midpointMenu_member n hn _ (hp z).1).2, Menu.loss, Menu.fixed,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hi : Integrable (fun z => (midpointMenu n hn).loss (5*n) z (pick z)) (law (Fin n)) := by
    obtain ⟨I, hI, hmin⟩ := midpointMenu_omission n hn pick hp
    simp_rw [hI]
    exact (midpointMenu_integral n hn I hmin).1
  simp_rw [he]
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]

/-- In particular, for all sufficiently large menus the excess noise is negative. -/
theorem midpointMenu_negative : ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n →
    ∀ (pick : (Fin n → ℝ) → Finset (Fin n)), (∀ z, (midpointMenu n hn).Wins z (pick z)) →
    (∫ z : Fin n → ℝ, ∑ i ∈ pick z, ((z i)^2 - 1) ∂law (Fin n)) < 0 := by
  obtain ⟨C, _, h⟩ := midpointMenu_upper
  obtain ⟨N, hN⟩ := exists_nat_gt C
  refine ⟨N, fun n hn hNn pick hp => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : C < n := hN.trans_le (by exact_mod_cast hNn)
  have ht : C / (n : ℝ)^2 < 2 := by
    apply (div_lt_iff₀ (pow_pos (by linarith : (0 : ℝ) < n) 2)).mpr
    nlinarith
  rw [midpointMenu_noise n hn pick hp]
  linarith only [h n hn pick hp, ht]

end OracleCount.Knot
