module

public import TwoNormal.PinMTwo
import TameBins.FlatStable
import Mathlib.Tactic

/-!
# The fourth moment of the number of bins

`measurable_pinNo`, `pinNo_integrable`, and `pinNo_fourth`: the fourth moment of `pinNo` is at most
`C m²`, with one constant for all sample sizes and all flat intervals.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open OracleCount (iidLaw inside sub mem_inside)
open TameBins.FlatPiece (uniformLaw ups line lam ups_le tube_moment)
open FreeCuts (below)

variable {n m : ℕ} {p : ℝ}

/-! ### Measurability -/

theorem measurable_lam_ups (α β : ℝ) {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable fun Y : Fin m → ℝ => ups (lam Y α β) Y I := by
  have hc (t : ℝ) : Measurable fun Y : Fin m → ℝ => (below Y t : ℝ) :=
    (measurable_of_countable fun j : ℕ => (j : ℝ)).comp (measurable_below_at t)
  refine measurable_ups (v := fun Y => lam Y α β) (fun i => ?_) hI
  unfold lam
  exact (hc α).add ((((hc β).sub (hc α)).div_const _).mul ((measurable_pi_apply i).sub_const _))

/-- **`pinNo` is measurable.** -/
theorem measurable_pinNo (n m : ℕ) (p : ℝ) : Measurable (pinNo n p : (Fin m → ℝ) → ℕ) := by
  classical
  unfold pinNo sides
  exact Measurable.ite (measurable_pinned n m p)
    ((measurable_lam_ups _ _ measurableSet_Ioc).add (measurable_lam_ups _ _ measurableSet_Ioc))
    ((measurable_lam_ups _ _ measurableSet_Ioc).add (measurable_lam_ups _ _ measurableSet_Ioc))

theorem pinNo_le_card (Y : Fin m → ℝ) : pinNo n p Y ≤ 2 * m := by
  unfold pinNo sides
  split_ifs <;> exact (Nat.add_le_add (ups_le _ _ _) (ups_le _ _ _)).trans_eq (two_mul m).symm

/-- All powers of `pinNo` are integrable. -/
theorem pinNo_integrable (n m : ℕ) (p : ℝ) (j : ℕ) {μ : Measure (Fin m → ℝ)} [IsFiniteMeasure μ] :
    Integrable (fun Y => (pinNo n p Y : ℝ) ^ j) μ :=
  integrable_count (measurable_pinNo n m p) pinNo_le_card j

/-! ### One side -/

/-- The fourth moment of the crossings of one line. -/
theorem mom_fourth : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (d : ℝ),
    mom 4 k d ≤ C * ((k : ℝ) ^ 2 + (d - k) ^ 4) := by
  obtain ⟨C, hC, H⟩ := tube_moment
  refine ⟨8 * C, by positivity, fun k d => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [mom_zero (by norm_num)]; positivity
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs := Real.sqrt_pos.2 hk'
  set r := 1 + |d - k| / √k
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have er : r * √k = √k + |d - k| := by simp only [r]; field_simp
  obtain ⟨S, -, h0, hi, hS, hY⟩ := H k r hr
  have h1 : mom 4 k d ≤ C * r ^ 4 * k ^ 2 := by
    refine (integral_mono_ae (integrable_count (measurable_line_ups k 0 d measurableSet_Ioc)
      (ups_le _ · _) 4) hi ?_).trans hS
    filter_upwards [hY] with Y hY
    have := hY 0 d (by rw [abs_zero]; positivity) (by rw [zero_add, er]; linarith)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 4
  have h2 : r ^ 4 * (k : ℝ) ^ 2 ≤ 8 * ((k : ℝ) ^ 2 + (d - k) ^ 4) := by
    have e1 : √(k : ℝ) ^ 4 = (k : ℝ) ^ 2 := by
      rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hk'.le]
    have e2 : |d - k| ^ 4 = (d - k) ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [← e1, ← mul_pow, er, ← e2]
    exact (add_pow_le (Real.sqrt_nonneg _) (abs_nonneg _) 4).trans_eq (by norm_num)
  calc _ ≤ C * (r ^ 4 * k ^ 2) := by rw [← mul_assoc]; exact h1
    _ ≤ C * (8 * ((k : ℝ) ^ 2 + (d - k) ^ 4)) := by gcongr
    _ = _ := by ring

theorem right_real (h : Zoned n p) : (flatLaw n p).real (rightSide n p) = 1 / 2 - reach n p := by
  have h1 := h.half
  have h2 := h.reach_pos
  rw [measureReal_def, rightSide, flat_off h measurableSet_Ico
    (Ico_subset_Ico_left (by linarith)) fun t ht => .inr ht.1, Real.volume_Ico,
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- The mean fourth moment on one side, for the number of observations there. -/
theorem side_fourth {C : ℝ} (hC : 0 ≤ C)
    (H : ∀ (k : ℕ) (d : ℝ), mom 4 k d ≤ C * ((k : ℝ) ^ 2 + (d - k) ^ 4)) (h : Zoned n p) {S : Set ℝ}
    (hS : MeasurableSet S) (hp : (flatLaw n p).real S = 1 / 2 - reach n p) {M : (Fin m → ℝ) → ℝ}
    (hM : ∀ Y, M Y = mom 4 (inside Y S).card (sideRise n p Y (inside Y S).card)) (h0 : ∀ Y, 0 ≤ M Y) :
    ∫ Y, M Y ∂iidLaw (flatLaw n p) m ≤ 2 * C * m ^ 2 := by
  classical
  have := flatLaw_prob h
  let φ (k : ℕ) : ℝ := C * ((m : ℝ) ^ 2 + ((k : ℝ) - m * (1 / 2 - reach n p)) ^ 4)
  have h1 (Y : Fin m → ℝ) : M Y ≤ φ (inside Y S).card := by
    have hk : ((inside Y S).card : ℝ) ≤ m := by exact_mod_cast card_le Y S
    have hk2 : ((inside Y S).card : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
    rw [hM]
    refine (H _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hk2 ?_) hC)
    unfold sideRise side
    split_ifs
    · rw [sub_self, zero_pow (by norm_num)]; positivity
    · exact le_of_eq (by ring)
  have hφ : Integrable (fun Y : Fin m → ℝ => φ (inside Y S).card) (iidLaw (flatLaw n p) m) :=
    (adm_card (S := ∅) hS (off_card (empty_disjoint S))).integrable
  refine (integral_mono_of_nonneg (.of_forall h0) hφ (.of_forall h1)).trans ?_
  rw [card_mean hS φ, hp]
  have h2 := bin_fourth (q := 1 / 2 - reach n p) (by linarith [h.half])
    (by linarith [h.reach_pos]) m
  have e : φ = fun k : ℕ => C • (((k : ℝ) - m * (1 / 2 - reach n p)) ^ 4 + (m : ℝ) ^ 2) := by
    funext k; simp only [φ, smul_eq_mul]; ring
  rw [e, binMean_smul, binMean_add, binMean_const, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h2 hC]

/-! ### Both sides -/

theorem mom_nonneg (r k : ℕ) (d : ℝ) : 0 ≤ mom r k d := integral_nonneg fun Y => by positivity

/-- **The fourth moment of the number of bins.** -/
theorem pinNo_fourth : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (p : ℝ), Zoned n p → ∀ m : ℕ,
    ∫ Y, (pinNo n p Y : ℝ) ^ 4 ∂iidLaw (flatLaw n p) m ≤ C * m ^ 2 := by
  obtain ⟨C, hC, H⟩ := mom_fourth
  refine ⟨32 * C, by positivity, fun n p h m => ?_⟩
  have := flatLaw_prob h
  have r0 := h.reach_pos
  have r1 := h.half
  have mL : MeasurableSet (leftSide n p) := measurableSet_Ico
  have mR : MeasurableSet (rightSide n p) := measurableSet_Ico
  have he := measurable_pinned n m p
  have dL : Disjoint (leftSide n p) (zone n p) := disjoint_left.2 fun x a b => a.2.not_ge b.1
  have dR : Disjoint (rightSide n p) (zone n p) := disjoint_left.2 fun x a b => b.2.not_ge a.1
  have one (S : Set ℝ) : Adm S fun _ : Fin m → ℝ => (1 : ℝ) :=
    ⟨measurable_const, fun _ _ _ _ => rfl, 1, fun _ => by simp⟩
  have l1 := side_avg (s := fun _ _ => 0) (d := side n p m) mL ⟨0, le_rfl, by linarith⟩
    (left_restricts h m) he (off_pinned h dL (.inl fun x hx => hx.2)) (one _) 4
  have l2 := side_avg (s := fun k c => k - c) (d := side n p m) mR
    ⟨1 / 2 + reach n p, le_rfl, by linarith⟩ (right_restricts h m) he
    (off_pinned h dR (.inr fun x hx => by linarith [hx.1])) (one _) 4
  simp only [one_mul] at l1 l2
  have b1 := side_fourth (m := m) hC H h mL (left_real h)
    (M := sideMom (leftSide n p) (fun _ _ => 0) (Pinned n p) (side n p m) 4)
    (fun Y => left_mom n p 4 Y) fun Y => by rw [left_mom]; exact mom_nonneg _ _ _
  have b2 := side_fourth (m := m) hC H h mR (right_real h)
    (M := sideMom (rightSide n p) (fun k c => k - c) (Pinned n p) (side n p m) 4)
    (fun Y => right_mom h (by norm_num) Y) fun Y => by
      rw [right_mom h (by norm_num)]; exact mom_nonneg _ _ _
  rw [← l1] at b1
  rw [← l2] at b2
  have iL : Integrable (leftNo n p 4) (iidLaw (flatLaw n p) m) :=
    .of_bound (measurable_sideNo mL he 4).aestronglyMeasurable _ (.of_forall sideNo_abs)
  have iR : Integrable (rightNo n p 4) (iidLaw (flatLaw n p) m) :=
    .of_bound (measurable_sideNo mR he 4).aestronglyMeasurable _ (.of_forall sideNo_abs)
  have hle : ∀ᵐ Y ∂iidLaw (flatLaw n p) m, (pinNo n p Y : ℝ) ^ 4 ≤
      8 * (leftNo n p 4 Y + rightNo n p 4 Y) := by
    filter_upwards [ae_plain h m] with Y hY
    rw [pinNo_sides h hY]
    have e1 : leftNo n p 4 Y = leftNo n p 1 Y ^ 4 := by simp only [leftNo, sideNo, upsPow, pow_one]
    have e2 : rightNo n p 4 Y = rightNo n p 1 Y ^ 4 := by
      simp only [rightNo, sideNo, upsPow, pow_one]
    have p1 : 0 ≤ leftNo n p 1 Y := by unfold leftNo sideNo upsPow; positivity
    have p2 : 0 ≤ rightNo n p 1 Y := by unfold rightNo sideNo upsPow; positivity
    rw [e1, e2]
    exact (add_pow_le p1 p2 4).trans_eq (by norm_num)
  refine (integral_mono_ae (pinNo_integrable n m p 4) ((iL.add iR).const_mul 8) hle).trans ?_
  have e3 : ∫ Y, 8 * (leftNo n p 4 Y + rightNo n p 4 Y) ∂iidLaw (flatLaw n p) m =
      8 * (∫ Y, leftNo n p 4 Y ∂iidLaw (flatLaw n p) m +
        ∫ Y, rightNo n p 4 Y ∂iidLaw (flatLaw n p) m) := by
    rw [integral_const_mul, integral_add iL iR]
  refine e3.trans_le ?_
  have b1' : ∫ Y, leftNo n p 4 Y ∂iidLaw (flatLaw n p) m ≤ 2 * C * m ^ 2 := b1
  have b2' : ∫ Y, rightNo n p 4 Y ∂iidLaw (flatLaw n p) m ≤ 2 * C * m ^ 2 := b2
  linarith

end TwoNormal
