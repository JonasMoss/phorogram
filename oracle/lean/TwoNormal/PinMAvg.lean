module

public import TwoNormal.PinMTwo
import Mathlib.Tactic

/-!
# The first two moments of `pinNo` as means over three numbers

`pin_first`, `pin_second`: in means with a factor that depends only on the numbers of observations
left of the zone and in the zone, `pinNo` and its square may be replaced by functions of these two
numbers and of `relief`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open CantorBins
open OracleCount (iidLaw inside sub mem_inside)
open TameBins.FlatPiece (uniformLaw ups line ups_le Restricts)

variable {n m k r : ℕ} {p : ℝ} {S : Set ℝ}

/-- The mean number of crossings for `a` observations on the left and `b` on the right. The gain `x`
near the bump decides on the lines. -/
def firstOf (d : ℝ) (m a b : ℕ) (x : ℝ) : ℝ := if 4 * ((a - d) / √m) ^ 2 < x then
  mom 1 a a + mom 1 b b else mom 1 a d + mom 1 b d

/-- The mean square. -/
def secondOf (d : ℝ) (m a b : ℕ) (x : ℝ) : ℝ := if 4 * ((a - d) / √m) ^ 2 < x then
  mom 2 a a + mom 2 b b + 2 * (mom 1 a a * mom 1 b b) else
  mom 2 a d + mom 2 b d + 2 * (mom 1 a d * mom 1 b d)

theorem left_zone (n : ℕ) (p : ℝ) : Disjoint (leftSide n p) (zone n p) :=
  disjoint_left.2 fun _ h1 h2 => absurd h1.2 (not_lt.2 h2.1)

theorem right_zone (n : ℕ) (p : ℝ) : Disjoint (rightSide n p) (zone n p) :=
  disjoint_left.2 fun _ h1 h2 => absurd h2.2 (not_lt.2 h1.1)

theorem left_right (h : Zoned n p) : Disjoint (leftSide n p) (rightSide n p) :=
  disjoint_left.2 fun x h1 h2 => by
    have a := h1.2
    have b := h2.1
    linarith [h.reach_pos]

theorem off_pinned_left (h : Zoned n p) : Off (leftSide n p) (Pinned n p : (Fin m → ℝ) → Prop) :=
  off_pinned h (left_zone n p) (.inl fun _ hx => hx.2)

theorem off_pinned_right (h : Zoned n p) :
    Off (rightSide n p) (Pinned n p : (Fin m → ℝ) → Prop) :=
  off_pinned h (right_zone n p) (.inr fun x hx => by have := hx.1; linarith [h.reach_pos])

theorem adm_two (f : ℕ → ℕ → ℝ) (h1 : Off S (noL n p : (Fin m → ℝ) → ℕ))
    (h2 : Off S (noZ n p : (Fin m → ℝ) → ℕ)) :
    Adm S fun Y : Fin m → ℝ => f (noL n p Y) (noZ n p Y) := by
  refine ⟨(measurable_of_countable (Function.uncurry f)).comp
    ((measurable_card measurableSet_Ico).prodMk (measurable_card measurable_zone)),
    fun X Y a b => by simp only [h1 X Y a b, h2 X Y a b],
    ∑ q ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), |f q.1 q.2|, fun Y => ?_⟩
  have h3 : noL n p Y ≤ m := card_le Y _
  have h4 : noZ n p Y ≤ m := card_le Y _
  exact Finset.single_le_sum (f := fun q : ℕ × ℕ => |f q.1 q.2|) (a := (noL n p Y, noZ n p Y))
    (fun q _ => abs_nonneg _) (by simp; omega)

theorem adm_left (f : ℕ → ℕ → ℝ) :
    Adm (leftSide n p) fun Y : Fin m → ℝ => f (noL n p Y) (noZ n p Y) :=
  adm_two f off_self (off_card (left_zone n p))

theorem adm_right (h : Zoned n p) (f : ℕ → ℕ → ℝ) :
    Adm (rightSide n p) fun Y : Fin m → ℝ => f (noL n p Y) (noZ n p Y) :=
  adm_two f (off_card (left_right h).symm) (off_card (right_zone n p))

/-- The mean over the places on the left. -/
def leftMom (n : ℕ) (p : ℝ) (r : ℕ) (Y : Fin m → ℝ) : ℝ :=
  mom r (noL n p Y) (sideRise n p Y (noL n p Y))

/-- The mean over the places on the right. -/
def rightMom (n : ℕ) (p : ℝ) (r : ℕ) (Y : Fin m → ℝ) : ℝ :=
  mom r (noR n p Y) (sideRise n p Y (noR n p Y))

/-- The average over the data on the left. -/
theorem avg_left (h : Zoned n p) {F : (Fin m → ℝ) → ℝ} (hF : Adm (leftSide n p) F) (r : ℕ) :
    ∫ Y, F Y * leftNo n p r Y ∂iidLaw (flatLaw n p) m =
      ∫ Y, F Y * leftMom n p r Y ∂iidLaw (flatLaw n p) m := by
  have := flatLaw_prob h
  have := h.half
  exact side_avg measurableSet_Ico ⟨0, le_rfl, by linarith⟩ (left_restricts h m)
    (measurable_pinned n m p) (off_pinned_left h) hF r

/-- The average over the data on the right. -/
theorem avg_right (h : Zoned n p) {F : (Fin m → ℝ) → ℝ} (hF : Adm (rightSide n p) F)
    (hr : r ≠ 0) : ∫ Y, F Y * rightNo n p r Y ∂iidLaw (flatLaw n p) m =
      ∫ Y, F Y * rightMom n p r Y ∂iidLaw (flatLaw n p) m := by
  have := flatLaw_prob h
  have := h.half
  refine (side_avg (S := rightSide n p) measurableSet_Ico ⟨1 / 2 + reach n p, le_rfl, by linarith⟩
    (right_restricts h m)
    (measurable_pinned n m p) (off_pinned_right h) hF r).trans ?_
  simp only [right_mom h hr]; rfl

/-- The crossings on the right do not depend on the places on the left. -/
theorem adm_rightNo (h : Zoned n p) (r : ℕ) :
    Adm (leftSide n p) (rightNo n p r : (Fin m → ℝ) → ℝ) := by
  refine ⟨measurable_sideNo measurableSet_Ico (measurable_pinned n m p) r, fun X Y a b => ?_,
    _, fun Y => sideNo_abs Y⟩
  have e : pick (Pinned n p) (side n p m) X = pick (Pinned n p) (side n p m) Y := by
    classical
    funext k; exact if_congr (iff_of_eq (off_pinned_left h X Y a b)) rfl rfl
  unfold rightNo sideNo
  rw [e]
  exact off_part (left_right h) (1 / 2 + reach n p) (1 - (1 / 2 + reach n p))
    (fun k y => upsPow (fun k c => k - c) r (pick (Pinned n p) (side n p m) Y) k y) X Y a b

/-- The mean on the left does not depend on the places on the right. -/
theorem adm_leftMom (h : Zoned n p) (r : ℕ) :
    Adm (rightSide n p) (leftMom n p r : (Fin m → ℝ) → ℝ) := by
  refine ⟨measurable_sideMom (S := leftSide n p) (s := fun _ _ => 0) measurableSet_Ico
    (measurable_pinned n m p) r, fun X Y a b => ?_, (m : ℝ) ^ r,
    fun Y => sideMom_abs (S := leftSide n p) (s := fun _ _ => 0) (e := Pinned n p) Y⟩
  have e1 : noL n p X = noL n p Y := off_card (left_right h).symm X Y a b
  have e2 : Pinned n p X = Pinned n p Y := off_pinned_right h X Y a b
  unfold leftMom sideRise
  rw [e1]
  simp only [Pinned] at e2
  simp only [e2]

theorem mom_rises (h : Zoned n p) {Y : Fin m → ℝ} (hY : Plain n p Y) :
    leftMom n p 1 Y + rightMom n p 1 Y = firstOf (side n p m) m (noL n p Y)
      (m - noL n p Y - noZ n p Y) (relief n p Y) ∧
    leftMom n p 2 Y + rightMom n p 2 Y + 2 * (leftMom n p 1 Y * rightMom n p 1 Y) =
      secondOf (side n p m) m (noL n p Y) (m - noL n p Y - noZ n p Y) (relief n p Y) := by
  simp only [leftMom, rightMom, rise_eq hY, ← cards_add h hY, firstOf, secondOf]
  constructor <;> split_ifs <;> rfl

theorem integrable_left {F : (Fin m → ℝ) → ℝ} (h : Zoned n p) (hF : Adm S F) (r : ℕ) :
    Integrable (fun Y => F Y * leftNo n p r Y) (iidLaw (flatLaw n p) m) := by
  have := flatLaw_prob h
  exact (hF.integrable (μ := iidLaw (flatLaw n p) m)).mul_bdd (c := (m : ℝ) ^ r)
    (measurable_sideNo measurableSet_Ico (measurable_pinned n m p) r).aestronglyMeasurable
    (.of_forall fun Y => sideNo_abs Y)

theorem integrable_right {F : (Fin m → ℝ) → ℝ} (h : Zoned n p) (hF : Adm S F) (r : ℕ) :
    Integrable (fun Y => F Y * rightNo n p r Y) (iidLaw (flatLaw n p) m) := by
  have := flatLaw_prob h
  exact (hF.integrable (μ := iidLaw (flatLaw n p) m)).mul_bdd (c := (m : ℝ) ^ r)
    (measurable_sideNo measurableSet_Ico (measurable_pinned n m p) r).aestronglyMeasurable
    (.of_forall fun Y => sideNo_abs Y)

theorem integrable_moms {F G : (Fin m → ℝ) → ℝ} (h : Zoned n p) (hF : Adm S F) (hG : Measurable G)
    {B : ℝ} (hB : ∀ Y, |G Y| ≤ B) : Integrable (fun Y => F Y * G Y) (iidLaw (flatLaw n p) m) := by
  have := flatLaw_prob h
  exact (hF.integrable (μ := iidLaw (flatLaw n p) m)).mul_bdd (c := B) hG.aestronglyMeasurable
    (.of_forall hB)

theorem leftMom_bdd (r : ℕ) (Y : Fin m → ℝ) : |leftMom n p r Y| ≤ (m : ℝ) ^ r :=
  sideMom_abs (S := leftSide n p) (s := fun _ _ => 0) (e := Pinned n p) Y

theorem measurable_leftMom (r : ℕ) : Measurable (leftMom n p r : (Fin m → ℝ) → ℝ) :=
  measurable_sideMom (S := leftSide n p) (s := fun _ _ => 0) measurableSet_Ico
    (measurable_pinned n m p) r

theorem rightMom_eq (h : Zoned n p) (hr : r ≠ 0) : (rightMom n p r : (Fin m → ℝ) → ℝ) =
    sideMom (rightSide n p) (fun k c => k - c) (Pinned n p) (side n p m) r :=
  funext fun Y => (right_mom h hr Y).symm

theorem rightMom_bdd (h : Zoned n p) (hr : r ≠ 0) (Y : Fin m → ℝ) :
    |rightMom n p r Y| ≤ (m : ℝ) ^ r := by rw [rightMom_eq h hr]; exact sideMom_abs Y

theorem measurable_rightMom (h : Zoned n p) (hr : r ≠ 0) :
    Measurable (rightMom n p r : (Fin m → ℝ) → ℝ) := by
  rw [rightMom_eq h hr]; exact measurable_sideMom measurableSet_Ico (measurable_pinned n m p) r

/-- **The mean of `pinNo`.** -/
theorem pin_first (h : Zoned n p) (f : ℕ → ℕ → ℝ) (m : ℕ) :
    ∫ Y : Fin m → ℝ, f (noL n p Y) (noZ n p Y) * (pinNo n p Y : ℝ) ∂iidLaw (flatLaw n p) m =
      ∫ Y, f (noL n p Y) (noZ n p Y) * firstOf (side n p m) m (noL n p Y)
        (m - noL n p Y - noZ n p Y) (relief n p Y) ∂iidLaw (flatLaw n p) m := by
  have hL := adm_left (n := n) (p := p) (m := m) f
  have hR := adm_right (m := m) h f
  calc _ = ∫ Y, (f (noL n p Y) (noZ n p Y) * leftNo n p 1 Y +
        f (noL n p Y) (noZ n p Y) * rightNo n p 1 Y) ∂iidLaw (flatLaw n p) m := by
        refine integral_congr_ae ?_
        filter_upwards [ae_plain h m] with Y hY
        rw [pinNo_sides h hY, mul_add]
    _ = ∫ Y, (f (noL n p Y) (noZ n p Y) * leftMom n p 1 Y +
        f (noL n p Y) (noZ n p Y) * rightMom n p 1 Y) ∂iidLaw (flatLaw n p) m := by
        rw [integral_add (integrable_left h hL 1) (integrable_right h hL 1), avg_left h hL,
          avg_right h hR one_ne_zero, integral_add
            (integrable_moms h hL (measurable_leftMom 1) (leftMom_bdd 1))
            (integrable_moms h hL (measurable_rightMom h one_ne_zero) (rightMom_bdd h one_ne_zero))]
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_plain h m] with Y hY
        rw [← (mom_rises h hY).1, mul_add]

/-- **The mean of the square of `pinNo`.** -/
theorem pin_second (h : Zoned n p) (f : ℕ → ℕ → ℝ) (m : ℕ) :
    ∫ Y : Fin m → ℝ, f (noL n p Y) (noZ n p Y) * (pinNo n p Y : ℝ) ^ 2 ∂iidLaw (flatLaw n p) m =
      ∫ Y, f (noL n p Y) (noZ n p Y) * secondOf (side n p m) m (noL n p Y)
        (m - noL n p Y - noZ n p Y) (relief n p Y) ∂iidLaw (flatLaw n p) m := by
  have hL := adm_left (n := n) (p := p) (m := m) f
  have hR := adm_right (m := m) h f
  have hV := hL.mul (adm_rightNo h 1)
  have hU := hR.mul (adm_leftMom h 1)
  have sL (Y : Fin m → ℝ) : leftNo n p 1 Y ^ 2 = leftNo n p 2 Y := by
    simp only [leftNo, sideNo, upsPow, pow_one]
  have sR (Y : Fin m → ℝ) : rightNo n p 1 Y ^ 2 = rightNo n p 2 Y := by
    simp only [rightNo, sideNo, upsPow, pow_one]
  have b2 := two_ne_zero (α := ℕ)
  have i1 := integrable_moms h hL (measurable_leftMom (n := n) (p := p) 2) (leftMom_bdd 2)
  have i2 := integrable_moms h hL (measurable_rightMom h b2) (rightMom_bdd h b2)
  have i3 := integrable_moms h hU (measurable_rightMom h one_ne_zero) (rightMom_bdd h one_ne_zero)
  have j1 := integrable_left h hL 2
  have j2 := integrable_right h hL 2
  have j3 := integrable_left h hV 1
  have i12 : Integrable (fun Y => f (noL n p Y) (noZ n p Y) * leftMom n p 2 Y +
    f (noL n p Y) (noZ n p Y) * rightMom n p 2 Y) (iidLaw (flatLaw n p) m) := i1.add i2
  have j12 : Integrable (fun Y => f (noL n p Y) (noZ n p Y) * leftNo n p 2 Y +
    f (noL n p Y) (noZ n p Y) * rightNo n p 2 Y) (iidLaw (flatLaw n p) m) := j1.add j2
  calc _ = ∫ Y, ((f (noL n p Y) (noZ n p Y) * leftNo n p 2 Y +
        f (noL n p Y) (noZ n p Y) * rightNo n p 2 Y) + 2 * (f (noL n p Y) (noZ n p Y) *
          rightNo n p 1 Y * leftNo n p 1 Y)) ∂iidLaw (flatLaw n p) m := by
        refine integral_congr_ae ?_
        filter_upwards [ae_plain h m] with Y hY
        rw [pinNo_sides h hY, ← sL, ← sR]; ring
    _ = ∫ Y, ((f (noL n p Y) (noZ n p Y) * leftMom n p 2 Y +
        f (noL n p Y) (noZ n p Y) * rightMom n p 2 Y) + 2 * (f (noL n p Y) (noZ n p Y) *
          leftMom n p 1 Y * rightMom n p 1 Y)) ∂iidLaw (flatLaw n p) m := by
        rw [integral_add j12 (j3.const_mul 2), integral_add j1 j2, integral_const_mul,
          avg_left h hL, avg_right h hR b2, avg_left h hV,
          integral_add i12 (i3.const_mul 2), integral_add i1 i2, integral_const_mul,
          ← avg_right h hU one_ne_zero]
        congr 3; funext Y; ring
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_plain h m] with Y hY
        rw [← (mom_rises h hY).2]; ring

end TwoNormal
