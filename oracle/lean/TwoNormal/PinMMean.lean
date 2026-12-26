module

public import TwoNormal.PinMSum
import Mathlib.Tactic

/-!
# The mean number of crossings on one side

The data on one side of the zone are a uniform sample, whatever the rest of the data. So in means
one may replace the number of crossings on this side by its mean (`side_avg`), also if the line
depends on the data on the other side and in the zone.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open CantorBins
open OracleCount (iidLaw inside sub mem_inside slice slice_meas sub_meas)
open TameBins.FlatPiece (uniformLaw ups line ups_le Restricts)
open FreeCuts (below)

variable {n m k r : ℕ} {p : ℝ} {S : Set ℝ} {u w d : ℝ}

/-- The function does not change if the observations in `S` are moved within `S`. -/
def Off (S : Set ℝ) {α : Type*} (F : (Fin m → ℝ) → α) : Prop := ∀ X Y : Fin m → ℝ,
  inside X S = inside Y S → (∀ i ∉ inside X S, X i = Y i) → F X = F Y

/-- Bounded, measurable, and independent of the places in `S`. -/
structure Adm (S : Set ℝ) (F : (Fin m → ℝ) → ℝ) : Prop where
  meas : Measurable F
  off : Off S F
  bdd : ∃ B, ∀ Y, |F Y| ≤ B

theorem Adm.mul {F G : (Fin m → ℝ) → ℝ} (hF : Adm S F) (hG : Adm S G) :
    Adm S fun Y => F Y * G Y := by
  obtain ⟨B, hB⟩ := hF.bdd
  obtain ⟨B', hB'⟩ := hG.bdd
  exact ⟨hF.meas.mul hG.meas, fun X Y h h' => by simp only [hF.off X Y h h', hG.off X Y h h'],
    B * B', fun Y => by
      rw [abs_mul]; exact mul_le_mul (hB Y) (hB' Y) (abs_nonneg _) ((abs_nonneg _).trans (hB Y))⟩

/-- A statistic of the data in `S` is measurable. -/
theorem measurable_part (hS : MeasurableSet S) (u w : ℝ) {G : ∀ k : ℕ, (Fin k → ℝ) → ℝ}
    (hG : ∀ k, Measurable (G k)) :
    Measurable fun Y : Fin m → ℝ => G (inside Y S).card (sub u w (inside Y S) Y) := by
  classical
  have e : (fun Y : Fin m → ℝ => G (inside Y S).card (sub u w (inside Y S) Y)) =
      fun Y => ∑ A, (slice S A).indicator (fun Y => G A.card (sub u w A Y)) Y := by
    funext Y
    rw [Finset.sum_eq_single (inside Y S)]
    · rw [indicator_of_mem (show Y ∈ slice S (inside Y S) from rfl)]
    · intro A _ hA
      rw [indicator_of_notMem fun h : inside Y S = A => hA h.symm]
    · simp
  rw [e]
  exact Finset.measurable_sum _ fun A _ =>
    ((hG _).comp (sub_meas u w A)).indicator (slice_meas hS A)

/-! ### One side -/

open Classical in
/-- The end of the line: `k` or `d`. -/
def pick (e : (Fin m → ℝ) → Prop) (d : ℝ) (Y : Fin m → ℝ) (k : ℕ) : ℝ := if e Y then k else d

/-- A power of the number of crossings of a line from `s k c` to `s k c + c`. -/
def upsPow (s : ℕ → ℝ → ℝ) (r : ℕ) (c : ℕ → ℝ) (k : ℕ) (y : Fin k → ℝ) : ℝ :=
  (ups (line (s k (c k)) (c k)) y (Ioc 0 1) : ℝ) ^ r

/-- The crossings on one side. `s` gives the start of the line. -/
def sideNo (S : Set ℝ) (u w : ℝ) (s : ℕ → ℝ → ℝ) (e : (Fin m → ℝ) → Prop) (d : ℝ) (r : ℕ)
    (Y : Fin m → ℝ) : ℝ :=
  upsPow s r (pick e d Y) (inside Y S).card (sub u w (inside Y S) Y)

/-- Their mean for the given number of observations. -/
def sideMom (S : Set ℝ) (s : ℕ → ℝ → ℝ) (e : (Fin m → ℝ) → Prop) (d : ℝ) (r : ℕ)
    (Y : Fin m → ℝ) : ℝ :=
  ∫ y, upsPow s r (pick e d Y) (inside Y S).card y ∂iidLaw uniformLaw (inside Y S).card

theorem card_le (Y : Fin m → ℝ) (S : Set ℝ) : (inside Y S).card ≤ m := by
  simpa using (inside Y S).card_le_univ

variable {s : ℕ → ℝ → ℝ} {e : (Fin m → ℝ) → Prop}

theorem measurable_upsPow (s : ℕ → ℝ → ℝ) (r : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    Measurable (upsPow s r c k) := measurable_ups_pow r k _ _

theorem upsPow_abs (c : ℕ → ℝ) (hk : k ≤ m) (y : Fin k → ℝ) :
    |upsPow s r c k y| ≤ (m : ℝ) ^ r := by
  rw [upsPow, abs_of_nonneg (by positivity)]
  gcongr
  exact (ups_le _ _ _).trans hk

theorem mean_abs (c : ℕ → ℝ) (hk : k ≤ m) :
    |∫ y, upsPow s r c k y ∂iidLaw uniformLaw k| ≤ (m : ℝ) ^ r := by
  have h : ∀ y, ‖upsPow s r c k y‖ ≤ (m : ℝ) ^ r := fun y => upsPow_abs c hk y
  refine (norm_integral_le_of_norm_le_const (.of_forall h)).trans_eq ?_
  rw [probReal_univ, mul_one]

theorem pick_cases (e : (Fin m → ℝ) → Prop) (d : ℝ) (Y : Fin m → ℝ) (H : (ℕ → ℝ) → ℝ) :
    H (pick e d Y) = {Y | e Y}.indicator (fun _ => 1) Y * H (fun k => k) +
      {Y | e Y}ᶜ.indicator (fun _ => 1) Y * H (fun _ => d) := by
  by_cases h : e Y
  · have : pick e d Y = fun k : ℕ => (k : ℝ) := by funext k; simp [pick, h]
    simp [this, h]
  · have : pick e d Y = fun _ => d := by funext k; simp [pick, h]
    simp [this, h]

theorem measurable_sideNo (hS : MeasurableSet S) (he : MeasurableSet {Y | e Y}) (r : ℕ) :
    Measurable (sideNo S u w s e d r) := by
  unfold sideNo
  simp only [fun Y => pick_cases e d Y fun c => upsPow s r c (inside Y S).card
    (sub u w (inside Y S) Y)]
  exact ((measurable_const.indicator he).mul (measurable_part hS u w fun k =>
    measurable_upsPow s r _ k)).add ((measurable_const.indicator he.compl).mul
      (measurable_part hS u w fun k => measurable_upsPow s r _ k))

theorem measurable_sideMom (hS : MeasurableSet S) (he : MeasurableSet {Y | e Y}) (r : ℕ) :
    Measurable (sideMom S s e d r) := by
  unfold sideMom
  simp only [fun Y => pick_cases e d Y fun c => ∫ y, upsPow s r c (inside Y S).card y
    ∂iidLaw uniformLaw (inside Y S).card]
  have h (φ : ℕ → ℝ) : Measurable fun Y : Fin m → ℝ => φ (inside Y S).card :=
    (measurable_of_countable φ).comp (measurable_card hS)
  exact ((measurable_const.indicator he).mul (h fun k => ∫ y, upsPow s r _ k y
    ∂iidLaw uniformLaw k)).add ((measurable_const.indicator he.compl).mul
      (h fun k => ∫ y, upsPow s r _ k y ∂iidLaw uniformLaw k))

theorem sideNo_abs (Y : Fin m → ℝ) : |sideNo S u w s e d r Y| ≤ (m : ℝ) ^ r :=
  upsPow_abs _ (card_le _ _) _

theorem sideMom_abs (Y : Fin m → ℝ) : |sideMom S s e d r Y| ≤ (m : ℝ) ^ r :=
  mean_abs _ (card_le _ _)

theorem Adm.integrable {μ : Measure (Fin m → ℝ)} [IsFiniteMeasure μ] {F : (Fin m → ℝ) → ℝ}
    (hF : Adm S F) : Integrable F μ := by
  obtain ⟨B, hB⟩ := hF.bdd
  exact .of_bound hF.meas.aestronglyMeasurable B (.of_forall hB)

/-- An event as a factor. -/
theorem adm_event {A : Set (Fin m → ℝ)} (hA : MeasurableSet A) (h : Off S fun Y => Y ∈ A) :
    Adm S (A.indicator fun _ => 1) := by
  classical
  refine ⟨measurable_const.indicator hA, fun X Y h1 h2 => ?_, 1, fun Y => ?_⟩
  · simp only [indicator, h X Y h1 h2]
  · by_cases hY : Y ∈ A <;> simp [hY]

/-- **The average over the places on one side.** -/
theorem side_avg {μ : Measure ℝ} [IsProbabilityMeasure μ] (hS : MeasurableSet S)
    (hne : S.Nonempty) (hR : Restricts m μ uniformLaw S u w) (he : MeasurableSet {Y | e Y})
    (heo : Off S e) {F : (Fin m → ℝ) → ℝ} (hF : Adm S F) (r : ℕ) :
    ∫ Y, F Y * sideNo S u w s e d r Y ∂iidLaw μ m =
      ∫ Y, F Y * sideMom S s e d r Y ∂iidLaw μ m := by
  have a1 := hF.mul (adm_event he heo)
  have a2 := hF.mul (adm_event he.compl fun X Y h h' => by
    simp only [mem_compl_iff, mem_ofPred_eq, heo X Y h h'])
  -- one line at a time
  have key {F : (Fin m → ℝ) → ℝ} (hF : Adm S F) (c : ℕ → ℝ) :
      Integrable (fun Y => F Y * upsPow s r c (inside Y S).card (sub u w (inside Y S) Y))
        (iidLaw μ m) ∧ Integrable (fun Y => F Y * ∫ y, upsPow s r c (inside Y S).card y
          ∂iidLaw uniformLaw (inside Y S).card) (iidLaw μ m) ∧
      ∫ Y, F Y * upsPow s r c (inside Y S).card (sub u w (inside Y S) Y) ∂iidLaw μ m =
        ∫ Y, F Y * ∫ y, upsPow s r c (inside Y S).card y ∂iidLaw uniformLaw (inside Y S).card
          ∂iidLaw μ m := by
    obtain ⟨B, hB⟩ := hF.bdd
    refine ⟨(hF.integrable (μ := iidLaw μ m)).mul_bdd (c := (m : ℝ) ^ r)
      (measurable_part hS u w fun k => measurable_upsPow s r c k).aestronglyMeasurable
      (.of_forall fun Y => upsPow_abs c (card_le Y S) _),
      (hF.integrable (μ := iidLaw μ m)).mul_bdd (c := (m : ℝ) ^ r)
      ((measurable_of_countable fun k => ∫ y, upsPow s r c k y ∂iidLaw uniformLaw k).comp
        (measurable_card hS)).aestronglyMeasurable
      (.of_forall fun Y => mean_abs c (card_le Y S)), ?_⟩
    exact split_real hS hne hR hF.meas hF.off hB (measurable_upsPow s r c)
      fun k hk y => upsPow_abs c hk y
  obtain ⟨b1, b2, b3⟩ := key a1 fun k => k
  obtain ⟨c1, c2, c3⟩ := key a2 fun _ => d
  unfold sideNo sideMom
  simp only [fun Y => pick_cases e d Y fun c => upsPow s r c (inside Y S).card
    (sub u w (inside Y S) Y), fun Y => pick_cases e d Y fun c => ∫ y, upsPow s r c
      (inside Y S).card y ∂iidLaw uniformLaw (inside Y S).card, mul_add, ← mul_assoc]
  rw [integral_add b1 c1, integral_add b2 c2, b3, c3]

end TwoNormal
