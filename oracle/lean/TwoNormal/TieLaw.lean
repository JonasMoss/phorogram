module

public import TwoNormal.TieRelief
public import TwoNormal.TieBin
import Mathlib.Tactic

/-!
# The data left of the zone and the data in the zone

`zone_law`: the number `K` of observations in the zone is binomial. Given `K = k`, the number to the
left is an independent binomial number with chance 1/2, and `relief` has a law that depends only on
`n` and `k`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open OracleCount (iidLaw inside sub mem_inside)
open TameBins.FlatPiece (Restricts)
open FreeCuts (below)

variable {n m : ℕ} {p : ℝ}

/-- `card_law` in the notation of `binMean`. -/
theorem card_mean {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ} (hS : MeasurableSet S)
    (φ : ℕ → ℝ) (m : ℕ) :
    ∫ X, φ (inside X S).card ∂iidLaw μ m = binMean (μ.real S) m φ := by
  rw [card_law hS, binMean_sum]; rfl

theorem measurable_card {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable fun Y : Fin m → ℝ => (inside Y S).card := by
  classical
  simp only [inside, Finset.card_filter]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite ((measurable_pi_apply i) hS)
    measurable_const measurable_const

/-- A set of positive probability restricts to its conditional law. -/
theorem cond_restricts {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ} (hS : MeasurableSet S)
    (h0 : μ S ≠ 0) (m : ℕ) : Restricts m μ (cond μ S) S 0 1 := by
  have := cond_isProbabilityMeasure h0
  refine restricts_of (fun t _ => ?_) m
  have e : (fun x : ℝ => (x - 0) / 1) ⁻¹' t = t := by simp
  rw [e, cond_apply hS, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

theorem sub_id (A : Finset (Fin m)) (Y : Fin m → ℝ) (j) :
    sub 0 1 A Y j = Y (A.orderEmbOfFin rfl j) := by simp [sub]

/-- The observations in `T` are those in `T` of the observations in a larger set `S`. -/
theorem card_sub {S T : Set ℝ} (h : T ⊆ S) (Y : Fin m → ℝ) :
    (inside (sub 0 1 (inside Y S) Y) T).card = (inside Y T).card := by
  classical
  rw [← Finset.card_map ((inside Y S).orderEmbOfFin rfl).toEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_map, mem_inside, sub_id]
  constructor
  · rintro ⟨j, h1, rfl⟩; exact h1
  · intro h1
    have h2 : i ∈ range ((inside Y S).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact mem_inside.2 (h h1)
    obtain ⟨j, rfl⟩ := h2
    exact ⟨j, h1, rfl⟩

/-- **The numbers in two disjoint sets.** The first has half of the probability off the second. -/
theorem two_cards {μ : Measure ℝ} [IsProbabilityMeasure μ] {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hd : T ⊆ Sᶜ) (h1 : μ.real S < 1) (hh : μ.real T = (1 - μ.real S) / 2)
    (f : ℕ → ℕ → ℝ) (m : ℕ) : ∫ X, f (inside X T).card (inside X S).card ∂iidLaw μ m =
      binMean (μ.real S) m fun k => binMean (1 / 2) (m - k) fun a => f a k := by
  classical
  have hc : μ.real Sᶜ = 1 - μ.real S := by rw [measureReal_compl hS]; simp
  have h0 : μ Sᶜ ≠ 0 := fun h => by
    rw [measureReal_def, h, ENNReal.toReal_zero] at hc; linarith
  have := cond_isProbabilityMeasure h0
  have hle (k : ℕ) (y : Fin k → ℝ) (U : Set ℝ) : (inside y U).card ≤ k := by
    simpa using (inside y U).card_le_univ
  have hcard (X : Fin m → ℝ) : (inside X S).card = m - (inside X Sᶜ).card := by
    have e : inside X Sᶜ = (inside X S)ᶜ := by ext i; simp [mem_inside]
    rw [e, Finset.card_compl, Fintype.card_fin, Nat.sub_sub_self (hle _ _ _)]
  obtain ⟨B, hB⟩ : ∃ B, ∀ a ≤ m, ∀ k ≤ m, |f a k| ≤ B := by
    refine ⟨∑ a ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), |f a k|, fun a ha k hk => ?_⟩
    have h2 := Finset.single_le_sum (f := fun k => |f a k|) (fun k _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    exact h2.trans (Finset.single_le_sum (f := fun a => ∑ k ∈ Finset.range (m + 1), |f a k|)
      (fun a _ => Finset.sum_nonneg fun k _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ha)))
  have h2 := split_real (μ := μ) hS.compl (nonempty_of_measure_ne_zero h0)
    (cond_restricts hS.compl h0 m) (F := fun _ => 1) measurable_const (fun _ _ _ _ => rfl) (B := 1)
    (by simp) (G := fun k y => f (inside y T).card (m - k))
    (fun k => (measurable_of_countable fun a : ℕ => f a (m - k)).comp (measurable_card hT))
    (B' := B) (fun k hk y => hB _ ((hle _ _ _).trans hk) _ (Nat.sub_le _ _))
  simp only [one_mul, card_sub hd, ← hcard] at h2
  have hq : (cond μ Sᶜ).real T = 1 / 2 := by
    rw [measureReal_def, cond_apply hS.compl, inter_eq_right.2 hd, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hc, hh]
    have : 1 - μ.real S ≠ 0 := by linarith
    field_simp
  rw [h2, ← card_mean hS]
  refine integral_congr_ae (.of_forall fun X => ?_)
  have e : (inside X Sᶜ).card = m - (inside X S).card := by
    have := hcard X
    have := hle _ X Sᶜ
    omega
  simp only
  rw [card_mean hT (fun a => f a (inside X S).card), hq, e]

theorem zone_real (h : Zoned n p) : (flatLaw n p).real (zone n p) = 2 * reach n p := by
  rw [measureReal_def, flat_zone_mass h, ENNReal.toReal_ofReal (by linarith [h.reach_pos])]

/-- The places left of the zone. -/
def leftSide (n : ℕ) (p : ℝ) : Set ℝ := Ico 0 (1 / 2 - reach n p)

theorem left_real (h : Zoned n p) : (flatLaw n p).real (leftSide n p) = 1 / 2 - reach n p := by
  have h1 := h.half
  have h2 := h.reach_pos
  rw [measureReal_def, leftSide, flat_off h measurableSet_Ico (Ico_subset_Ico_right (by linarith))
    fun t ht => .inl ht.2, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
  ring

theorem below_left (h : Zoned n p) (m : ℕ) : ∀ᵐ Y ∂iidLaw (flatLaw n p) m,
    below Y (1 / 2 - reach n p) = (inside Y (leftSide n p)).card := by
  have := flatLaw_prob h
  have h1 : ∀ᵐ Y ∂iidLaw (flatLaw n p) m, ∀ i, Y i ∈ Ico (0 : ℝ) 1 :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin m => flatLaw n p) i).quasiMeasurePreserving.ae
      (flat_ae n p)
  filter_upwards [h1] with Y hY
  rw [below]; congr 1; ext i
  simp [mem_inside, leftSide, (hY i).1]

/-- The integral of a binomial mean. -/
theorem integral_binMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (q : ℝ) (m : ℕ)
    {f : ℕ → Ω → ℝ} (hf : ∀ a, Integrable (f a) P) :
    ∫ z, binMean q m (fun a => f a z) ∂P = binMean q m fun a => ∫ z, f a z ∂P := by
  simp only [binMean_sum, smul_eq_mul]
  rw [integral_finsetSum _ fun a _ => (hf a).const_mul _]
  simp only [integral_const_mul]

/-- **The joint law** of the number left of the zone, the number in the zone, and `relief`. -/
theorem zone_law (h : Zoned n p) {Ψ : ℕ → ℕ → ℝ → ℝ} (hΨ : ∀ a k, Measurable (Ψ a k)) {B : ℝ}
    (hB : ∀ a k x, |Ψ a k x| ≤ B) (m : ℕ) :
    ∫ Y, Ψ (below Y (1 / 2 - reach n p)) (inside Y (zone n p)).card (relief n p Y)
      ∂iidLaw (flatLaw n p) m = binMean (2 * reach n p) m fun k => ∫ z, binMean (1 / 2) (m - k)
        (fun a => Ψ a k (relief n 1 z)) ∂iidLaw (zoneLaw n) k := by
  classical
  have := flatLaw_prob h
  have := zoneLaw_prob h
  have h1 := h.reach_pos
  have h2 := h.half
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 0)
  have hd : leftSide n p ⊆ (zone n p)ᶜ := fun x hx hz => hx.2.not_ge hz.1
  have hL : MeasurableSet (leftSide n p) := measurableSet_Ico
  have iz (a k j : ℕ) : Integrable (fun z : Fin j → ℝ => Ψ a k (relief n 1 z))
      (iidLaw (zoneLaw n) j) :=
    Integrable.of_bound ((hΨ a k).comp (measurable_relief n 1)).aestronglyMeasurable B
      (.of_forall fun z => hB _ _ _)
  let S := zone n p
  let N (Y : Fin m → ℝ) : ℕ := (inside Y (leftSide n p)).card
  let ind (a : ℕ) (Y : Fin m → ℝ) : ℝ := if N Y = a then 1 else 0
  have hN : ∀ Y, N Y ∈ Finset.range (m + 1) := fun Y => Finset.mem_range.2 (Nat.lt_succ_of_le
    (by simpa using (inside Y (leftSide n p)).card_le_univ))
  have mind (a : ℕ) : Measurable (ind a) := Measurable.ite
    (measurable_card hL (measurableSet_singleton a)) measurable_const measurable_const
  have bind (a : ℕ) (Y) : |ind a Y| ≤ 1 := by simp only [ind]; split_ifs <;> simp
  let G (a k : ℕ) (z : Fin k → ℝ) : ℝ := Ψ a k (relief n 1 z)
  have mG (a k : ℕ) : Measurable (G a k) := (hΨ a k).comp (measurable_relief n 1)
  -- one value of the number on the left at a time
  have s1 (a : ℕ) : ∫ Y, ind a Y * G a (inside Y S).card (sub (foot p) (1 / p) (inside Y S) Y)
      ∂iidLaw (flatLaw n p) m = ∫ Y, ind a Y * (∫ z, G a (inside Y S).card z
        ∂iidLaw (zoneLaw n) (inside Y S).card) ∂iidLaw (flatLaw n p) m := by
    refine split_real measurable_zone ⟨1 / 2, by constructor <;> linarith⟩ (zone_restricts h m)
      (mind a) (fun X Y e1 e2 => ?_) (B := 1) (bind a) (mG a) (B' := B) (fun k _ z => hB _ _ _)
    have e : inside X (leftSide n p) = inside Y (leftSide n p) := by
      ext i
      by_cases hi : i ∈ inside X (zone n p)
      · have hi' := e1 ▸ hi
        rw [mem_inside] at hi hi'
        simp only [mem_inside]
        exact ⟨fun hx => (hd hx hi).elim, fun hx => (hd hx hi').elim⟩
      · simp only [mem_inside, e2 i hi]
    simp only [ind, N, e]
  have sum (H : ℕ → (Fin m → ℝ) → ℝ) (Y) : H (N Y) Y = ∑ a ∈ Finset.range (m + 1),
      ind a Y * H a Y := by
    rw [Finset.sum_eq_single_of_mem (N Y) (hN Y) fun a _ ha => by simp [ind, ha.symm]]
    simp [ind]
  have card_m : Measurable fun Y : Fin m → ℝ => (inside Y S).card := measurable_card measurable_zone
  have i1 (a : ℕ) : Integrable (fun Y => ind a Y *
      G a (inside Y S).card (sub (foot p) (1 / p) (inside Y S) Y)) (iidLaw (flatLaw n p) m) := by
    refine Integrable.of_bound (C := B) (Measurable.aestronglyMeasurable ?_) (.of_forall fun Y => ?_)
    · have e : (fun Y => ind a Y * G a (inside Y S).card (sub (foot p) (1 / p) (inside Y S) Y)) =
          fun Y => ind a Y * Function.uncurry (Ψ a) ((inside Y S).card, relief n p Y) := by
        funext Y; simp only [G, Function.uncurry, relief_zone h Y]; rfl
      rw [e]
      have hu : Measurable (Function.uncurry (Ψ a)) :=
        measurable_from_prod_countable_right fun k => hΨ a k
      exact (mind a).mul (hu.comp (card_m.prodMk (measurable_relief n p)))
    · rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (bind a Y) (hB _ _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have i2 (a : ℕ) : Integrable (fun Y => ind a Y * (∫ z, G a (inside Y S).card z
      ∂iidLaw (zoneLaw n) (inside Y S).card)) (iidLaw (flatLaw n p) m) := by
    refine Integrable.of_bound (C := B) ((mind a).mul ((measurable_of_countable fun k : ℕ =>
      ∫ z, G a k z ∂iidLaw (zoneLaw n) k).comp card_m)).aestronglyMeasurable
      (.of_forall fun Y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (bind a Y) ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
    have h3 := norm_integral_le_of_norm_le_const (μ := iidLaw (zoneLaw n) (inside Y S).card)
      (f := G a (inside Y S).card) (C := B) (.of_forall fun z => hB _ _ _)
    rwa [probReal_univ, mul_one] at h3
  calc _ = ∫ Y, ∑ a ∈ Finset.range (m + 1), ind a Y *
          G a (inside Y S).card (sub (foot p) (1 / p) (inside Y S) Y) ∂iidLaw (flatLaw n p) m := by
        refine integral_congr_ae ?_
        filter_upwards [below_left h m] with Y hY
        rw [hY, ← sum fun a Y => G a (inside Y S).card (sub (foot p) (1 / p) (inside Y S) Y),
          relief_zone h Y]
    _ = ∫ Y, ∑ a ∈ Finset.range (m + 1), ind a Y * (∫ z, G a (inside Y S).card z
          ∂iidLaw (zoneLaw n) (inside Y S).card) ∂iidLaw (flatLaw n p) m := by
        rw [integral_finsetSum _ fun a _ => i1 a, integral_finsetSum _ fun a _ => i2 a]
        exact Finset.sum_congr rfl fun a _ => s1 a
    _ = ∫ Y, (fun a k => ∫ z, G a k z ∂iidLaw (zoneLaw n) k) (inside Y (leftSide n p)).card
          (inside Y S).card ∂iidLaw (flatLaw n p) m := by
        refine integral_congr_ae (.of_forall fun Y => ?_)
        exact (sum (fun a Y => ∫ z, G a (inside Y S).card z
          ∂iidLaw (zoneLaw n) (inside Y S).card) Y).symm
    _ = _ := by
        have h3 := two_cards (μ := flatLaw n p) measurable_zone hL hd
          (by rw [zone_real h]; linarith) (by rw [zone_real h, left_real h]; ring)
          (fun a k => ∫ z, G a k z ∂iidLaw (zoneLaw n) k) m
        rw [zone_real h] at h3
        refine h3.trans ?_
        congr 1; funext k
        exact (integral_binMean _ _ fun a => iz a k k).symm

end TwoNormal
