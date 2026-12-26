module

public import TwoNormal.Interface
public import TameBins.FlatErr
public import TameBins.FlatEdge
public import TameBins.FlatDev
import Mathlib.Tactic

/-!
# Likely events, for all densities at once

`Likely h J ε P`: for large `n` the statement `P` holds for the samples from the density with bumps,
up to an event of probability `ε`. The count errors are at most `Q √n` (`err_all`), and close to a
place they are a small multiple of `√n` (`err_near`). Here the constants do not depend on the
density. `edge_near`: best cores have a knot near each end of a flat interval of `h`, also for all
densities close to `h`, and for a domain with a hole.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Lines
open TameBins TameBins.FlatPiece
open FreeCuts (Knot below)
open Gap (IsBest knots)
open Profile.Tails.Cut (dist dev pop dev_sup)

variable {h f : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {D D' : Set ℝ} {x : ℝ}

/-! ## Likely events -/

/-- The statement holds for large `n`, up to an event of probability `ε`. -/
def Likely (h : ℝ → ℝ) (J : Fin K → Set ℝ) (ε : ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧
    (samples (bumped h J n) n).real S ≤ ε ∧ ∀ X ∉ S, P n X

theorem Likely.and {ε ε' : ℝ} {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (h1 : Likely h J ε P)
    (h2 : Likely h J ε' Q) : Likely h J (ε + ε') fun n X => P n X ∧ Q n X := by
  filter_upwards [h1, h2] with n ⟨S, m1, a1, b1⟩ ⟨T, m2, a2, b2⟩
  exact ⟨S ∪ T, m1.union m2, (measureReal_union_le _ _).trans (add_le_add a1 a2),
    fun X hX => ⟨b1 X fun h => hX (.inl h), b2 X fun h => hX (.inr h)⟩⟩

theorem Likely.mono {ε ε' : ℝ} {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (h1 : Likely h J ε P)
    (hε : ε ≤ ε') (h2 : ∀ᶠ n : ℕ in atTop, ∀ X, P n X → Q n X) : Likely h J ε' Q := by
  filter_upwards [h1, h2] with n ⟨S, m1, a1, b1⟩ h2
  exact ⟨S, m1, a1.trans hε, fun X hX => h2 X (b1 X hX)⟩

/-- Finitely many statements. -/
theorem Likely.all {ε : ℝ} (hε : 0 ≤ ε) {P : Fin K → ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (h1 : ∀ k, Likely h J (ε / (K + 1)) (P k)) : Likely h J ε fun n X => ∀ k, P k n X := by
  filter_upwards [eventually_all.2 h1] with n hn
  choose S m a b using hn
  refine ⟨⋃ k, S k, .iUnion m, ?_, fun X hX k => b k X fun h => hX (mem_iUnion.2 ⟨k, h⟩)⟩
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
    a k).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- What holds almost surely off a set `B` holds off a measurable set of the same probability. -/
theorem exists_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {B : Set Ω}
    {ε : ℝ} (hB : μ.real B ≤ ε) {P : Ω → Prop} (h : ∀ᵐ x ∂μ, x ∉ B → P x) :
    ∃ S, MeasurableSet S ∧ μ.real S ≤ ε ∧ ∀ x ∉ S, P x := by
  refine ⟨toMeasurable μ {x | ¬ P x}, measurableSet_toMeasurable _ _, ?_, fun x hx => ?_⟩
  · rw [measureReal_def, measure_toMeasurable]
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans hB
    filter_upwards [h] with x hx (hP : ¬ P x)
    by_contra h1
    exact hP (hx h1)
  · by_contra h1
    exact hx (subset_toMeasurable _ _ h1)

/-! ## Count errors -/

/-- **All count errors** are at most `Q √n`. -/
theorem err_all {ε : ℝ} (hε : 0 < ε) : ∃ Q : ℝ, 1 ≤ Q ∧ ∀ (f : ℝ → ℝ) (D : Set ℝ), Density f →
    ∀ n : ℕ, 2 ≤ n → ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧ (samples f n).real S ≤ ε ∧
      ∀ X ∉ S, ∀ z ∈ knots D X, ∀ z' ∈ knots D X, z.1 < z'.1 → |dv f n z z'| ≤ Q * √n := by
  obtain ⟨C, hC, H⟩ := err_moment
  have hQ : 1 ≤ 1 + C / ε := le_add_of_nonneg_right (by positivity)
  refine ⟨2 + C / ε, by linarith, fun f D hf n hn => ?_⟩
  have := hf.prob_samples n
  obtain ⟨q, -, q2, q3, q4, q5⟩ := H f D hf n hn
  have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ n))
  refine exists_event (B := {X | 1 + C / ε ≤ q X}) ?_ ?_
  · have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => pow_nonneg (q2 X) 32) q3
      ((1 + C / ε) ^ 32)
    have h2 : (samples f n).real {X | 1 + C / ε ≤ q X} ≤
        (samples f n).real {X | (1 + C / ε) ^ 32 ≤ q X ^ 32} :=
      measureReal_mono fun X (hX : 1 + C / ε ≤ q X) =>
        (pow_le_pow_left₀ (by linarith) hX 32 : (1 + C / ε) ^ 32 ≤ q X ^ 32)
    have h3 : 1 + C / ε ≤ (1 + C / ε) ^ 32 := le_self_pow₀ hQ (by norm_num)
    have h4 : C ≤ (1 + C / ε) * ε := by rw [add_mul, div_mul_cancel₀ _ hε.ne']; linarith
    refine le_of_mul_le_mul_left (a := 1 + C / ε) ?_ (by linarith)
    calc _ ≤ (1 + C / ε) ^ 32 * (samples f n).real {X | (1 + C / ε) ^ 32 ≤ q X ^ 32} := by gcongr
      _ ≤ _ := (h1.trans q4).trans h4
  · filter_upwards [q5] with X hX hB z hz z' hz' hzz
    have h1 : q X < 1 + C / ε := not_le.1 hB
    have h2 := mul_le_mul_of_nonneg_left h1.le (by linarith : 0 ≤ √(n : ℝ))
    linarith [hX z hz z' hz' hzz]

/-- **The errors close to a place** are small, uniformly for the densities below 2. -/
theorem err_near {ω ρ₀ ε : ℝ} (hω : 0 < ω) (hρ₀ : 0 < ρ₀) (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
    ∀ (f : ℝ → ℝ) (D : Set ℝ) (x : ℝ), Density f → (∀ y, f y ≤ 2) → ∀ n : ℕ, 0 < n →
      ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧ (samples f n).real S ≤ ε ∧
        ∀ X ∉ S, Err f n D X (x - ρ) (x + ρ) (ω * √n + 1) := by
  obtain ⟨A, hA, H⟩ := dev_sup
  let b := ε * (ω / 2) ^ 2 / A
  have hb : 0 < b := by positivity
  refine ⟨min ρ₀ (b / 2), by positivity, min_le_left _ _, fun f D x hf h2 n hn => ?_⟩
  have := hf.prob_samples n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  refine exists_event
    (B := {X | ¬ ∀ s, pop f n x s ≤ b * n → dev f X x s ^ 2 ≤ (ω / 2) ^ 2 * n}) ?_ ?_
  · refine ENNReal.toReal_le_of_le_ofReal hε.le
      ((H f hf n x (b * n) ((ω / 2) ^ 2 * n) (by positivity) (by positivity)).trans_eq ?_)
    congr 1
    simp only [b]; field_simp
  filter_upwards [samples_inj hf n] with X hX hB z hz z' hz' h1 h2' h3
  have hgood : ∀ s, pop f n x s ≤ b * n → dev f X x s ^ 2 ≤ (ω / 2) ^ 2 * n := not_not.1 hB
  have near {s : ℝ} (s1 : x - min ρ₀ (b / 2) ≤ s) (s2 : s ≤ x + min ρ₀ (b / 2)) :
      |dev f X x s| ≤ ω / 2 * √n := by
    have hm : min ρ₀ (b / 2) ≤ b / 2 := min_le_right _ _
    refine abs_le_of_sq_le_sq ((hgood s ?_).trans_eq ?_) (by positivity)
    · have h4 : |dist f s - dist f x| ≤ b := by
        rw [dist_diff hf]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := s) (f := f)
          (C := 2) fun y _ => by rw [Real.norm_of_nonneg (hf.nonneg y)]; exact h2 y
        rw [Real.norm_eq_abs] at this
        have h5 : |s - x| ≤ b / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      unfold pop; rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h4 hn'.le
    · rw [mul_pow, hs]
  refine dv_le hX hz hz' ?_
  have e : (below X z'.1 : ℝ) - below X z.1 - n * ∫ t in z.1..z'.1, f t =
      dev f X x z'.1 - dev f X x z.1 := by rw [← dist_diff hf]; unfold dev; ring
  rw [e]
  have k1 := near h1 (h2'.le.trans h3)
  have k2 := near (h1.trans h2'.le) h3
  have := abs_sub (dev f X x z'.1) (dev f X x z.1)
  linarith

/-! ## A knot near the ends -/

/-- **There is a knot close to an end of a flat interval**, for all densities close to `h` and all
domains that agree with `D` close to this end. -/
theorem edge_near (hh : Integrable h) (hE : Edge h D x) (hB : BddBelow D) (hB' : BddAbove D)
    {δ : ℝ} (hδ : 0 < δ) : ∃ κ : ℝ, 0 < κ ∧ ∀ f, Integrable f → (∀ y, |f y - h y| ≤ κ) →
      ∀ D' ⊆ D, D ∩ Icc (x - δ) (x + δ) ⊆ D' →
        ∀ (n : ℕ) (X : Fin n → ℝ) (S : ℝ) (s : List Knot), 0 < n → 0 ≤ S →
          (∀ z ∈ knots D' X, ∀ z' ∈ knots D' X, z.1 < z'.1 → |dv f n z z'| ≤ S) → S < κ * n →
            IsBest f D' X s → Padded D' s → ∃ p ∈ s, |p.1 - x| ≤ δ := by
  have hx : x ∈ Icc (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  rcases hE with hE | hE | hE
  · refine ⟨1, one_pos, fun f _ _ D' hD hD' n X S s _ _ _ _ hs hP => ?_⟩
    obtain ⟨p, hp, hpx⟩ := hP.low (hB.mono hD) x (hD' ⟨hE.1, hx⟩)
    have := hE.2 (hD ((core_iff.1 hs.1).2.2.1 p hp).1)
    exact ⟨p, hp, by rw [le_antisymm hpx this]; simpa using hδ.le⟩
  · refine ⟨1, one_pos, fun f _ _ D' hD hD' n X S s _ _ _ _ hs hP => ?_⟩
    obtain ⟨p, hp, hpx⟩ := hP.high (hB'.mono hD) x (hD' ⟨hE.1, hx⟩)
    have := hE.2 (hD ((core_iff.1 hs.1).2.2.1 p hp).1)
    exact ⟨p, hp, by rw [le_antisymm this hpx]; simpa using hδ.le⟩
  obtain ⟨x₁, x₂, x₃, κ₀, hκ₀, hb⟩ := hE δ hδ
  have l1 := hb.lt₁; have l2 := hb.lt₂; have l0 := hb.lo; have l3 := hb.hi
  set w := x₃ - x₁ with hw
  have w0 : 0 < w := by linarith
  refine ⟨min (κ₀ / (4 * w ^ 2)) (κ₀ / (20 * w)), by positivity, fun f hf hfh D' hD hD' n X S s hn
    h0 hT hS hs hP => exists_near (κ := κ₀ / 2) hf hn ⟨l0, l1, l2, l3, hD' ⟨hb.mem₁, l0, by linarith⟩,
      hD' ⟨hb.mem₂, by linarith, by linarith⟩, hD' ⟨hb.mem₃, by linarith, l3⟩, ?_⟩ hT h0 ?_ hs hP⟩
  · set κ := min (κ₀ / (4 * w ^ 2)) (κ₀ / (20 * w))
    have hκ : 0 < κ := by positivity
    have hκw : κ * w * w ≤ κ₀ / 4 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (κ₀ / (4 * w ^ 2)) (κ₀ / (20 * w)))
        (by positivity : 0 ≤ w * w)
      rw [mul_assoc]
      refine this.trans_eq ?_
      field_simp
    have diff {y z : ℝ} (hy : y < z) (hyz : z - y ≤ w) :
        |(∫ t in y..z, f t) - ∫ t in y..z, h t| ≤ κ * w := by
      rw [← intervalIntegral.integral_sub hf.intervalIntegrable hh.intervalIntegrable]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := z)
        (f := fun t => f t - h t) (C := κ) fun t _ => hfh t
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hy)] at this
      exact this.trans (by gcongr)
    have d2 := abs_le.1 (diff l1 (by linarith))
    have d3 := abs_le.1 (diff (l1.trans l2) le_rfl)
    have m := hb.bend
    rw [← hw] at m ⊢
    set A := ∫ t in x₁..x₂, f t
    set A' := ∫ t in x₁..x₂, h t
    set B := ∫ t in x₁..x₃, f t
    set B' := ∫ t in x₁..x₃, h t
    have u0 : 0 < x₂ - x₁ := by linarith
    have uw : x₂ - x₁ ≤ w := by linarith
    have e : w * A' - (x₂ - x₁) * B' = (w * A - (x₂ - x₁) * B) - w * (A - A') +
        (x₂ - x₁) * (B - B') := by ring
    rw [e] at m
    have t1 : |w * (A - A')| ≤ κ₀ / 4 := by
      rw [abs_mul, abs_of_pos w0]
      refine le_trans ?_ hκw
      rw [mul_comm]; gcongr; exact abs_le.2 d2
    have t2 : |(x₂ - x₁) * (B - B')| ≤ κ₀ / 4 := by
      rw [abs_mul, abs_of_pos u0, mul_comm]
      refine le_trans ?_ hκw
      gcongr; exact abs_le.2 d3
    have t3 := abs_add_le (w * A - (x₂ - x₁) * B - w * (A - A')) ((x₂ - x₁) * (B - B'))
    have t4 := abs_sub (w * A - (x₂ - x₁) * B) (w * (A - A'))
    linarith
  · have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : S < κ₀ / (20 * w) * n := hS.trans_le (by gcongr; exact min_le_right _ _)
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at this
    linarith

end TwoNormal.Lines
