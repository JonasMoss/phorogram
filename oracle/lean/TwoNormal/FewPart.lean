module

public import TwoNormal.LinesZone
public import TwoNormal.LinesEvent
public import TameBins.ZoneInterface
import TameBins.EnvelopeZone
import TameBins.GapLastInterface
import Mathlib.Tactic

/-!
# The number of bins in a part of a flat interval

`Part C n`: the bound of `zoneEnvelope` for the part between two places in a flat interval of `h`,
for the density with bumps. The part does not meet the bump, or it is the place of the bump
(`Part.flat`, `Part.spot`). `around`: a bound for an interval around the bump, from three parts.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Few
open TameBins CantorBins
open Bump (Ready)
open Lines (mean_flat le_two)
open Zone (units unit)

variable {h : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {x y : ℝ} {k : Fin K}

/-! ## Third moments -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y Z : Ω → ℝ} {A B : ℝ}

/-- `Y` is not negative, and its third moment is at most `A`. -/
structure Third (μ : Measure Ω) (Y : Ω → ℝ) (A : ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ Y w
  mem : MemLp Y 3 μ
  le : ∫ w, Y w ^ 3 ∂μ ≤ A

theorem Third.int (h : Third μ Y A) : Integrable (fun w => Y w ^ 3) μ := by
  refine (h.mem.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun w => ?_)
  simp only [Real.norm_of_nonneg (h.nonneg w)]

theorem Third.mono (h : Third μ Y A) (hA : A ≤ B) : Third μ Y B := ⟨h.nonneg, h.mem, h.le.trans hA⟩

theorem Third.add (h : Third μ Y A) (h' : Third μ Z B) :
    Third μ (fun w => Y w + Z w) (4 * (A + B)) := by
  refine ⟨fun w => add_nonneg (h.nonneg w) (h'.nonneg w), h.mem.add h'.mem, ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun w =>
    pow_nonneg (add_nonneg (h.nonneg w) (h'.nonneg w)) 3) ((h.int.add h'.int).const_mul 4)
      (ae_of_all _ fun w => ?_)).trans ?_
  · have := add_pow_le (h.nonneg w) (h'.nonneg w) 3
    norm_num at this ⊢; exact this
  · rw [integral_const_mul]
    have e := integral_add h.int h'.int
    simp only [Pi.add_apply] at e ⊢
    rw [e]
    linarith [h.le, h'.le]

theorem Third.const [IsProbabilityMeasure μ] (hA : 0 ≤ A) : Third μ (fun _ => A) (A ^ 3) :=
  ⟨fun _ => hA, memLp_const _, by simp⟩

theorem Third.sum {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ} (h : ∀ i, Third μ (Y i) A) :
    Third μ (fun w => ∑ i, Y i w) ((Fintype.card ι : ℝ) ^ 3 * A) := by
  refine ⟨fun w => Finset.sum_nonneg fun i _ => (h i).nonneg w, memLp_finsetSum _ fun i _ =>
    (h i).mem, ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun w =>
    pow_nonneg (Finset.sum_nonneg fun i _ => (h i).nonneg w) 3)
      ((integrable_finsetSum Finset.univ fun i _ => (h i).int).const_mul ((Fintype.card ι : ℝ) ^ 2))
        (ae_of_all _ fun w => ?_)).trans ?_
  · exact pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun i => Y i w)
      (fun i _ => (h i).nonneg w) 2
  · rw [integral_const_mul, integral_finsetSum _ fun i _ => (h i).int]
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => ∫ w, Y i w ^ 3 ∂μ) A fun i _ => (h i).le
    rw [Finset.card_univ, nsmul_eq_mul] at this
    calc _ ≤ (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι * A) := by gcongr
      _ = _ := by ring

/-- Markov's inequality for the third moment. -/
theorem Third.tail [IsFiniteMeasure μ] (h : Third μ Y A) {t : ℝ} (ht : 0 < t) :
    μ.real {w | t ≤ Y w} ≤ A / t ^ 3 := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun w => pow_nonneg (h.nonneg w) 3)
    h.int (t ^ 3)
  have h2 : μ.real {w | t ≤ Y w} ≤ μ.real {w | t ^ 3 ≤ Y w ^ 3} :=
    measureReal_mono fun w (hw : t ≤ Y w) => (pow_le_pow_left₀ ht.le hw 3 : t ^ 3 ≤ Y w ^ 3)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (h1.trans h.le)

end

/-! ## One part -/

/-- For all best histograms the number of bins between `x` and `y` is at most `Y`. -/
def Bounds (f : ℝ → ℝ) (n : ℕ) (x y A : ℝ) : Prop := ∃ Y : (Fin n → ℝ) → ℝ,
  Third (samples f n) Y A ∧ ∀ᵐ X ∂samples f n, ∀ s, Gap.IsBest f (Icc 0 1) X s →
    (Rest.inside (Icc x y) s : ℝ) ≤ Y X

/-- The bound for all parts of a flat interval on which the slope is at most `S` and there are at
most `B` units. -/
def Part (C B : ℝ) (n : ℕ) (f : ℝ → ℝ) (c : ℝ) : Prop := ∀ x y S : ℝ, x < y → Icc x y ⊆ Icc 0 1 →
  ∫ t in x..y, f t ≤ 1 / 2 → 0 < S → S * (y - x) ≤ 16 * c → n * S ^ 2 * (y - x) ^ 3 ≤ 2 * c * B ^ 3 →
    (∀ t ∈ Icc x y, c / 2 ≤ f t ∧ f t ≤ 2 * c) →
    (∀ t ∈ Icc x y, ∀ u ∈ Icc x y, |f t - f u| ≤ S * |t - u|) → 1 ≤ n * (2 * c) * (y - x) →
      Bounds f n x y ((C * (1 + B) * (n * (2 * c) * (y - x))) ^ (3 / 2 : ℝ))

theorem part_all : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (f : ℝ → ℝ) (B c : ℝ), Density f → 0 ≤ B →
    0 < c → Part C B n f c := by
  obtain ⟨C, hC, H⟩ := Envelope.zoneEnvelope
  refine ⟨C, hC, ?_⟩
  filter_upwards [H, eventually_gt_atTop 0] with n H hn f B c hf hB hc x y S hxy h01 hm hS h1 h2 h3
    h4 h5
  have hφ : 0 < 2 * c := by positivity
  obtain ⟨Y, y1, y2, -, y3, y4⟩ := H f (2 * c) S x y hf hxy hφ hS (by linarith)
    (fun t ht => ⟨by linarith [(h3 t ht).1], (h3 t ht).2⟩) h4 (by
      rw [Bump.real_int hf measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hxy.le]
      exact hm)
  have hu : units n (2 * c) S x y ≤ B := by
    refine le_of_pow_le_pow_left₀ three_ne_zero hB ?_
    rw [← Zone.cube_eq hn hφ hS, Long.cube, div_le_iff₀ hφ]
    linarith
  have hu0 : 0 ≤ units n (2 * c) S x y :=
    div_nonneg (sub_nonneg.2 hxy.le) (Zone.unit_pos hn hφ hS).le
  refine ⟨Y, ⟨y1, y2, (y3 h5).trans ?_⟩, y4.mono fun X hX s hs => hX.core _ h01 s hs⟩
  have : 0 ≤ (n : ℝ) * (2 * c) * (y - x) := by linarith
  gcongr

/-- A part without a bump. -/
theorem Part.flat {C B c : ℝ} {f : ℝ → ℝ} (H : Part C B n f c) (hB : 1 ≤ B) (hc : 0 < c)
    (hn : 0 < n) (hxy : x < y) (h01 : Icc x y ⊆ Icc 0 1) (hm : c * (y - x) ≤ 1 / 2)
    (hf : ∀ t ∈ Icc x y, f t = c) (h5 : 1 ≤ n * (2 * c) * (y - x)) :
    Bounds f n x y ((C * (1 + B) * (n * (2 * c) * (y - x))) ^ (3 / 2 : ℝ)) := by
  have g := sub_pos.2 hxy
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine H x y (min (c / (y - x)) √(2 * c / (n * (y - x) ^ 3))) hxy h01 ?_ (by positivity) ?_ ?_
    (fun t ht => ?_) (fun t ht u hu => ?_) h5
  · rw [intervalIntegral.integral_congr (g := fun _ => c) fun t ht => hf t (by
      rwa [uIcc_of_le hxy.le] at ht), intervalIntegral.integral_const, smul_eq_mul]
    linarith
  · calc _ ≤ c / (y - x) * (y - x) := by gcongr; exact min_le_left _ _
      _ = c := by field_simp
      _ ≤ _ := by linarith
  · have h1 : (min (c / (y - x)) √(2 * c / (n * (y - x) ^ 3))) ^ 2 ≤ 2 * c / (n * (y - x) ^ 3) := by
      have h0 : 0 ≤ min (c / (y - x)) √(2 * c / (n * (y - x) ^ 3)) := by positivity
      exact (pow_le_pow_left₀ h0 (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    calc _ ≤ n * (2 * c / (n * (y - x) ^ 3)) * (y - x) ^ 3 := by gcongr
      _ = 2 * c * 1 := by field_simp
      _ ≤ _ := by gcongr; exact one_le_pow₀ hB
  · rw [hf t ht]; constructor <;> linarith
  · rw [hf t ht, hf u hu]; simp; positivity

/-! ## The bump -/

/-- The bump is Lipschitz. -/
theorem bump_lip : ∃ B : ℝ, 1 ≤ B ∧ ∀ u v, |Bumps.bump u - Bumps.bump v| ≤ B * |u - v| := by
  obtain ⟨B, hB, H⟩ := Bump.deriv_bound 1
  refine ⟨B + 1, by linarith, fun u v => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := Bumps.bump) (s := univ) (C := B)
    (x := v) (y := u) (fun x _ => (Bumps.bump_smooth.differentiable (by simp)).differentiableAt)
    (fun x _ => by have := H x; rwa [iteratedDeriv_one] at this) convex_univ (mem_univ _) (mem_univ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  nlinarith [abs_nonneg (u - v)]

end TwoNormal.Few
