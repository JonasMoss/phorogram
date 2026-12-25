module

public import TameBins.LongInterface
public import TameBins.RestGaps
public import TameBins.GapShared
public import CountClt.PiecesClass
public import CountClt.Envelope

/-!
# Zones and arms: the statements

The parts of the proof that short arms have a small variance (sections 2 to 5 of
`oracle/notes/tame-variance-soft.md`), for all ends of a density in `Shape` that are not critical.
Except for the counts in `ZoneVariance` all statements are for exactly `n` observations.

A *zone* is an interval on which `f` and `|f'|` vary by a bounded factor. Its *unit* is
`ℓ = (φ/(n s²))^(1/3)`, and it has `K = |Z|/ℓ` units and about `n φ ℓ` observations per unit.

| Statement | Content | Follows from |
|---|---|---|
| `Long.NoLongBin` | Lemma 3, no bin contains a stretch | nothing |
| `ZoneMap` | a zone as a part of a density on [0,1] of one class | nothing |
| `ZoneCuts` | a row of blocks in a zone has a cut | `ZoneMap`, `exists_local_cuts` |
| `ZoneVariance` | Lemma 1, the variance of the count of one zone | `ZoneMap`, `DefectVar` |
| `ZoneEnvelope` | (Q2), the number of bins between any two knots in an interval | `Envelope.EnvelopeNear` |
| `WinParts` | the counts of the problem on a window are those of the best parts | nothing |
| `ZoneCompare` | Lemma 5, best histograms and the problem on a zone | all above but the variance |
| `ArmPlain` | Theorem A | `ZoneVariance`, `ZoneCompare`, `ZoneEnvelope` |
| `ArmThin` | `Λ → 0` at the ends that are not critical | nothing |

`armSmall_of_parts`: with the statement for critical ends (`ArmCritical`, sections 6 and 7 of the
note) this gives `Rest.ArmSmall`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Zone
open OracleCount (Batch draw poissonSample H1Density)
open OracleCount.CLT (winLo winHi IsWin countField Bounds KinkedAt)
open FreeCuts (Knot below upto)
open Rest (End Close SmallArm ArmSmall CurvedEnd inside)

variable {f : ℝ → ℝ} {D : Set ℝ} {e : End}

/-- A statement for the least and for the greatest count, together with the counts of windows. -/
def Both (f : ℝ → ℝ) (D : Set ℝ) (P : (∀ n : ℕ, (Fin n → ℝ) → ℕ) →
    ((ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) → Prop) : Prop :=
  P (fun _ X => least f D X) winLo ∧ P (fun _ X => greatest f D X) winHi

/-! ## Zones -/

/-- On `[a,b]` the function `f` lies between `φ/4` and `φ`, it is monotone, and its slope lies
between `s` and `8s` in absolute value. Nothing is assumed outside of `[a,b]`. -/
structure IsZone (f : ℝ → ℝ) (φ s a b : ℝ) : Prop where
  lt : a < b
  slope_pos : 0 < s
  low : ∀ x ∈ Icc a b, φ / 4 ≤ f x
  top : ∀ x ∈ Icc a b, f x ≤ φ
  slope : (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      s * (y - x) ≤ f y - f x ∧ f y - f x ≤ 8 * s * (y - x)) ∨
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → s * (y - x) ≤ f x - f y ∧ f x - f y ≤ 8 * s * (y - x)

/-- The local unit of length `(φ/(n s²))^(1/3)`. -/
def unit (n : ℕ) (φ s : ℝ) : ℝ := (φ / (n * s ^ 2)) ^ (1 / 3 : ℝ)

/-- The length of `[a,b]` in local units. -/
def units (n : ℕ) (φ s a b : ℝ) : ℝ := (b - a) / unit n φ s

/-- The size of the error in Lemma 5, divided by `n`: the observations in one unit, times `K^(1/4)`
and a logarithm. -/
def fuzz (n : ℕ) (φ s a b : ℝ) : ℝ :=
  φ * unit n φ s * units n φ s a b ^ (1 / 4 : ℝ) * (1 + Real.posLog (1 / (φ * unit n φ s)))

theorem IsZone.stretch {φ s a b α β : ℝ} (h : IsZone f φ s a b) (h1 : a ≤ α) (h2 : α < β)
    (h3 : β ≤ b) : Long.Stretch f α β φ s := by
  have hs : Icc α β ⊆ Icc a b := Icc_subset_Icc h1 h3
  exact ⟨h2, h.slope_pos, fun x hx => h.top x (hs hx), h.slope.imp
    (fun k x hx y hy hxy => (k x (hs hx) y (hs hy) hxy).1)
    fun k x hx y hy hxy => (k x (hs hx) y (hs hy) hxy).1⟩

theorem IsZone.pos {φ s a b : ℝ} (h : IsZone f φ s a b) : 0 < φ := by
  have h1 := h.low a (left_mem_Icc.2 h.lt.le)
  have h2 := h.top a (left_mem_Icc.2 h.lt.le)
  have h3 := h.low b (right_mem_Icc.2 h.lt.le)
  have h4 := h.top b (right_mem_Icc.2 h.lt.le)
  have h5 := mul_pos h.slope_pos (sub_pos.2 h.lt)
  rcases h.slope with k | k <;>
    linarith [(k a (left_mem_Icc.2 h.lt.le) b (right_mem_Icc.2 h.lt.le) h.lt.le).1]

theorem unit_pos {n : ℕ} {φ s : ℝ} (hn : 0 < n) (hφ : 0 < φ) (hs : 0 < s) : 0 < unit n φ s := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The number `cube` in Lemma 3 is the third power of the length in units. -/
theorem cube_eq {n : ℕ} {φ s : ℝ} (hn : 0 < n) (hφ : 0 < φ) (hs : 0 < s) (α β : ℝ) :
    Long.cube n α β φ s = units n φ s α β ^ 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : unit n φ s ^ 3 = φ / (n * s ^ 2) := by
    rw [unit, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [units, div_pow, h, Long.cube]
  field_simp

/-- **A zone is a part of a density of one class.** The problem for `f` on `[a,b]` with intensity
`n f` is the problem for `g` with `n'` expected observations on the image of `[a,b]` in `[0,1]`
under `x ↦ t + σ x`. The constants are absolute. The unit goes to a length of about `n'^(-1/3)`, and
`n'` is large if the zone has many units. -/
def ZoneMap : Prop := ∃ lo hi Λ κ c C K₀ : ℝ, 0 < lo ∧ 0 < hi ∧ 0 < κ ∧ 1 ≤ Λ ∧ 0 < c ∧
  ∀ (f : ℝ → ℝ) (φ s a b : ℝ) (n : ℕ), 0 < n → IsZone f φ s a b → K₀ ≤ units n φ s a b →
    ∃ (g : ℝ → ℝ) (n' : ℕ) (t σ : ℝ), Bounds g lo hi Λ ∧ Continuous g ∧ H1Density g ∧
      KinkedAt g κ Λ univ ∧ 0 < n' ∧ 0 < σ ∧ 0 ≤ t + σ * a ∧ t + σ * b ≤ 1 ∧
      (∀ x ∈ Icc a b, n * f x = n' * σ * g (t + σ * x)) ∧
      c ≤ σ * unit n φ s * (n' : ℝ) ^ (1 / 3 : ℝ) ∧ σ * unit n φ s * (n' : ℝ) ^ (1 / 3 : ℝ) ≤ C ∧
      c * units n φ s a b ≤ (n' : ℝ) ^ (1 / 3 : ℝ)

/-- **Cuts in a zone** (Q1). Let `[p₀,q₀]` be a part of the zone with `k` units. Off an event with a
probability of at most `C exp (-c √k)` there is a cut in it, for all parts of histograms in the
zone with left counts at their ends. -/
def ZoneCuts : Prop := ∃ C c K₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
  ∀ (f : ℝ → ℝ) (φ s a b : ℝ), Density f → IsZone f φ s a b → (law f).real (Icc a b) ≤ 1 / 2 →
    K₀ ≤ units n φ s a b → ∀ p₀ q₀ : ℝ, a ≤ p₀ → p₀ < q₀ → q₀ ≤ b →
      ∃ Bad : Set (Fin n → ℝ), MeasurableSet Bad ∧
        samples f n Bad ≤ ENNReal.ofReal (C * Real.exp (-(c * √(units n φ s p₀ q₀)))) ∧
        ∀ X ∉ Bad, ∀ D : Set ℝ, Icc a b ⊆ D → ∃ τ, Gap.Cuts f D X a b p₀ q₀ τ

/-- **The variance of the count of one zone** (Lemma 1), in the Poisson model. -/
def ZoneVariance : Prop := ∃ C K₀ : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (φ s a b : ℝ) (n : ℕ), Density f →
  0 < n → IsZone f φ s a b → K₀ ≤ units n φ s a b → ∀ win, IsWin win →
    Measurable[countField (Ico a b)] (win f n a b) ∧
    MemLp (win f n a b) 2 (poissonSample (law f) n) ∧
    Var[win f n a b; poissonSample (law f) n] ≤ C * (law f).real (Icc a b) * n

/-! ## The envelope -/

/-- For the sample `X`, the parts of best histograms in `[a,b]` have at most `y` occupied bins. The
first and the last knot may be anywhere in `[a,b]`, with the left or the right count. -/
structure Envelops (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (a b y : ℝ) : Prop where
  part : ∀ D : Set ℝ, Icc a b ⊆ D → ∀ (p q : Knot) (l : List Knot), a ≤ p.1 → q.1 ≤ b →
    Rigid.IsBest f n (Gap.knots D X) p q l → ((contents l).length : ℝ) ≤ y
  core : ∀ D : Set ℝ, Icc a b ⊆ D → ∀ s, Gap.IsBest f D X s → (inside (Icc a b) s : ℝ) ≤ y

/-- **The envelope for an interval** (Q2), for any first and last knot in it. No lower bound for the
slope is needed. `ν = n φ (b-a)` is the size of the number of observations, and `κ` is the number of
units for the slope `S`. The variable `Y` has a second moment of at most `C (1+κ) ν`. Its third moment
is of the right order if `ν ≥ 1`. -/
def ZoneEnvelope : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
  ∀ (f : ℝ → ℝ) (φ S a b : ℝ), Density f → a < b → 0 < φ → 0 < S → S * (b - a) ≤ 8 * φ →
    (∀ x ∈ Icc a b, φ / 4 ≤ f x ∧ f x ≤ φ) →
    (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ S * |x - y|) → (law f).real (Icc a b) ≤ 1 / 2 →
      ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ MemLp Y 3 (samples f n) ∧
        ∫ X, Y X ^ 2 ∂samples f n ≤ C * (1 + units n φ S a b) * (n * φ * (b - a)) ∧
        (1 ≤ n * φ * (b - a) → ∫ X, Y X ^ 3 ∂samples f n ≤
          (C * (1 + units n φ S a b) * (n * φ * (b - a))) ^ (3 / 2 : ℝ)) ∧
        ∀ᵐ X ∂samples f n, Envelops f X a b (Y X)

/-! ## Lemma 5 -/

/-- **The problem on a window in terms of knots.** The least and the greatest number of bins of the
problem on `[a,b)` are the least and the greatest number of occupied bins of the best parts of
histograms between the knots `a` and `b` with left counts, and both occur. -/
def WinParts : Prop := ∀ (f : ℝ → ℝ) (D : Set ℝ) (a b : ℝ) (n : ℕ) (X : Fin n → ℝ), Density f →
  a < b → Icc a b ⊆ D → ContinuousOn f (Icc a b) → 0 < n → Function.Injective X →
    IsLeast ((fun l => ((contents l).length : ℝ)) ''
      {l | Rigid.IsBest f n (Gap.knots D X) (a, below X a) (b, below X b) l})
        (winLo f n a b (draw n X)) ∧
    IsGreatest ((fun l => ((contents l).length : ℝ)) ''
      {l | Rigid.IsBest f n (Gap.knots D X) (a, below X a) (b, below X b) l})
        (winHi f n a b (draw n X))

/-- **Best histograms and the problem on a zone** (Lemma 5, with the event where it fails included).
In a zone with many units the number of bins of a best histogram differs from the count of the
problem on the zone by a variable with a second moment of at most `C n fuzz`. -/
def ZoneCompare : Prop := ∃ C K₀ : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
  ∀ (f : ℝ → ℝ) (D : Set ℝ) (φ s a b : ℝ), Density f → IsDomain f D → IsZone f φ s a b →
    (law f).real (Icc a b) ≤ 1 / 2 → K₀ ≤ units n φ s a b → Both f D fun count win =>
      Close f D count (Icc a b) (C * fuzz n φ s a b) n fun X => win f n a b (draw n X)

/-! ## Arms -/

/-- The point at distance `t` from the end. At the ends of the line, `t` is the distance to 0. -/
def pt (t : ℝ) : End → ℝ
  | .top => t
  | .bot => -t
  | .right z => z + t
  | .left z => z - t

/-- The distance to the end, or to 0 at the ends of the line. -/
def dist : End → ℝ → ℝ
  | .top | .bot => fun x => |x|
  | .right z | .left z => fun x => |x - z|

/-- The arm of size `2^J`: it is short if `J` is small at a point, and if `J` is large at `±∞`. -/
def arm (e : End) (J : ℤ) : Set ℝ := e.arm (pt (2 ^ J) e)

/-- The distances `t` that belong to the arm. -/
def times (J : ℤ) : End → Set ℝ
  | .top | .bot => Ici (2 ^ J)
  | .right _ | .left _ => Ioc 0 (2 ^ J)

/-- The dyadic shells `2^j ≤ t ≤ 2^(j+1)` of the arm. -/
def shells (J : ℤ) : End → Set ℤ
  | .top | .bot => Ici J
  | .right _ | .left _ => Iio J

/-- The direction in which the arms get short. -/
def deep : End → Filter ℤ
  | .top | .bot => atTop
  | .right _ | .left _ => atBot

/-- The size of the shell `j`: its length times the greatest value of `f` (which is monotone). It is
of the order of the probability of the shell. -/
def peak (f : ℝ → ℝ) (e : End) (j : ℤ) : ℝ :=
  2 ^ j * max (f (pt (2 ^ j) e)) (f (pt (2 ^ (j + 1)) e))

/-- **A thin arm.** `f` is positive and smooth in a neighbourhood of the arm (without the end), `f'`
has no zero, and `f` is convex or concave there. The arm has at most half of the probability. The
number `Λ` bounds the sum of `peak^(1/4)` over the shells, and no peak is above 1. Nothing is assumed
outside of the arm. -/
structure Thin (f : ℝ → ℝ) (e : End) (J : ℤ) (Λ : ℝ) : Prop where
  curved : ∃ U : Set ℝ, IsOpen U ∧ U.OrdConnected ∧ (∀ a ∈ U, ∀ b ∈ U, a < b → Curved f a b) ∧
    ∀ t ∈ times J e, pt t e ∈ U
  half : (law f).real (arm e J) ≤ 1 / 2
  peak_le : ∀ j ∈ shells J e, peak f e j ≤ 1
  summable : Summable fun j : shells J e => peak f e j ^ (1 / 4 : ℝ)
  sum_le : ∑' j : shells J e, peak f e j ^ (1 / 4 : ℝ) ≤ Λ

/-- **Theorem A**, in the form of `Rest.SmallArm`. The constant is absolute. `Y` is the sum of the
counts of the zones in the arm that have many units. -/
def ArmPlain : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
  ∀ (f : ℝ → ℝ) (D : Set ℝ) (e : End) (J : ℤ) (Λ : ℝ), Density f → IsDomain f D → Thin f e J Λ →
    Λ ≤ 1 → Both f D fun count _ => ∃ Y : Batch → ℝ, Measurable[countField (arm e J)] Y ∧
      MemLp Y 2 (poissonSample (law f) n) ∧ Var[Y; poissonSample (law f) n] ≤ C * Λ * n ∧
      Close f D count (arm e J) (C * Λ) n fun X => Y (draw n X)

/-- **The critical ends**: a pole or an end of the line of order exactly 1. -/
def Critical (f : ℝ → ℝ) (e : End) : Prop :=
  Tendsto (order f (dist e)) e.filter (𝓝 1) ∧ match e with
    | .top | .bot => True
    | .right _ | .left _ => Tendsto f e.filter atTop

/-- **Short arms are thin**, at all curved ends that are not critical. -/
def ArmThin : Prop := ∀ (f : ℝ → ℝ) (e : End), Shape f → CurvedEnd f e → ¬ Critical f e →
  ∀ Λ : ℝ, 0 < Λ → ∀ᶠ J in deep e, Thin f e J Λ

/-- What is left for the critical ends. -/
def ArmCritical : Prop := ∀ f D, Shape f → IsDomain f D → ∀ e : End, CurvedEnd f e →
  Critical f e → ∀ δ : ℝ, 0 < δ → Both f D fun count _ =>
    ∃ᶠ c in e.filter, SmallArm f D count (e.arm c) δ

/-! ## The parts fit together -/

theorem measurableSet_arm (e : End) (c : ℝ) : MeasurableSet (e.arm c) := by
  cases e
  exacts [measurableSet_Ici, measurableSet_Iic, measurableSet_Icc, measurableSet_Icc]

instance (e : End) : (deep e).NeBot := by
  cases e <;> simp only [deep] <;> infer_instance

/-- The points `pt (2^J)` tend to the end. -/
theorem tendsto_pt (e : End) : Tendsto (fun J : ℤ => pt (2 ^ J) e) (deep e) e.filter := by
  have h1 : Tendsto (fun J : ℤ => (2 : ℝ) ^ J) atTop atTop := by
    have := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (Real.log_pos one_lt_two))).comp
      (tendsto_intCast_atTop_atTop (R := ℝ))
    refine this.congr fun J => ?_
    simp only [Function.comp, id]
    rw [← Real.rpow_def_of_pos two_pos, Real.rpow_intCast]
  have h2 : Tendsto (fun J : ℤ => (2 : ℝ) ^ J) atBot (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp (h1.comp tendsto_neg_atBot_atTop)
    refine this.congr fun J => ?_
    simp [Function.comp, zpow_neg]
  cases e with
  | top => exact h1
  | bot => exact tendsto_neg_atTop_atBot.comp h1
  | right z =>
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa [pt, deep] using h2.const_add z, .of_forall fun J => ?_⟩
    have : (0 : ℝ) < 2 ^ J := by positivity
    simp [pt, this]
  | left z =>
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa [pt, deep] using h2.const_sub z, .of_forall fun J => ?_⟩
    have : (0 : ℝ) < 2 ^ J := by positivity
    simp [pt, this]

/-- Theorem A for a density in the class, at an end that is not critical. -/
theorem smallArm_of_plain (hA : ArmPlain) (hT : ArmThin) {δ : ℝ} (hf : Shape f)
    (hD : IsDomain f D) (he : CurvedEnd f e) (hc : ¬ Critical f e) (hδ : 0 < δ) :
    Both f D fun count _ => ∃ᶠ c in e.filter, SmallArm f D count (e.arm c) δ := by
  obtain ⟨C, hC, h⟩ := hA
  set Λ := min 1 (δ / C)
  have hΛ : 0 < Λ := lt_min one_pos (by positivity)
  have hΛδ : C * Λ ≤ δ := by
    calc C * Λ ≤ C * (δ / C) := by gcongr; exact min_le_right _ _
      _ = δ := by field_simp
  have key := hT f e hf he hc Λ hΛ
  have small {count : ∀ n : ℕ, (Fin n → ℝ) → ℕ} {J : ℤ} (hJ : Thin f e J Λ)
      (h1 : ∀ᶠ n : ℕ in atTop, ∃ Y : Batch → ℝ, Measurable[countField (arm e J)] Y ∧
        MemLp Y 2 (poissonSample (law f) n) ∧ Var[Y; poissonSample (law f) n] ≤ C * Λ * n ∧
        Close f D count (arm e J) (C * Λ) n fun X => Y (draw n X)) :
      SmallArm f D count (e.arm (pt (2 ^ J) e)) δ := by
    refine ⟨arm e J, measurableSet_arm e _, hJ.half, ?_⟩
    filter_upwards [h1] with n ⟨Y, k1, k2, k3, E, k4, k5, k6⟩
    have : C * Λ * n ≤ δ * n := by gcongr
    exact ⟨Y, k1, k2, k3.trans this, E, k4, k5.trans this, k6⟩
  refine ⟨(tendsto_pt e).frequently (key.mono fun J hJ => small hJ ?_).frequently,
    (tendsto_pt e).frequently (key.mono fun J hJ => small hJ ?_).frequently⟩
  · filter_upwards [h] with n hn using (hn f D e J Λ hf.density hD hJ (min_le_left _ _)).1
  · filter_upwards [h] with n hn using (hn f D e J Λ hf.density hD hJ (min_le_left _ _)).2

/-- **The interface for arms from its parts.** -/
theorem armSmall_of_parts (hA : ArmPlain) (hT : ArmThin) (hC : ArmCritical) : ArmSmall := by
  intro f D hf hD e he δ hδ
  by_cases hc : Critical f e
  · exact hC f D hf hD e he hc δ hδ
  · exact smallArm_of_plain hA hT hf hD he hc hδ

end TameBins.Zone
