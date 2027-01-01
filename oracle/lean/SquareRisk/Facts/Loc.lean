module

public import SquareRisk.Interface

/-! # Functions with a locally integrable square

`Loc f` replaces `BDens f M` of `RoughRisk`. The theorems are those of `RoughRisk/Slope/Unique.lean`
and `JumpRisk/Oracle/Bias.lean`, with the same proofs. -/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Facts
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

variable {f u v : ℝ → ℝ} {x d l r : ℝ}

/-- f is measurable and f² is integrable on bounded intervals. -/
structure Loc (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  sq : ∀ a b, IntervalIntegrable (fun x => f x ^ 2) volume a b

namespace Loc
variable (h : Loc f)
include h

theorem int (a b : ℝ) : IntervalIntegrable f volume a b :=
  ((intervalIntegrable_const (c := (1:ℝ))).add (h.sq a b)).mono_fun h.meas.aestronglyMeasurable
    (ae_of_all _ fun x => by
      simp only [Real.norm_eq_abs]
      refine le_trans ?_ (le_abs_self _)
      rw [← sq_abs]; nlinarith [sq_nonneg (|f x| - 1), abs_nonneg (f x)])

theorem prim_sub (x y : ℝ) : prim f y - prim f x = ∫ t in x..y, f t :=
  intervalIntegral.integral_interval_sub_left (h.int _ _) (h.int _ _)

theorem cont : Continuous (prim f) :=
  intervalIntegral.continuous_primitive (fun a b => h.int a b) 0

theorem sq_int (c a b : ℝ) : IntervalIntegrable (fun x => (f x - c)^2) volume a b :=
  (int_sub_sq (h.int a b) (h.sq a b) c).1

/-- The squared distance to a constant. -/
theorem sq_dist (hlr : l < r) (c : ℝ) : ∫ x in l..r, (f x - c)^2 =
    bias f l r + ((prim f r - prim f l) - c*(r-l))^2/(r-l) := by
  have h0 := (sub_pos.mpr hlr).ne'
  unfold bias
  rw [(int_sub_sq (h.int l r) (h.sq l r) _).2, (int_sub_sq (h.int l r) (h.sq l r) _).2,
    ← h.prim_sub]
  field_simp
  ring

theorem bias_le (hlr : l < r) (c : ℝ) : bias f l r ≤ ∫ x in l..r, (f x - c)^2 := by
  have := sub_pos.mpr hlr
  rw [h.sq_dist hlr c]
  exact le_add_of_nonneg_right (by positivity)

end Loc

/-- f minus a continuous function has an integrable square. -/
theorem sub_sq_ii (h : Loc f) (hv : Continuous v) (a b : ℝ) :
    IntervalIntegrable (fun y => (f y - v y) ^ 2) volume a b := by
  have h1 : IntervalIntegrable (fun y => f y ^ 2) volume a b := by simpa using h.sq_int 0 a b
  have h2 := (h.int a b).mul_continuousOn (hv.const_mul 2).continuousOn
  have h3 := (h1.sub h2).add ((hv.pow 2).intervalIntegrable a b)
  refine h3.congr fun y _ => ?_
  change f y ^ 2 - f y * (2 * v y) + v y ^ 2 = (f y - v y) ^ 2
  ring

/-- The second difference of the primitive goes to the slope. -/
theorem second (hs : SlopeAt f x d) (h : Loc f) :
    Tendsto (fun r : ℝ => (prim f (x+r) + prim f (x-r) - 2 * prim f x) / r ^ 2) (𝓝[>] 0) (𝓝 d) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun r : ℝ => √(4 * ((∫ y in (x-r)..(x+r), (f y - f x - d * (y-x)) ^ 2) / r ^ 3)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (Tendsto.const_mul 4 hs).sqrt
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  have hv : Continuous fun y => f x + d * (y-x) := by fun_prop
  have e : ∀ y, f y - f x - d * (y-x) = f y - (f x + d * (y-x)) := fun y => by ring
  have hi (a b : ℝ) : IntervalIntegrable (fun y => (f y - f x - d * (y-x)) ^ 2) volume a b := by
    simpa only [e] using sub_sq_ii h hv a b
  have hj (a b : ℝ) : IntervalIntegrable (fun y => f y - f x - d * (y-x)) volume a b := by
    simpa only [e] using (h.int a b).sub (hv.intervalIntegrable a b)
  have hk (a b : ℝ) : ∫ y in a..b, (f y - f x - d * (y-x)) =
      prim f b - prim f a - (b-a) * f x - d * ((b-x)^2 - (a-x)^2)/2 := by
    simp only [e]
    rw [intervalIntegral.integral_sub (h.int a b) (hv.intervalIntegrable a b), h.prim_sub,
      intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) a b), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun y => y) x,
      integral_id, smul_eq_mul]
    ring
  have h1 := sq_int_le (hj x (x+r)) (hi x (x+r)) (by linarith)
  have h2 := sq_int_le (hj (x-r) x) (hi (x-r) x) (by linarith)
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hi (x-r) x) (hi x (x+r))
  rw [hk] at h1 h2
  rw [← h3]
  set A := ∫ y in (x-r)..x, (f y - f x - d * (y-x)) ^ 2
  set B := ∫ y in x..(x+r), (f y - f x - d * (y-x)) ^ 2
  have h4 : ((prim f (x+r) + prim f (x-r) - 2 * prim f x) / r^2 - d)^2 =
    (prim f (x+r) + prim f (x-r) - 2 * prim f x - d*r^2)^2 / r^4 := by field_simp
  have h5 : 4 * ((A + B)/r^3) = 4*(r*(A+B))/r^4 := by field_simp
  rw [h4, h5]
  gcongr
  nlinarith [sq_nonneg ((prim f (x+r) - prim f x - (x+r-x) * f x - d * ((x+r-x)^2 - (x-x)^2)/2) +
    (prim f x - prim f (x-r) - (x-(x-r)) * f x - d * ((x-x)^2 - (x-r-x)^2)/2)),
    (by linarith : x + r - x = r), (by linarith : x - (x - r) = r)]

/-- **The slope is unique.** -/
theorem unique {d' : ℝ} (h1 : SlopeAt f x d) (h2 : SlopeAt f x d') (h : Loc f) : d = d' :=
  tendsto_nhds_unique (second h1 h) (second h2 h)

theorem slope_eq (hs : SlopeAt f x d) (h : Loc f) : RoughRisk.slope f x = d :=
  unique hs.slopeAt hs h

/-- The slope is measurable if it exists almost everywhere. -/
theorem slope_meas {μ : Measure ℝ} (h : Loc f) (hs : ∀ᵐ x ∂μ, SlopeAt f x (RoughRisk.slope f x)) :
    AEStronglyMeasurable (RoughRisk.slope f) μ := by
  have h0 : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n:ℕ) x => (prim f (x+1/((n:ℝ)+1)) +
    prim f (x-1/((n:ℝ)+1)) - 2 * prim f x) / (1/((n:ℝ)+1)) ^ 2) (fun n => ?_)
    (hs.mono fun x hx => (second hx h).comp h0)
  have := h.cont
  exact (Continuous.aestronglyMeasurable (by fun_prop))

end OracleCount.SquareRisk.Facts
