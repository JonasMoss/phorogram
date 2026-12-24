module

public import Information.Clip
public import Information.Concentration
public import Information.Joint
public import GeneralPilot.Excess

@[expose] public section

/-! Zero-rate converse for sample-dependent histograms.
The analytic input "FixedFloor" concerns ONLY single deterministic partitions. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OracleCount.Information
open GeneralPilot
def widthScale (n : ℕ) : ℝ := (n:ℝ) ^ (1/3:ℝ)

theorem scale_cube (n : ℕ) : widthScale n ^ 3 = n := by
  rw [widthScale, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

/-- Uniform lower bound on the mean clipped score of each fixed partition. -/
def FixedFloor (f : ℝ → ℝ) (KJ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
    ∀ B : Bins, PartitionOn (fun _ => True) B →
      KJ - ε ≤ ∫ x, score f (widthScale n) M x B ∂sampleLaw f n

variable {f : ℝ → ℝ}
theorem fixed_tail (hf : H1Density f) {n : ℕ} (hn : 0 < n)
    {M u a : ℝ} (hM : 0 < M) (hu : 0 < u)
    {B : Bins} (hb : PartitionOn (fun _ => True) B)
    (ha : a ≤ ∫ x, score f (widthScale n) M x B ∂sampleLaw f n) :
    (sampleLaw f n).real {x | widthScale n ^ 2 * lossOf f x B < a-u} ≤
      Real.exp (-(u^2 / (8*M) * widthScale n)) := by
  have hcn : ContinuousOn f (Set.Icc 0 1) := by
    have := hf.ac.continuousOn
    rwa [Set.uIcc_of_le zero_le_one] at this
  have := hf.prob
  have hm : 0 < widthScale n := by unfold widthScale; positivity
  have tail := lower_tail (P := densLaw f) (measurable_score hcn hb n (widthScale n) M)
    (B := M) (fun x => by rw [abs_of_nonneg (score_nonneg hb hM.le)]; exact score_le_cap hb)
    (d := 4 * Real.sqrt M * widthScale n / n) (by positivity)
    (fun i _ _ h => score_change hcn hb hm.le hM.le i h) hu.le
  refine le_trans (measureReal_mono ?_) (tail.trans_eq ?_)
  · intro x hx
    exact (score_le_loss _ _ M _ _).trans ((le_of_lt hx).trans (sub_le_sub_right ha u))
  · congr 1
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hM.le]
    field_simp
    rw [scale_cube]; ring

variable {Y : ℕ → Type} [∀ n, MeasurableSpace (Y n)]
def scaledLoss (f : ℝ → ℝ) {n : ℕ} {α : Type} (bins : α → Bins)
    (z : (Fin n → ℝ) × α) := widthScale n ^ 2 * lossOf f z.1 (bins z.2)

set_option maxHeartbeats 240000 in
/-- The description Y may itself be a partition, or a code decoded to a partition.
The charge is the KL divergence of the actual joint law against the independent law. -/
theorem zero_rate_probability (hf : H1Density f) {KJ : ℝ} (floor : FixedFloor f KJ)
    {ρ : ∀ n, Measure ((Fin n → ℝ) × Y n)} [∀ n, IsProbabilityMeasure (ρ n)]
    (hx : ∀ n, (ρ n).fst = sampleLaw f n)
    {bins : ∀ n, Y n → Bins} (hb : ∀ n y, PartitionOn (fun _ => True) (bins n y))
    (hm : ∀ n, Measurable (scaledLoss f (n := n) (bins n)))
    (hfin : ∀ᶠ n in atTop, mutualInfo (ρ n) ≠ ⊤)
    (hi : Tendsto (fun n => (mutualInfo (ρ n)).toReal / widthScale n) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (ρ n).real {z | scaledLoss f (n := n) (bins n) z < KJ - ε}) atTop (𝓝 0) := by
  obtain ⟨M,hM,ha⟩ := floor (ε/2) (half_pos he)
  refine HistogramInfo.rate_transfer
    (p := fun n => (ρ n).real {z | scaledLoss f (n := n) (bins n) z < KJ - ε})
    (info := fun n => (mutualInfo (ρ n)).toReal) (fun _ => measureReal_nonneg)
    (δ := (ε/2)^2/(8*M)) (by positivity) ?_ hi
  filter_upwards [ha, hfin, eventually_gt_atTop 0] with n hn hk hn0
  refine selection_event (ρ := ρ n) (A := {z | scaledLoss f (n := n) (bins n) z < KJ-ε})
    (t := (ε/2)^2/(8*M) * widthScale n) (measurableSet_lt (hm n) measurable_const) hk ?_
  intro y
  have := sampleLaw_prob hf n
  rw [hx n]
  refine le_trans (measureReal_mono ?_) (fixed_tail (a := KJ-ε/2) hf hn0 hM (half_pos he) (hb n y) (hn _ (hb n y)))
  intro x h
  change widthScale n ^ 2 * lossOf f x (bins n y) < KJ-ε at h
  exact h.trans_le (show KJ-ε ≤ KJ-ε/2-ε/2 by linarith)

end OracleCount.Information
