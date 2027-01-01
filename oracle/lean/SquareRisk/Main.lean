module

public import SquareRisk.Lower.Main

/-! # Densities without a bound: the assembly

`squareBest_of`: the best bins after the data have the limit `roughLimit f` if the roughness of f²
does not gather. `squareRule_of`: one rule has this limit for all densities with a finite roughness
of f² of some order p > 2/3. Both take the other parts of the proof as hypotheses.
`bounded_square`: the class contains the bounded densities of `RoughRisk`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

variable {f : ℝ → ℝ} {M l r : ℝ}

/-- **The best bins.** -/
theorem squareBest_of (hS : SquareSlope) (hB : SquareBlock) (hU : SquareUpper) (h : QDens f)
    (hA : NoGather (sq f)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n) atTop
      (𝓝 (roughLimit f)) := by
  obtain ⟨h1, h2⟩ := hS f h hA
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hU f h hA h1 h2 _ (half_pos hε),
    squareLower_of hB f h h1 _ (half_pos hε)] with n h4 h5
  change _ ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n at h5
  change (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n ≤ _ at h4
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem QDens.memLp (h : QDens f) : MemLp f 2 unitVol :=
  h.four.mono_exponent (by norm_num)

theorem QDens.prob (h : QDens f) : IsProbabilityMeasure (densLaw f) := by
  rw [← Lower.cut_law f]; exact (Lower.cut_dens h).prob

theorem QDens.oracle_integrable (h : QDens f) (n : ℕ) :
    Integrable (oracleLoss f) (GeneralPilot.sampleLaw f n) := by
  have h1 := Lower.oracle_integrable (Lower.cut_dens h) n
  rwa [Lower.cut_loss, Lower.cut_law] at h1

/-- Near fits to a good estimate have the limit of the best bins. -/
theorem near_square (h : QDens f) {q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hq : PilotRisk f q)
    {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hR : ∀ n, CountableRule (B n))
    (hB : ∀ n X, PilotNear (q n X) X (B n X) (τ n)) {ℓ : ℝ}
    (hℓ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n)
      atTop (𝓝 ℓ)) : HasLimit f B ℓ := by
  have := h.prob
  have hP : ∀ n, IsProbabilityMeasure (GeneralPilot.sampleLaw f n) := fun n => by
    change IsProbabilityMeasure (iidLaw (densLaw f) n); infer_instance
  refine excess_limit (fun n X => histLoss_nonneg _ _ _)
    (fun n => (hR n).measurable_comp (measurable_histLoss_memLp h.memLp))
    (fun n _ => h.oracle_integrable n) hq.int hq.lim hτ
    (fun n => ae_of_all _ fun X => ⟨oracleLoss_le f X (hB n X).1, fun η hη => ?_⟩) hℓ
  have h1 := (hB n X).excess (h0 n) h.memLp ((hq.l2 n).memLp X) hη
  have h2 : 0 ≤ (2 / η + 4) * τ n := mul_nonneg (by positivity) (h0 n)
  linarith

/-- **One rule**, for all densities with a finite roughness of f² of some order p > 2/3. The rule
knows neither p nor the roughness V. -/
def SquareRule : Prop := ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
  (∀ n, CountableRule (B n)) ∧ (∀ n X, FreePartition (B n X)) ∧
  ∀ f p V, QDens f → 2/3 < p → RoughLE (sq f) p V →
    (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (GeneralPilot.sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (B n X) ∂GeneralPilot.sampleLaw f n) atTop (𝓝 (roughLimit f))

theorem squareRule_of (hS : SquareSlope) (hC : SquareCheap) (hP : SquarePilot) (hB : SquareBlock)
    (hU : SquareUpper) : SquareRule := by
  obtain ⟨q, hq, hr⟩ := hP
  choose B hR hN using fun n => exists_near_rule (hq n) (by positivity : (0:ℝ) < 1 / ((n:ℝ) + 1))
  refine ⟨B, hR, fun n X => (hN n X).1, fun f p V h hp hV => ?_⟩
  exact near_square h (hr f h (hC f p V h hp hV)) (fun n => by positivity) tol_lim hR hN
    (squareBest_of hS hB hU h (hV.graded hp).noGather)

/-! ### Bounded densities -/

/-- The roughness of f² on one interval, for f ≤ M. -/
theorem bias_sq_le (h : BDens f M) (hlr : l < r) : bias (sq f) l r ≤ (2*M)^2 * bias f l r := by
  have hM := h.M_nonneg
  have hw := sub_pos.mpr hlr
  have hm : Measurable (sq f) := h.meas.pow_const 2
  have hb (x : ℝ) : |sq f x| ≤ M^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (h.nonneg x) (h.le x) 2
  have i1 (a b : ℝ) : IntervalIntegrable (sq f) volume a b :=
    (intervalIntegrable_const (c := M^2)).mono_fun' hm.aestronglyMeasurable (ae_of_all _ hb)
  have i2 : IntervalIntegrable (fun x => sq f x ^ 2) volume l r :=
    (intervalIntegrable_const (c := (M^2)^2)).mono_fun' (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        change ‖sq f x ^ 2‖ ≤ _
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
  set c := (prim f r - prim f l)/(r-l)
  have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr (h.mono hlr.le)) hw.le
  have hcM : c ≤ M := (div_le_iff₀ hw).mpr (h.mass_le hlr.le)
  have h1 : bias (sq f) l r ≤ ∫ x in l..r, (sq f x - c^2)^2 := by
    have e : prim (sq f) r - prim (sq f) l = ∫ x in l..r, sq f x :=
      intervalIntegral.integral_interval_sub_left (i1 _ _) (i1 _ _)
    rw [bias, e, (int_sub_sq (i1 l r) i2 _).2, (int_sub_sq (i1 l r) i2 _).2]
    set A := ∫ x in l..r, sq f x
    have h2 : 0 ≤ (r-l)*(A/(r-l) - c^2)^2 := by positivity
    have h3 : (r-l)*(A/(r-l) - c^2)^2 = A/(r-l)*A - 2*c^2*A + (r-l)*(c^2)^2 := by
      field_simp; ring
    have h4 : (r-l)*(A/(r-l))^2 = A/(r-l)*A := by field_simp
    linarith
  refine h1.trans ?_
  rw [bias, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hlr.le (int_sub_sq (i1 l r) i2 _).1
    ((h.sq_int c l r).const_mul _) fun x _ => ?_
  have h5 : (f x + c)^2 ≤ (2*M)^2 :=
    pow_le_pow_left₀ (add_nonneg (h.nonneg x) hc0) (by linarith [h.le x]) 2
  calc (sq f x - c^2)^2 = (f x + c)^2 * (f x - c)^2 := by simp only [sq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 (sq_nonneg _)

/-- **Bounded densities are in the class.** A finite roughness of f gives one of f². -/
theorem bounded_square {p V : ℝ} (h : BDens f M) (hp : 0 ≤ p) (hV : RoughLE f p V) :
    QDens f ∧ ∃ W, RoughLE (sq f) p W := by
  refine ⟨⟨h.meas, h.nonneg, MemLp.of_bound h.meas.aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (h.nonneg x)]; exact h.le x), h.mass⟩,
    ((2*M)^2)^(p/2) * V, fun S hS => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hV S hS) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I hI => ?_
  have hlr := (hS.sub I hI).2.1
  have hw := sub_pos.mpr hlr
  have h0 {g : ℝ → ℝ} : 0 ≤ bias g I.1 I.2 :=
    intervalIntegral.integral_nonneg_of_forall hlr.le fun _ => sq_nonneg _
  rw [← mul_assoc, ← Real.mul_rpow (by positivity) (div_nonneg h0 hw.le), ← mul_div_assoc]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (div_nonneg h0 hw.le) ?_ (by linarith))
    (Real.rpow_nonneg hw.le _)
  exact div_le_div_of_nonneg_right (bias_sq_le h hlr) hw.le

end OracleCount.SquareRisk
