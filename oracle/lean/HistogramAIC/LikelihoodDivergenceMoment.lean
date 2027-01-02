module
public import HistogramAIC.LikelihoodLocalChoices
import Mathlib.Tactic

/-! Fixed-count integrability and the Poisson second moment criterion.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices

open Rate PoissonGrid Broad

open Growth MeasureTheory

variable {m n : ℕ}

def tally (X : Sample n) (l r : ℝ) : Fin (n+1) :=
  ⟨binCount X l r,Nat.lt_succ_of_le (Broad.count_le X _ _)⟩

def finiteCode (g : Rule) (L R : ℝ) (X : Sample n) :=
  (tally X L R,fun z : Fin n × Fin n => tally X (X z.1) (X z.2),(g.code L R X).2.2)

theorem recover {g : Rule} {L R : ℝ} {X Y : Sample n}
    (h : finiteCode g L R X = finiteCode g L R Y) : g.code L R X = g.code L R Y := by
  have e := congrArg (fun z => (z.1.val,fun j => (z.2.1 j).val,z.2.2)) h
  exact e

variable [NeZero n] (A : Config n) (d : Fin 2) (i : Activation.Block n)

theorem finite_index : Finite (Index A d i m) := by
  let Z := fun p : Index A d i m => localSample i p.property.choose
  let C := fun p => (p.val.2,tally (Z p) (start i) (stop i),
    fun j => finiteCode (cell A) (lower A.E i j) (upper A.E i j) (Z p))
  apply Finite.of_injective C
  intro p q he
  have e : transport A d i (Z p) = transport A d i (Z q) := by
    unfold transport
    split
    · have eq : binCount (Z p) (start i) (stop i) = binCount (Z q) (start i) (stop i) :=
        congrArg (fun z => z.2.1.val) he
      unfold Broad.choose
      rw [eq]
    apply Rule.transport_code (layout i)
    intro j
    exact recover (congrArg (fun z => z.2.2 j) he)
  have hd (r : Index A d i m) : transport A d i (Z r) = r.val.1 :=
    (data A d i r r.property.choose_spec).2.2.2
  rw [hd,hd] at e
  exact Subtype.ext (Prod.ext e (congrArg Prod.fst he))

theorem meas : Measurable (weighted (m:=m) A d i) := by
  unfold weighted DistanceCutoff.div
  apply Measurable.div _ DistanceCutoff.joint_lip.continuous.measurable
  apply Finset.measurable_fun_sum
  intro j _
  exact (ContinuousLinearMap.apply ℝ ℝ (DistanceCutoff.axis j)).continuous.measurable.comp
    (measurable_fderiv ℝ _)

theorem bounded_region (p : Index A d i m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X ∈ domain A d i p, ‖weighted A d i X‖ ≤ B := by
  let w := fun y => jointDensity y • p.val.1.speed p.val.2 y
  have hw : LocallyLipschitz w := DistanceCutoff.product DistanceCutoff.joint_lip
    (DistanceCutoff.speed_lip _ _)
  have h (j : Fin m) : ∃ C : ℝ≥0, LipschitzOnWith C (fun y => w y j)
      (Metric.closedBall (0 : Sample m) 2) :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
      ((LipschitzWith.eval j).locallyLipschitz.comp hw).locallyLipschitzOn
  choose C hC using h
  refine ⟨(∑ j, (C j : ℝ)*‖DistanceCutoff.axis j‖)/(1/2)^m,by positivity,?_⟩
  intro X hx
  have he : (1/2:ℝ)^m ≤ jointDensity X := by
    calc
      _ = ∏ _ : Fin m, (1/2:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun j _ => by
        unfold density
        linarith [((data A d i p hx).1 j).1]
  rw [weighted_eq A d i p hx,divergence,norm_div,Real.norm_eq_abs (jointDensity X),
    abs_of_pos (density_pos A d i p hx)]
  refine div_le_div₀ (by positivity) ?_ (by positivity) he
  unfold DistanceCutoff.div
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  have hm : Metric.closedBall (0 : Sample m) 2 ∈ 𝓝 X :=
    Metric.closedBall_mem_nhds_of_mem (by rw [Metric.mem_ball,dist_zero_right]; linarith [norm_le A d i hx])
  exact ((fderiv ℝ (fun y => w y j) X).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzOn ℝ hm (hC j)) (norm_nonneg _))

theorem bounded : ∃ B : ℝ, ∀ᵐ X ∂iid m, ‖weighted A d i X‖ ≤ B := by
  let := @Fintype.ofFinite (Index A d i m) (finite_index A d i)
  choose B hb hB using bounded_region (m:=m) A d i
  refine ⟨∑ p, B p,?_⟩
  filter_upwards [union_ae (m:=m) A d i] with X hx
  obtain ⟨p,hp⟩ := mem_iUnion.mp hx
  exact (hB p X hp).trans (Finset.single_le_sum (fun q _ => hb q) (Finset.mem_univ p))

theorem integrable : Integrable (weighted A d i) (iid m) := by
  obtain ⟨B,hB⟩ := bounded (m:=m) A d i
  exact Integrable.of_bound (meas A d i).aestronglyMeasurable B hB

theorem square : Integrable (fun X => weighted A d i X ^ 2) (iid m) := by
  obtain ⟨B,hB⟩ := bounded (m:=m) A d i
  exact Integrable.of_bound ((meas A d i).pow_const 2).aestronglyMeasurable (B^2)
    (hB.mono fun X hx => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx _)

def moment (m : ℕ) := ∫ X, weighted A d i X ^ 2 ∂iid m

theorem flux_moment {L τ : ℝ} (hl : 0 < L) (hu : τ ≤ 1) :
    Flux A d i m τ (L/2 + moment A d i m * (2/L)) := by
  intro g hg hb t ht
  apply (flux A d i hu (integrable A d i) g hg hb t ht).trans
  have hh := square (m:=m) A d i
  have he : (∫ _ : Sample m, L/2 ∂iid m) = L/2 := by simp
  unfold moment
  rw [← he,← integral_mul_const,← integral_add (integrable_const _) (hh.mul_const _),
    ← integral_const_mul]
  apply integral_mono ((integrable A d i).abs.const_mul _)
    ((integrable_const _).add (hh.mul_const _))
  intro X
  simp only [Pi.add_apply]
  field_simp
  nlinarith [sq_nonneg (L-2*|weighted A d i X|),sq_abs (weighted A d i X)]

omit [NeZero n] in
theorem weights (n : ℕ) : HasSum (fun m => MotionTest.weight n m) 1 := by
  simpa using mixture (n:=n) (f:=fun _ => (1:ℝ)) measurable_const (by simp)

theorem average {b L τ : ℝ} (hl : 0 < L) (hu : τ ≤ 1)
    (hs : HasSum (fun m => MotionTest.weight n m * moment A d i m) b)
    (hb : 4*b ≤ L^2) :
    ∃ (B : ℕ → ℝ) (r : ℝ), (∀ m, Flux A d i m τ (B m)) ∧
      HasSum (fun m => MotionTest.weight n m * B m) r ∧ r ≤ L := by
  refine ⟨_,_,fun m => flux_moment (m:=m) A d i hl hu,
    (((weights n).mul_right (L/2)).add (hs.mul_right (2/L))).congr_fun ?_,?_⟩
  · intro m
    ring
  field_simp
  linarith

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.Tuning
open Rate PoissonGrid Broad MeasureTheory MotionTest.Choices
variable {c M : ℝ} (T : Tuning c M)

def MomentBudget : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (h : Scale n T.E)
    (ne : (MergePrice.mesh n T.V T.W M T.γ).Nonempty) d i, ∃ b : ℝ,
      HasSum (fun m => MotionTest.weight n m * moment (config h T.D T.C T.P ne) d i m) b ∧
        4*b ≤ (n:ℝ)^(9/100:ℝ)

theorem flux_of_moment (hs : T.MomentBudget) : T.FluxBudget := by
  filter_upwards [hs,tendsto_natCast_atTop_atTop.eventually_ge_atTop (1:ℝ)] with n hn hu
  intro inst h ne d i
  obtain ⟨b,hb,hL⟩ := hn h ne d i
  have hp : (0:ℝ) < n := by linarith
  have ht : duration n ≤ 1 := by
    rw [duration,one_div]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu (by norm_num))
  apply average _ _ _ (by positivity) ht hb
  rw [← Real.rpow_mul_natCast hp.le]
  norm_num
  exact hL

theorem of_moment (hc : 0 < c) (hcM : c ≤ M) (hs : T.MomentBudget) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) :=
  T.of_flux hc hcM (T.flux_of_moment hs)

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.Tuning
