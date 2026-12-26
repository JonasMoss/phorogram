module

public import PseudoRegular.Entropy
public import Count.Atoms
public import Count.Mixture
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! Union bound and conditioning for the rounded sampling tests. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot

theorem packed_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {D k : ℕ} {E : Set Ω} {B : Finset Code → Set Ω} {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ w ∈ E, ∃ S, Packed D S ∧ S.card ≤ k ∧ w ∈ B S)
    (hp : ∀ S, Packed D S → S.card ≤ k → μ.real (B S) ≤ b) :
    μ.real E ≤ netSize D k * b := by
  classical
  let A (j : ℕ) := (net_count D j).1.toFinset
  have ha (j S) : S ∈ A j ↔ Packed D S ∧ S.card = j := (net_count D j).1.mem_toFinset
  unfold netSize
  rw [Finset.sum_mul]
  refine (measureReal_mono (s₂ := ⋃ j ∈ Finset.range (k+1), ⋃ S ∈ A j, B S) ?_ (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum ?_))
  · intro w hw
    obtain ⟨S,hs,hk,hw'⟩ := hc w hw
    exact mem_iUnion₂.mpr ⟨S.card,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
      mem_iUnion₂.mpr ⟨S,(ha _ _).mpr ⟨hs,rfl⟩,hw'⟩⟩
  · intro j hj
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ b (fun S hs => hp S ((ha j S).mp hs).1
        (((ha j S).mp hs).2.trans_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))).trans ?_)
    rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hb
    have h := (net_count D j).2
    rw [ncard_eq_toFinset_card _ (net_count D j).1] at h
    exact_mod_cast h

theorem condition_outer :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ), 0 < n →
      ∀ E : Set Batch, (iidLaw μ n).real (draw n ⁻¹' E) ≤ C * √n * (poissonSample μ n).real E := by
  obtain ⟨C,hC,h⟩ := poisson_atom_bounds
  refine ⟨C,hC,?_⟩
  intro μ _ n hn E
  let P := poissonSample μ (n:ℝ≥0)
  let F := toMeasurable P E
  have hf : MeasurableSet F := measurableSet_toMeasurable _ _
  have hc : 0 < C := by linarith
  calc
    _ ≤ (iidLaw μ n).real (draw n ⁻¹' F) := measureReal_mono (preimage_mono (subset_toMeasurable _ _))
    _ ≤ C * √n * (poissonMeasure (n:ℝ≥0)).real {n} * (iidLaw μ n).real (draw n ⁻¹' F) :=
      le_mul_of_one_le_left measureReal_nonneg (h n hn).1
    _ = C * √n * P.real (F ∩ {w | w.1 = n}) := by
      rw [mul_assoc,poissonSample_event hf]
    _ ≤ C * √n * P.real F := mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (by positivity)
    _ = _ := by simp only [measureReal_def,F,measure_toMeasurable,P]


/-- A failure located at a specific rounded configuration. No measurability
of the search over all real placements within that configuration is needed. -/
def codeFailure (f : ℝ → ℝ) (n D : ℕ) (a ε : ℝ) (S : Finset Code) : Set Batch :=
  {w | ∃ (X : Fin n → ℝ) (R : Bins) (d : ℝ × ℝ → ℝ) (m : ℝ × ℝ → ℕ),
    draw n X = w ∧ FreePartition R ∧
    (∀ e ∈ R, a ≤ scale n * d e) ∧ (∀ e ∈ R, m e * d e ≤ width e) ∧
    (R.filter fun e => 0 < m e).image (fun e => encode D e.1 (d e) (m e)) = S ∧
    ε < |∑ e ∈ R, ∑ j ∈ Finset.range (m e), sampleGap f X (tile e.1 (d e) j)|}

theorem failure_union {f : ℝ → ℝ} {k n D : ℕ} {a ε b : ℝ} (hn : 0 < n) (hd : 0 < D)
    (ha : scale n / D ≤ a) (hb : 0 ≤ b) [IsProbabilityMeasure (densLaw f)]
    (hp : ∀ S, Packed D S → S.card ≤ k →
      (poissonSample (densLaw f) n).real (codeFailure f n D a ε S) ≤ b) :
    (poissonSample (densLaw f) n).real
      (draw n '' {X | ¬ SamplingTest f X k a ε}) ≤ netSize D k * b := by
  refine packed_union hb ?_ hp
  rintro _ ⟨X,hX,rfl⟩
  change ¬ SamplingTest f X k a ε at hX
  unfold SamplingTest at hX
  push Not at hX
  obtain ⟨R,hr,hk,d,m,hw,hm,hbad⟩ := hX
  have hmin (e) (he : e ∈ R) : 1/(D:ℝ) ≤ d e := by
    apply le_of_mul_le_mul_left _ (scale_pos hn)
    rw [← mul_div_assoc,mul_one]
    exact ha.trans (hw e he)
  have h := net_cover hd hr hk hmin hm
  exact ⟨_,h.1,h.2.1,X,R,d,m,rfl,hr,hw,hm,rfl,hbad⟩

theorem scale_summable {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ => √n * exp (-(c * scale n)) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 9 c hc).comp scale_limit
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_nat_pow_inv (p := 2)).mpr one_lt_two) ?_
  filter_upwards [ht.eventually_le_const zero_lt_one, eventually_ge_atTop 1] with n h hn
  change scale n ^ (9:ℝ) * exp (-c * scale n) ≤ 1 at h
  rw [show (9:ℝ) = ((3*3:ℕ):ℝ) by norm_num,Real.rpow_natCast,pow_mul,scale_cube,neg_mul] at h
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (by positivity),← one_div,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n,show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith⟩)
    (show 0 ≤ (n:ℝ)^2 * exp (-(c * scale n)) by positivity)]


/-- Uniform exponential decay for each rounded configuration suffices.
The constants and mesh can depend on the (fixed) tolerance. -/
def CodeTails (f : ℝ → ℝ) (K : ℕ → ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ (D : ℕ → ℕ) (C A c : ℝ), 0 < C ∧ 0 ≤ A ∧ 0 < c ∧
    ∀ᶠ n in atTop, 0 < D n ∧ scale n / D n ≤ a ∧ (D n:ℝ)+1 ≤ C * scale n ∧
      ∀ S, Packed (D n) S → S.card ≤ K n →
        (poissonSample (densLaw f) n).real (codeFailure f n (D n) a a S) ≤
          A * exp (-(c * scale n))

theorem summableTests_of_codeTails {f : ℝ → ℝ} {K : ℕ → ℕ}
    (h : H1Density f) (hk : Subcritical K) (hp : CodeTails f K) : SummableTests f K := by
  have : IsProbabilityMeasure (densLaw f) := by rw [← h.law_ext]; exact h.dens.prob
  intro j
  let a := 1/((j:ℝ)+1)
  let E (n : ℕ) := {X : Fin n → ℝ | ¬ SamplingTest f X (K n) a a}
  obtain ⟨D,C,A,c,hC,hA,hc,hd⟩ := hp a (by unfold a; positivity)
  obtain ⟨B,hB,hcond⟩ := condition_outer
  have hb : 0 < B := by linarith
  have hc' : 0 < c/2 := by positivity
  have he := net_entropy (D := D) hk hC (hd.mono fun _ t => t.2.2.1) hc'
  have hs : Summable fun n => (sampleLaw f n).real (E n) := by
    refine Summable.of_norm_bounded_eventually_nat ((scale_summable hc').mul_left (B*A)) ?_
    filter_upwards [hd,he,eventually_gt_atTop 0] with n ht hen hn
    obtain ⟨hD,ha,_,hu⟩ := ht
    have hu' := failure_union hn hD ha (mul_nonneg hA (exp_pos _).le) hu
    rw [Real.norm_of_nonneg measureReal_nonneg]
    calc
      _ ≤ (sampleLaw f n).real (draw n ⁻¹' (draw n '' E n)) :=
        measureReal_mono (subset_preimage_image _ _)
      _ ≤ _ := hcond (densLaw f) n hn (draw n '' E n)
      _ ≤ B * √n * (exp (c/2 * scale n) * (A * exp (-(c * scale n)))) :=
        mul_le_mul_of_nonneg_left (hu'.trans (mul_le_mul_of_nonneg_right hen (by positivity)))
          (by positivity)
      _ = _ := by
        rw [mul_left_comm (exp _) A,← exp_add,show c/2 * scale n + -(c * scale n) =
          -(c/2 * scale n) by ring]
        ring
  have hh := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg (μ := sampleLaw f n)
    (s := E n)) hs
  change ∑' n, sampleLaw f n (E n) ≠ ⊤
  have heq (n) : sampleLaw f n (E n) = ENNReal.ofReal ((sampleLaw f n).real (E n)) :=
    (ofReal_measureReal (measure_ne_top _ _)).symm
  rw [tsum_congr heq,← hh]
  exact ENNReal.ofReal_ne_top

end OracleCount.PseudoRegular
