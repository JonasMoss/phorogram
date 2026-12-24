module

public import SlopeRule.CapSharp
public import FrequencyRule.Rule

/-! # The rule with the cosine slope

`adaptive_sharp`: one measurable rule, which does not know the density, takes the slope of the
cosine series with about n^{1/6} frequencies, bounds the bins by `dataWidth` and minimizes the
criterion over all such partitions. Its scaled risk tends to the limit of the oracle risk for every
density in H¹[0,1]. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {f : ℝ → ℝ} {n m : ℕ} {X : Fin n → ℝ} {B : Bins} {w τ : ℝ}

/-- The cosine slope is consistent. -/
theorem cosSlope_consistent (h : H1Density f) : ∃ E : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
    (∀ᶠ n in atTop, ∀ X, sqDist (cosSlope (lowFreq n) X) (deriv f) ≤ E n X) ∧
    (∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n)) ∧
    Tendsto (fun n => ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0) := by
  have hp := sampleLaw_prob h
  let R (n : ℕ) := sqDist (lowSlope (lowFreq n) f) (deriv f)
  have hi {n : ℕ} (hn : 1 ≤ n) : Integrable (fun X => 2 * slopeNoise (n := n) (lowFreq n) f X)
      (sampleLaw f n) := (lowNoise h hn).1.const_mul 2
  refine ⟨fun n X => 2 * slopeNoise (lowFreq n) f X + 2 * R n, Eventually.of_forall fun n X => ?_,
    ?_, ?_⟩
  · have hc : MemLp (cosSlope (lowFreq n) X) 2 unitVol := sinePoly_memLp _ _
    have hs : MemLp (lowSlope (lowFreq n) f) 2 unitVol := sinePoly_memLp _ _
    have h1 := sqDist_tri hc hs (deriv_memLp h)
    have h3 : sqDist (cosSlope (lowFreq n) X) (lowSlope (lowFreq n) f) =
        slopeNoise (lowFreq n) f X := by
      rw [cosSlope_dist le_rfl, midTrue, Finset.Ioc_self, Finset.sum_empty, add_zero]
    rwa [h3] at h1
  · filter_upwards [eventually_ge_atTop 1] with n hn using (hi hn).add (integrable_const _)
  · have h1 : Tendsto (fun n : ℕ => 40 * (cbrt n)⁻¹ + 2 * R n) atTop (𝓝 0) := by
      have := (FrequencyRule.cbrt_tendsto.inv_tendsto_atTop.const_mul 40).add
        (((lowSlope_tendsto h).comp lowFreq_tendsto).const_mul 2)
      simp only [mul_zero, add_zero] at this
      exact this
    refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun X => ?_) ?_ h1
    · have h1 := slopeNoise_nonneg (lowFreq n) f X
      have h2 : 0 ≤ R n := sqDist_nonneg _ _
      change 0 ≤ 2 * slopeNoise (lowFreq n) f X + 2 * R n
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [integral_add (hi hn) (integrable_const _), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      have := (lowNoise h hn).2
      rw [div_eq_mul_inv] at this
      linarith

/-! ### The criterion as a finite sum -/

/-- The criterion with the cosine slope, from the masses and the knots. -/
def cosCrit {n : ℕ} (X : Fin n → ℝ) (m : ℕ) (B : Bins) : ℝ :=
  (∑ e ∈ B, sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1)) - 2 * ∑ k ∈ Finset.Icc 1 m,
    empCoef X k * ((∑ e ∈ B, sampleMass X e.1 e.2 / (e.2 - e.1) *
      (prim (cosB k) e.2 - prim (cosB k) e.1)) - empCoef X k)

theorem cosCrit_eq (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B) (m : ℕ) :
    slopeCrit X (cosSlope m X) B = cosCrit X m B := by
  have hg := gap_memLp hB X
  have key (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
      ∫ x in (0:ℝ)..1, gapF X B x * (-(Real.pi * k) * empCoef X k * sinB k x) =
        empCoef X k * (coef (histogram X B) k - empCoef X k) := by
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    have hd : deriv (cosB k) = fun x => -(Real.pi * k) * sinB k x :=
      funext fun x => (cosB_deriv hk0 x).deriv
    have hc : ContDiff ℝ 1 (cosB k) := contDiff_one_iff_deriv.mpr
      ⟨fun x => (cosB_deriv hk0 x).differentiableAt, by rw [hd]; fun_prop⟩
    have h1 := gap_parts_ac hn hX hB hc.contDiffOn.absolutelyContinuousOnInterval
    rw [hd] at h1
    change coef (histogram X B) k - empCoef X k = _ at h1
    rw [h1, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have hs : ∫ x in (0:ℝ)..1, gapF X B x * cosSlope m X x = ∑ k ∈ Finset.Icc 1 m,
      empCoef X k * (coef (histogram X B) k - empCoef X k) := by
    rw [← Finset.sum_congr rfl key, ← intervalIntegral.integral_finsetSum fun k _ =>
      FrequencyRule.mul_int hg (FrequencyRule.cont_memLp (by fun_prop))]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [cosSlope, sinePoly, Finset.mul_sum]
  rw [slopeCrit, hs, cosCrit, histogram_sq hB]
  simp_rw [coef_histogram hB]

theorem measurable_empCoef (n k : ℕ) : Measurable fun X : Fin n → ℝ => empCoef X k := by
  have : Continuous fun X : Fin n → ℝ => empCoef X k := by unfold empCoef; fun_prop
  exact this.measurable

theorem measurable_cosCrit (n m : ℕ) (B : Bins) :
    Measurable fun X : Fin n → ℝ => cosCrit X m B := by
  have hs (e : ℝ × ℝ) := measurable_sampleMass n e.1 e.2
  have he := measurable_empCoef n
  exact (Finset.measurable_sum _ fun e _ => ((hs e).pow_const 2).div_const _).sub
    ((Finset.measurable_sum _ fun k _ => (he k).mul ((Finset.measurable_sum _ fun e _ =>
      ((hs e).div_const _).mul_const _).sub (he k))).const_mul _)

/-- Bessel's inequality bounds the criterion below. -/
theorem cosCrit_nonneg (hB : FreePartition B) (X : Fin n → ℝ) (m : ℕ) : 0 ≤ cosCrit X m B := by
  have h1 := ortho_bessel (s := Finset.Icc 1 m) (fun k _ => cosB_cont k)
    (fun j _ k _ => cosB_ortho j k) (histogram_memLp X B)
  rw [histogram_sq hB] at h1
  change ∑ k ∈ Finset.Icc 1 m, coef (histogram X B) k ^ 2 ≤ _ at h1
  simp_rw [cosCrit, ← coef_histogram hB]
  have h2 : 0 ≤ ∑ k ∈ Finset.Icc 1 m, (coef (histogram X B) k ^ 2 -
      2 * (empCoef X k * (coef (histogram X B) k - empCoef X k))) := by
    refine Finset.sum_nonneg fun k _ => ?_
    nlinarith [sq_nonneg (coef (histogram X B) k - empCoef X k), sq_nonneg (empCoef X k)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  linarith

/-- Rounding the knots costs little. -/
theorem cos_round (hw : 0 < w) (hB : FrequencyRule.Short w B) (X : Fin n → ℝ) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ C, FrequencyRule.Short w C ∧
      (↑C : Set (ℝ × ℝ)) ⊆ knotSet w ×ˢ knotSet w ∧ cosCrit X m C < cosCrit X m B + ε := by
  have ht (e : ℝ × ℝ) (he : e ∈ B) : Tendsto (fun G => FrequencyRule.round w G e.2 -
      FrequencyRule.round w G e.1) atTop (𝓝 (e.2 - e.1)) :=
    (round_tendsto hw _).sub (round_tendsto hw _)
  have hne (e : ℝ × ℝ) (he : e ∈ B) : e.2 - e.1 ≠ 0 := (sub_pos.mpr (hB.1.proper e he).2.1).ne'
  have hφ (k : ℕ) (x : ℝ) : Tendsto (fun G => prim (cosB k) (FrequencyRule.round w G x)) atTop
      (𝓝 (prim (cosB k) x)) := ((prim_cont (cosB_cont k)).tendsto x).comp (round_tendsto hw x)
  have h1 : Tendsto (fun G : ℕ =>
      (∑ e ∈ B, sampleMass X e.1 e.2 ^ 2 /
        (FrequencyRule.round w G e.2 - FrequencyRule.round w G e.1)) -
      2 * ∑ k ∈ Finset.Icc 1 m, empCoef X k * ((∑ e ∈ B,
        sampleMass X e.1 e.2 / (FrequencyRule.round w G e.2 - FrequencyRule.round w G e.1) *
        (prim (cosB k) (FrequencyRule.round w G e.2) -
          prim (cosB k) (FrequencyRule.round w G e.1))) - empCoef X k)) atTop
      (𝓝 (cosCrit X m B)) := by
    refine (tendsto_finsetSum _ fun e he => tendsto_const_nhds.div (ht e he) (hne e he)).sub
      ((tendsto_finsetSum _ fun k _ => ((tendsto_finsetSum _ fun e he => ?_).sub
        tendsto_const_nhds).const_mul _).const_mul _)
    exact (tendsto_const_nhds.div (ht e he) (hne e he)).mul ((hφ k _).sub (hφ k _))
  obtain ⟨G, h2, h3, hG⟩ := ((h1.eventually_lt_const (lt_add_of_pos_right _ hε)).and
    ((mass_round hw hB.1 X).and (eventually_gt_atTop 0))).exists
  have hp := fun e he => (h3 e he).1
  have hi := (image_partition (round_mono hw hG) (round_zero hw hG) (round_one hw hG)
    (round_le hw hG) hB.1 hp).2
  refine ⟨_, hB.round hw hG hp, ?_, ?_⟩
  · intro a ha
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨round_mem _ _ _, round_mem _ _ _⟩
  · refine lt_of_eq_of_lt ?_ h2
    rw [cosCrit, Finset.sum_image hi]
    refine congrArg₂ (fun a b => a - 2 * b) (Finset.sum_congr rfl fun e he => ?_)
      (Finset.sum_congr rfl fun k _ => ?_)
    · simp only [Prod.map_fst, Prod.map_snd, (h3 e he).2]
    · rw [Finset.sum_image hi]
      refine congrArg (fun a => empCoef X k * (a - empCoef X k)) (Finset.sum_congr rfl fun e he => ?_)
      simp only [Prod.map_fst, Prod.map_snd, (h3 e he).2]

/-- A measurable near minimizer over the partitions with bins of length at most w. -/
theorem exists_cosFit (hw : 0 < w) (hne : ∃ C, FrequencyRule.Short w C) (hτ : 0 < τ) (n m : ℕ) :
    ∃ B : (Fin n → ℝ) → Bins, CountableRule B ∧ ∀ X, FrequencyRule.Short w (B X) ∧
      ∀ C, FrequencyRule.Short w C → cosCrit X m (B X) ≤ cosCrit X m C + τ := by
  classical
  let F : Set Bins := {C | (↑C : Set (ℝ × ℝ)) ⊆ knotSet w ×ˢ knotSet w ∧ FrequencyRule.Short w C}
  have hF : F.Countable := (finsets_countable
    ((knotSet_countable w).prod (knotSet_countable w))).mono fun _ h => h.1
  have := hF.to_subtype
  have : Nonempty F := by
    obtain ⟨C, hC⟩ := hne
    obtain ⟨C', h1, h2, -⟩ := cos_round hw hC (fun _ : Fin 0 => 0) 0 one_pos
    exact ⟨⟨C', h2, h1⟩⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat F
  let I (X : Fin n → ℝ) : ℝ := ⨅ C : F, cosCrit X m C.val
  have hI : Measurable I := Measurable.iInf fun C => measurable_cosCrit n m C.val
  have hb (X : Fin n → ℝ) : BddBelow (range fun C : F => cosCrit X m C.val) :=
    ⟨0, by rintro _ ⟨C, rfl⟩; exact cosCrit_nonneg C.2.2.1 X m⟩
  have hex (X : Fin n → ℝ) : ∃ k, cosCrit X m (u k).val < I X + τ/2 := by
    obtain ⟨C, hC⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (I X) (half_pos hτ))
    obtain ⟨k, rfl⟩ := hu C
    exact ⟨k, hC⟩
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun k =>
    measurableSet_lt (measurable_cosCrit n m (u k).val) (hI.add_const _)
  refine ⟨fun X => (u (Nat.find (hex X))).val, ⟨?_, fun b => ?_⟩, fun X =>
    ⟨(u _).2.2, fun C hC => ?_⟩⟩
  · refine (countable_range fun k => (u k).val).mono ?_
    rintro _ ⟨X, rfl⟩; exact ⟨_, rfl⟩
  · exact hN (MeasurableSet.of_discrete (s := {k | (u k).val = b}))
  · obtain ⟨C', h1, h2, h3⟩ := cos_round hw hC X m (half_pos hτ)
    have h4 : I X ≤ cosCrit X m C' := ciInf_le (hb X) ⟨C', h2, h1⟩
    linarith [Nat.find_spec (hex X)]

theorem measurable_capLevel (n : ℕ) :
    Measurable fun X : Fin n → ℝ => capLevel X (cosSlope (lowFreq n) X) := by
  have h0 (X : Fin n → ℝ) : sqDist (cosSlope (lowFreq n) X) (cosSlope (lowFreq n) X) = 0 := by
    simp [sqDist]
  have h1 : Continuous fun X : Fin n → ℝ => midEnergy (lowFreq n) ⌊cbrt n⌋₊ X := by
    unfold midEnergy pairMean midKer; fun_prop
  have h2 : Measurable fun X : Fin n → ℝ => capScore X (cosSlope (lowFreq n) X) := by
    simp_rw [capScore, h0]
    exact ((h1.measurable.max measurable_const).const_add 0).add_const _
  exact (Measurable.of_discrete (f := Nat.log 2)).comp
    (Nat.measurable_floor.comp (h2.pow_const _))

/-- **One rule for all densities.** The rule B is measurable and does not depend on f. It minimizes,
up to τ n, the criterion with the cosine slope over all partitions with bins of length at most
`dataWidth`. For every density in H¹[0,1] its scaled risk tends to the limit of the oracle risk. -/
theorem adaptive_sharp {a : ℝ} (ha : 1 ≤ a) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ n, 1 ≤ n → ∀ X : Fin n → ℝ, (∀ i, X i ∈ Ico (0:ℝ) 1) →
        SlopeFit X (dataWidth a X (cosSlope (lowFreq n) X)) (cosSlope (lowFreq n) X) (τ n) (B n X)) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        (∀ n, Measurable fun X => histLoss f X (B n X)) ∧
        (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
          (𝓝 (limitRisk f)) := by
  have key (n : ℕ) : ∃ B : (Fin n → ℝ) → Bins, CountableRule B ∧ (1 ≤ n → ∀ X : Fin n → ℝ,
      (∀ i, X i ∈ Ico (0:ℝ) 1) → SlopeFit X (dataWidth a X (cosSlope (lowFreq n) X))
        (cosSlope (lowFreq n) X) (τ n) (B X)) := by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · refine ⟨fun _ => ∅, ⟨(countable_singleton ∅).mono ?_, fun b => .const _⟩, fun h => by omega⟩
      rintro _ ⟨X, rfl⟩; rfl
    have hT := cbrt_ge_one hn
    let L := Nat.log 2 ⌊cbrt n⌋₊ + 1
    let l (X : Fin n → ℝ) : Fin L :=
      ⟨capLevel X (cosSlope (lowFreq n) X), Nat.lt_succ_iff.mpr (capLevel_le hn X _)⟩
    have hl (j : Fin L) : MeasurableSet {X | l X = j} := by
      have e : {X | l X = j} = (fun X => capLevel X (cosSlope (lowFreq n) X)) ⁻¹' {(j:ℕ)} := by
        ext X; simp [l, Fin.ext_iff]
      rw [e]; exact measurable_capLevel n (MeasurableSet.singleton _)
    have h1 (j : Fin L) := exists_cosFit (w := a * 2 ^ (j:ℕ) * (1 / cbrt n)) (by positivity)
      ⟨_, (cbrtBins_short hn).mono (le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ (by norm_num))))⟩ (hτ0 n) n (lowFreq n)
    choose b b1 b2 using h1
    refine ⟨fun X => b (l X) X, select_rule b1 hl, fun _ X hX => ⟨(b2 (l X) X).1, fun C hC => ?_⟩⟩
    rw [cosCrit_eq hn hX (b2 (l X) X).1.1, cosCrit_eq hn hX hC.1]
    exact (b2 (l X) X).2 C hC
  choose B hR hB using key
  refine ⟨B, hB, fun f h => ?_⟩
  have hm (n : ℕ) : Measurable fun X => histLoss f X (B n X) :=
    (hR n).measurable_comp (measurable_histLoss_fixed (by
      have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this))
  obtain ⟨E, e1, e2, e3⟩ := cosSlope_consistent h
  refine ⟨hm, data_cap ha h (s := fun n X => cosSlope (lowFreq n) X) (fun _ _ => sinePoly_memLp _ _)
    e1 e2 e3 hτ hm ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hreg := h.dens.reg n
  rw [h.law_ext] at hreg
  filter_upwards [hreg] with X hr
  exact hB n hn X fun i => Ioo_subset_Ico_self (hr.mem i)

end OracleCount.SlopeRule
