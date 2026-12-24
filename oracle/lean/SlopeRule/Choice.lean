module

public import SlopeRule.Guard
import Mathlib.Tactic

/-! # A measurable rule for every measurable slope

Let s X x be measurable in (X, x). `exists_measurable_fit`: there is a rule B with countably many
values and measurable level sets that minimizes, up to τ, the criterion with the slope s X over the
partitions with bins of length at most `dataWidth a X (s X)`. So the loss of its histogram is
measurable (`fit_measurable`).

By parts, the criterion is a finite sum of masses and of values of the double integral of the slope,
plus a term without B (`slopeCrit_pot`). It is continuous in the knots, so it is enough to minimize
over a countable set of partitions. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {w τ : ℝ} {P u : ℝ → ℝ}

/-! ### Integrals of functions of two variables -/

section joint
variable {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ}

theorem joint_int (hF : Measurable fun p : Ω × ℝ => F p.1 p.2) :
    Measurable fun p : Ω × ℝ => ∫ t in (0:ℝ)..p.2, F p.1 t := by
  have h1 : Measurable fun q : (Ω × ℝ) × ℝ => (Ioc 0 q.1.2).indicator (F q.1.1) q.2 := by
    classical
    simp only [indicator_apply, mem_Ioc]
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)))
      (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have h2 : Measurable fun q : (Ω × ℝ) × ℝ => (Ioc q.1.2 0).indicator (F q.1.1) q.2 := by
    classical
    simp only [indicator_apply, mem_Ioc]
    exact Measurable.ite ((measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
      (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have h3 := (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.sub
    (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert h3 using 1
  funext p
  simp only [Pi.sub_apply]
  rw [intervalIntegral, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]

theorem joint_unit (hF : Measurable fun p : Ω × ℝ => F p.1 p.2) (c : ℝ) :
    Measurable fun X => ∫ t in (0:ℝ)..c, F X t :=
  (joint_int hF).comp (measurable_id.prodMk measurable_const)

end joint

/-! ### The integral of the slope -/

/-- The integral of the slope, constant outside [0,1]. -/
def pot (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, (Ioc (0:ℝ) 1).indicator u t

theorem pot_int (hu : MemLp u 2 unitVol) : Integrable ((Ioc (0:ℝ) 1).indicator u) := by
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  exact (integrable_indicator_iff measurableSet_Ioc).mpr (hu.integrable one_le_two)

theorem pot_cont (hu : MemLp u 2 unitVol) : Continuous (pot u) :=
  intervalIntegral.continuous_primitive (fun _ _ => (pot_int hu).intervalIntegrable) 0

/-- The criterion from the integral P of the slope, without a term that does not depend on B. -/
def potCrit {n : ℕ} (X : Fin n → ℝ) (P : ℝ → ℝ) (B : Bins) : ℝ :=
  (∑ e ∈ B, sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1)) - 2 * ∑ e ∈ B,
    sampleMass X e.1 e.2 / (e.2 - e.1) * (prim P e.2 - prim P e.1)

theorem hist_mul (hB : FreePartition B) (hP : Continuous P) (X : Fin n → ℝ) :
    ∫ x in (0:ℝ)..1, histogram X B x * P x = ∑ e ∈ B, sampleMass X e.1 e.2 / (e.2 - e.1) *
      (prim P e.2 - prim P e.1) := by
  rw [(hB.integrate X (fun c z => c * P z) fun c => by fun_prop).2]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [intervalIntegral.integral_const_mul, prim_sub hP, sampleHeight]

theorem slopeCrit_pot (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B)
    (hu : MemLp u 2 unitVol) :
    slopeCrit X u B = potCrit X (pot u) B + 2 * ((∑ i, pot u (X i)) / n) := by
  have hi : IntervalIntegrable ((Ioc (0:ℝ) 1).indicator u) volume 0 1 :=
    (pot_int hu).intervalIntegrable
  have h1 := gap_parts_ac hn hX hB
    (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have h2 : ∫ x in (0:ℝ)..1, gapF X B x * deriv (pot u) x = ∫ x in (0:ℝ)..1, gapF X B x * u x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hi.ae_hasDerivAt_integral] with x hx hx'
    have h3 := (hx (uIoc_subset_uIcc hx') 0 (by simp)).deriv
    rw [uIoc_of_le zero_le_one] at hx'
    rw [indicator_of_mem hx'] at h3
    change _ * deriv (fun x => ∫ t in (0:ℝ)..x, (Ioc (0:ℝ) 1).indicator u t) x = _
    rw [h3]
  change (∫ x in (0:ℝ)..1, histogram X B x * pot u x) - (∑ i, pot u (X i)) / n =
    ∫ x in (0:ℝ)..1, gapF X B x * deriv (pot u) x at h1
  rw [h2, hist_mul hB (pot_cont hu)] at h1
  rw [slopeCrit, ← h1, histogram_sq hB, potCrit]
  ring

theorem potCrit_ge (hB : FreePartition B) (hP : Continuous P) (X : Fin n → ℝ) :
    -(∫ x in (0:ℝ)..1, P x ^ 2) ≤ potCrit X P B := by
  have i1 := memLp_sq_int (histogram_memLp X B)
  have i2 := FrequencyRule.mul_int (histogram_memLp X B) (FrequencyRule.cont_memLp hP)
  have i3 := memLp_sq_int (FrequencyRule.cont_memLp hP)
  have h1 : 0 ≤ ∫ x in (0:ℝ)..1, (histogram X B x ^ 2 - 2 * (histogram X B x * P x) + P x ^ 2) :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun x => by
      nlinarith [sq_nonneg (histogram X B x - P x)]
  rw [intervalIntegral.integral_add (i1.sub (i2.const_mul 2)) i3,
    intervalIntegral.integral_sub i1 (i2.const_mul 2), intervalIntegral.integral_const_mul,
    histogram_sq hB, hist_mul hB hP] at h1
  rw [potCrit]; linarith

/-- Rounding the knots costs little. -/
theorem pot_round (hw : 0 < w) (hB : FrequencyRule.Short w B) (X : Fin n → ℝ) (hP : Continuous P)
    {ε : ℝ} (hε : 0 < ε) : ∃ C, FrequencyRule.Short w C ∧
      (↑C : Set (ℝ × ℝ)) ⊆ knotSet w ×ˢ knotSet w ∧ potCrit X P C < potCrit X P B + ε := by
  have ht (e : ℝ × ℝ) (he : e ∈ B) : Tendsto (fun G => FrequencyRule.round w G e.2 -
      FrequencyRule.round w G e.1) atTop (𝓝 (e.2 - e.1)) :=
    (round_tendsto hw _).sub (round_tendsto hw _)
  have hne (e : ℝ × ℝ) (he : e ∈ B) : e.2 - e.1 ≠ 0 := (sub_pos.mpr (hB.1.proper e he).2.1).ne'
  have hφ (x : ℝ) : Tendsto (fun G => prim P (FrequencyRule.round w G x)) atTop
      (𝓝 (prim P x)) := ((prim_cont hP).tendsto x).comp (round_tendsto hw x)
  have h1 : Tendsto (fun G : ℕ =>
      (∑ e ∈ B, sampleMass X e.1 e.2 ^ 2 /
        (FrequencyRule.round w G e.2 - FrequencyRule.round w G e.1)) - 2 * ∑ e ∈ B,
        sampleMass X e.1 e.2 / (FrequencyRule.round w G e.2 - FrequencyRule.round w G e.1) *
        (prim P (FrequencyRule.round w G e.2) - prim P (FrequencyRule.round w G e.1))) atTop
      (𝓝 (potCrit X P B)) :=
    (tendsto_finsetSum _ fun e he => tendsto_const_nhds.div (ht e he) (hne e he)).sub
      ((tendsto_finsetSum _ fun e he =>
        (tendsto_const_nhds.div (ht e he) (hne e he)).mul ((hφ _).sub (hφ _))).const_mul _)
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
    rw [potCrit, Finset.sum_image hi, Finset.sum_image hi]
    refine congrArg₂ (fun a b => a - 2 * b) (Finset.sum_congr rfl fun e he => ?_)
      (Finset.sum_congr rfl fun e he => ?_) <;>
    simp only [Prod.map_fst, Prod.map_snd, (h3 e he).2]

/-! ### The choice -/

variable {s : (Fin n → ℝ) → ℝ → ℝ}

theorem measurable_potCrit (hs : Measurable fun p : (Fin n → ℝ) × ℝ => s p.1 p.2) (B : Bins) :
    Measurable fun X : Fin n → ℝ => potCrit X (pot (s X)) B := by
  have h1 (e : ℝ × ℝ) := measurable_sampleMass n e.1 e.2
  have h2 : Measurable fun p : (Fin n → ℝ) × ℝ => (Ioc (0:ℝ) 1).indicator (s p.1) p.2 := by
    classical
    simp only [indicator_apply]
    exact Measurable.ite (measurable_snd measurableSet_Ioc) hs measurable_const
  have h3 (c : ℝ) : Measurable fun X : Fin n → ℝ => prim (pot (s X)) c :=
    joint_unit (F := fun X => pot (s X))
      (joint_int (F := fun X => (Ioc (0:ℝ) 1).indicator (s X)) h2) c
  exact (Finset.measurable_fun_sum _ fun e _ => ((h1 e).pow_const 2).div_const _).sub
    ((Finset.measurable_fun_sum _ fun e _ => ((h1 e).div_const _).mul
      ((h3 _).sub (h3 _))).const_mul _)

/-- A measurable near minimizer over the partitions with bins of length at most w. -/
theorem exists_potFit (hs : Measurable fun p : (Fin n → ℝ) × ℝ => s p.1 p.2)
    (hL : ∀ X, MemLp (s X) 2 unitVol) (hw : 0 < w) (hne : ∃ C, FrequencyRule.Short w C)
    (hτ : 0 < τ) :
    ∃ B : (Fin n → ℝ) → Bins, CountableRule B ∧ ∀ X, FrequencyRule.Short w (B X) ∧
      ∀ C, FrequencyRule.Short w C → potCrit X (pot (s X)) (B X) ≤ potCrit X (pot (s X)) C + τ := by
  classical
  let F : Set Bins := {C | (↑C : Set (ℝ × ℝ)) ⊆ knotSet w ×ˢ knotSet w ∧ FrequencyRule.Short w C}
  have hF : F.Countable := (finsets_countable
    ((knotSet_countable w).prod (knotSet_countable w))).mono fun _ h => h.1
  have := hF.to_subtype
  have : Nonempty F := by
    obtain ⟨C, hC⟩ := hne
    obtain ⟨C', h1, h2, -⟩ := pot_round hw hC (fun _ : Fin 0 => 0) (P := fun _ => 0)
      continuous_const one_pos
    exact ⟨⟨C', h2, h1⟩⟩
  obtain ⟨q, hq⟩ := exists_surjective_nat F
  let c (X : Fin n → ℝ) (C : Bins) : ℝ := potCrit X (pot (s X)) C
  have hc (C : Bins) : Measurable fun X => c X C := measurable_potCrit hs C
  let I (X : Fin n → ℝ) : ℝ := ⨅ C : F, c X C.val
  have hI : Measurable I := Measurable.iInf fun C => hc C.val
  have hb (X : Fin n → ℝ) : BddBelow (range fun C : F => c X C.val) :=
    ⟨_, by rintro _ ⟨C, rfl⟩; exact potCrit_ge C.2.2.1 (pot_cont (hL X)) X⟩
  have hex (X : Fin n → ℝ) : ∃ k, c X (q k).val < I X + τ/2 := by
    obtain ⟨C, hC⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (I X) (half_pos hτ))
    obtain ⟨k, rfl⟩ := hq C
    exact ⟨k, hC⟩
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun k =>
    measurableSet_lt (hc (q k).val) (hI.add_const _)
  refine ⟨fun X => (q (Nat.find (hex X))).val, ⟨?_, fun b => ?_⟩, fun X =>
    ⟨(q _).2.2, fun C hC => ?_⟩⟩
  · refine (countable_range fun k => (q k).val).mono ?_
    rintro _ ⟨X, rfl⟩; exact ⟨_, rfl⟩
  · exact hN (MeasurableSet.of_discrete (s := {k | (q k).val = b}))
  · obtain ⟨C', h1, h2, h3⟩ := pot_round hw hC X (pot_cont (hL X)) (half_pos hτ)
    have h4 : I X ≤ c X C' := ciInf_le (hb X) ⟨C', h2, h1⟩
    have h5 : c X (q (Nat.find (hex X))).val < I X + τ/2 := Nat.find_spec (hex X)
    change c X C' < c X C + τ/2 at h3
    change c X _ ≤ c X C + τ
    linarith

theorem cosSlope_joint (n m : ℕ) :
    Measurable fun p : (Fin n → ℝ) × ℝ => cosSlope m p.1 p.2 := by
  have : Continuous fun p : (Fin n → ℝ) × ℝ => cosSlope m p.1 p.2 := by
    unfold cosSlope sinePoly empCoef; fun_prop
  exact this.measurable

theorem sqDist_measurable (hs : Measurable fun p : (Fin n → ℝ) × ℝ => s p.1 p.2) (m : ℕ) :
    Measurable fun X => sqDist (s X) (cosSlope m X) :=
  joint_unit (F := fun X x => (s X x - cosSlope m X x)^2)
    ((hs.sub (cosSlope_joint n m)).pow_const 2) 1

theorem measurable_capLevel' (hs : Measurable fun p : (Fin n → ℝ) × ℝ => s p.1 p.2) :
    Measurable fun X : Fin n → ℝ => capLevel X (s X) := by
  have h1 : Continuous fun X : Fin n → ℝ => midEnergy (lowFreq n) ⌊cbrt n⌋₊ X := by
    unfold midEnergy pairMean midKer; fun_prop
  have h2 : Measurable fun X : Fin n → ℝ => capScore X (s X) :=
    ((sqDist_measurable hs _).add (h1.measurable.max measurable_const)).add_const _
  exact (Measurable.of_discrete (f := Nat.log 2)).comp
    (Nat.measurable_floor.comp (h2.pow_const _))

/-- **A measurable near minimizer**, with the bound on the bins from the sample. -/
theorem exists_measurable_fit {a : ℝ} (ha : 1 ≤ a) (hn : 1 ≤ n) (hs : Measurable fun p : (Fin n → ℝ) × ℝ => s p.1 p.2)
    (hL : ∀ X, MemLp (s X) 2 unitVol) (hτ : 0 < τ) :
    ∃ B : (Fin n → ℝ) → Bins, CountableRule B ∧ ∀ X, (∀ i, X i ∈ Ico (0:ℝ) 1) →
      SlopeFit X (dataWidth a X (s X)) (s X) τ (B X) := by
  have hT := cbrt_ge_one hn
  let L := Nat.log 2 ⌊cbrt n⌋₊ + 1
  let l (X : Fin n → ℝ) : Fin L := ⟨capLevel X (s X), Nat.lt_succ_iff.mpr (capLevel_le hn X _)⟩
  have hl (j : Fin L) : MeasurableSet {X | l X = j} := by
    have e : {X | l X = j} = (fun X => capLevel X (s X)) ⁻¹' {(j:ℕ)} := by
      ext X; simp [l, Fin.ext_iff]
    rw [e]; exact measurable_capLevel' hs (MeasurableSet.singleton _)
  have h1 (j : Fin L) := exists_potFit (w := a * 2 ^ (j:ℕ) * (1 / cbrt n)) hs hL (by positivity)
    ⟨_, (cbrtBins_short hn).mono (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ (by norm_num))))⟩ hτ
  choose b b1 b2 using h1
  refine ⟨fun X => b (l X) X, select_rule b1 hl, fun X hX => ⟨(b2 (l X) X).1, fun C hC => ?_⟩⟩
  rw [slopeCrit_pot hn hX (b2 (l X) X).1.1 (hL X), slopeCrit_pot hn hX hC.1 (hL X)]
  linarith [(b2 (l X) X).2 C hC]

theorem fit_measurable {f : ℝ → ℝ} (h : H1Density f) {B : (Fin n → ℝ) → Bins}
    (hB : CountableRule B) : Measurable fun X => histLoss f X (B X) :=
  hB.measurable_comp (measurable_histLoss_fixed (by
    have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this))

/-- The guarded slope is measurable. -/
theorem guard_joint (hs : Measurable fun p : (Fin n → ℝ) × ℝ => s p.1 p.2) :
    Measurable fun p : (Fin n → ℝ) × ℝ => guard p.1 (s p.1) p.2 := by
  classical
  have e : (fun p : (Fin n → ℝ) × ℝ => guard p.1 (s p.1) p.2) = fun p =>
      if sqDist (s p.1) (cosSlope (lowFreq n) p.1) ≤ 1 then s p.1 p.2
        else cosSlope (lowFreq n) p.1 p.2 := by
    funext p; unfold guard; split_ifs <;> rfl
  rw [e]
  exact Measurable.ite (measurableSet_le ((sqDist_measurable hs _).comp measurable_fst)
    measurable_const) hs (cosSlope_joint n _)

theorem guard_memLp {u : ℝ → ℝ} (hu : MemLp u 2 unitVol) (X : Fin n → ℝ) :
    MemLp (guard X u) 2 unitVol := by
  unfold guard; split_ifs
  · exact hu
  · exact sinePoly_memLp _ _

/-- **One measurable rule.** For measurable slopes s n that do not depend on f there is a measurable
rule that minimizes, up to τ n, the criterion with the guarded slope. For every density in H¹[0,1]
for which s n is consistent in probability, it has the oracle's constant. -/
theorem guarded_rule {a : ℝ} (ha : 1 ≤ a) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n, Measurable fun p : (Fin n → ℝ) × ℝ => s n p.1 p.2)
    (hL : ∀ n X, MemLp (s n X) 2 unitVol) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ n, 1 ≤ n → ∀ X : Fin n → ℝ, (∀ i, X i ∈ Ico (0:ℝ) 1) →
        SlopeFit X (dataWidth a X (guard X (s n X))) (guard X (s n X)) (τ n) (B n X)) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        (∀ n, Measurable fun X => histLoss f X (B n X)) ∧
        ((∀ η : ℝ, 0 < η → Tendsto (fun n =>
            (sampleLaw f n).real {X | η < sqDist (s n X) (deriv f)}) atTop (𝓝 0)) →
          (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
          Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
            (𝓝 (limitRisk f))) := by
  have key (n : ℕ) : ∃ B : (Fin n → ℝ) → Bins, CountableRule B ∧ (1 ≤ n → ∀ X : Fin n → ℝ,
      (∀ i, X i ∈ Ico (0:ℝ) 1) →
        SlopeFit X (dataWidth a X (guard X (s n X))) (guard X (s n X)) (τ n) (B X)) := by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · refine ⟨fun _ => ∅, ⟨(countable_singleton ∅).mono ?_, fun b => .const _⟩, fun h => by omega⟩
      rintro _ ⟨X, rfl⟩; rfl
    · obtain ⟨B, h1, h2⟩ := exists_measurable_fit ha hn (guard_joint (hs n))
        (fun X => guard_memLp (hL n X) X) (hτ0 n)
      exact ⟨B, h1, fun _ => h2⟩
  choose B hR hB using key
  refine ⟨B, hB, fun f h => ⟨fun n => fit_measurable h (hR n), fun hp => ?_⟩⟩
  refine guarded_sharp ha h hL hp hτ (fun n => fit_measurable h (hR n)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hreg := h.dens.reg n
  rw [h.law_ext] at hreg
  filter_upwards [hreg] with X hr
  exact hB n hn X fun i => Ioo_subset_Ico_self (hr.mem i)

end OracleCount.SlopeRule
