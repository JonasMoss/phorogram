module

public import FrequencyRule.Main
public import FrequencyRule.Round
public import GeneralPilot.Rule

/-! # One rule from the data

`exists_fit`: a near minimizer of the penalized criterion among countably many partitions, with
measurable level sets. `penalized_sharp`: the penalized histogram with the cross-validated number
of frequencies has the oracle's constant for every density. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {n m : ℕ} {w Λ τ : ℝ}

theorem finsets_countable {S : Set (ℝ × ℝ)} (hS : S.Countable) :
    {C : Bins | (↑C : Set (ℝ × ℝ)) ⊆ S}.Countable := by
  classical
  have := hS.to_subtype
  refine (countable_range fun t : Finset S => t.map (Function.Embedding.subtype _)).mono ?_
  intro C hC
  refine ⟨C.subtype (· ∈ S), ?_⟩
  exact Finset.subtype_map_of_mem fun x hx => hC hx

/-- A measurable near minimizer over the partitions with bins of length at most w. -/
theorem exists_fit (hw : 0 < w) (hne : ∃ C, Short w C) (hΛ : 1 ≤ Λ) (hτ : 0 < τ) (n m : ℕ) :
    ∃ B : (Fin n → ℝ) → Bins, CountableRule B ∧ ∀ X, Short w (B X) ∧
      ∀ C, Short w C → penCrit X m Λ (B X) ≤ penCrit X m Λ C + τ := by
  classical
  let F : Set Bins := {C | (↑C : Set (ℝ × ℝ)) ⊆ knotSet w ×ˢ knotSet w ∧ Short w C}
  have hF : F.Countable := (finsets_countable
    ((knotSet_countable w).prod (knotSet_countable w))).mono fun _ h => h.1
  have := hF.to_subtype
  have : Nonempty F := by
    obtain ⟨C, hC⟩ := hne
    obtain ⟨C', h1, h2, -⟩ := exists_round hw hC (fun _ : Fin 0 => 0) 0 0 one_pos
    exact ⟨⟨C', h2, h1⟩⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat F
  let I (X : Fin n → ℝ) : ℝ := ⨅ C : F, penCrit X m Λ C.val
  have hI : Measurable I := Measurable.iInf fun C => measurable_penCrit C.2.2.1 m Λ
  have hb (X : Fin n → ℝ) : BddBelow (range fun C : F => penCrit X m Λ C.val) :=
    ⟨_, by rintro _ ⟨C, rfl⟩; exact penCrit_ge C.2.2.1 X m hΛ⟩
  have hex (X : Fin n → ℝ) : ∃ k, penCrit X m Λ (u k).val < I X + τ/2 := by
    obtain ⟨C, hC⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (I X) (half_pos hτ))
    obtain ⟨k, rfl⟩ := hu C
    exact ⟨k, hC⟩
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun k =>
    measurableSet_lt (measurable_penCrit (u k).2.2.1 m Λ) (hI.add_const _)
  refine ⟨fun X => (u (Nat.find (hex X))).val, ⟨?_, fun b => ?_⟩, fun X =>
    ⟨(u _).2.2, fun C hC => ?_⟩⟩
  · refine (countable_range fun k => (u k).val).mono ?_
    rintro _ ⟨X, rfl⟩; exact ⟨_, rfl⟩
  · exact hN (MeasurableSet.of_discrete (s := {k | (u k).val = b}))
  · obtain ⟨C', h1, h2, h3⟩ := exists_round hw hC X m Λ (half_pos hτ)
    have h4 : I X ≤ penCrit X m Λ C' := ciInf_le (hb X) ⟨C', h2, h1⟩
    linarith [Nat.find_spec (hex X)]

/-- A measurable choice among finitely many countable rules is a countable rule. -/
theorem select_rule {ι : Type*} [Finite ι] {B : ι → (Fin n → ℝ) → Bins}
    (hB : ∀ j, CountableRule (B j)) {s : (Fin n → ℝ) → ι} (hs : ∀ j, MeasurableSet {X | s X = j}) :
    CountableRule fun X => B (s X) X := by
  refine ⟨(countable_iUnion fun j => (hB j).countable).mono ?_, fun b => ?_⟩
  · rintro _ ⟨X, rfl⟩; exact mem_iUnion.mpr ⟨s X, X, rfl⟩
  · have e : {X | B (s X) X = b} = ⋃ j, {X | s X = j} ∩ {X | B j X = b} := by
      ext X; simp
    rw [e]
    exact MeasurableSet.iUnion fun j => (hs j).inter ((hB j).level b)

/-- **The penalized histogram from the data alone.** One rule, which does not depend on f: the
number of frequencies m = 2^{s n X} minimizes the cross-validation score of the cosine series, and
the partition B n X minimizes the penalized least squares criterion with weight 4 n^{1/3}/m up to
τ n, over the partitions with bins of length at most `maxBin n m`. For every H¹ density its scaled
risk converges to the limit of the oracle risk. -/
theorem penalized_sharp {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (cosLevels n)) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ n, FreqSelect n (s n)) ∧
      (∀ n, 1 ≤ n → ∀ X, PenFit X (2^(s n X : ℕ)) (4 * ratio n (2^(s n X : ℕ))) (τ n) (B n X)) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        (∀ n, Measurable fun X => histLoss f X (B n X)) ∧
        (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
          (𝓝 (limitRisk f)) := by
  choose s hs hmin using fun n : ℕ => exists_cv_index
    (K := fun j : Fin (cosLevels n) => cosKer (2^(j:ℕ))) (fun j => (cosKer_cont _).measurable) n
  have hS (n : ℕ) : FreqSelect n (s n) := ⟨hs n, hmin n⟩
  have key (n : ℕ) : ∃ B : (Fin n → ℝ) → Bins, CountableRule B ∧ (1 ≤ n → ∀ X,
      PenFit X (2^(s n X : ℕ)) (4 * ratio n (2^(s n X : ℕ))) (τ n) (B X)) := by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · refine ⟨fun _ => ∅, ⟨(countable_singleton ∅).mono ?_, fun b => .const _⟩, fun h => by omega⟩
      rintro _ ⟨X, rfl⟩; rfl
    have h1 (j : Fin (cosLevels n)) := exists_fit (Λ := 4 * ratio n (2^(j:ℕ)))
      ((by positivity : (0:ℝ) < 1/n).trans_le (inv_le_maxBin hn (freq_pos (j:ℕ)) (freq_le hn j)))
      ⟨_, (cbrtBins_short hn).mono (inv_cbrt_le_maxBin hn (freq_pos (j:ℕ)) (freq_le hn j))⟩
      (by
        have hm0 : (0:ℝ) < ((2^(j:ℕ) : ℕ):ℝ) := by exact_mod_cast freq_pos _
        have : 1 ≤ ratio n (2^(j:ℕ)) := (one_le_div hm0).mpr (freq_le hn j)
        linarith) (hτ0 n) n (2^(j:ℕ))
    choose b b1 b2 using h1
    exact ⟨fun X => b (s n X) X, select_rule b1 (hs n), fun _ X => b2 (s n X) X⟩
  choose B hR hB using key
  refine ⟨s, B, hS, hB, fun f h => ?_⟩
  have hp := sampleLaw_prob h
  have hm (n : ℕ) : Measurable fun X => histLoss f X (B n X) :=
    (hR n).measurable_comp (measurable_histLoss_fixed (by
      have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this))
  have up {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
      Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n ≤ limitRisk f + η := by
    obtain ⟨U, -, u1, u2, u3⟩ := freq_fits h hS (fun _ _ => le_rfl) (fun n => (hτ0 n).le) hτ hη
    filter_upwards [u1, u2, u3, eventually_ge_atTop 1] with n h1 h2 h3 hn
    have h4 : ∀ᵐ X ∂sampleLaw f n, histLoss f X (B n X) ≤ U n X :=
      h3.mono fun X hX => hX _ (hB n hn X)
    have hi : Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) :=
      h1.mono' (hm n).aestronglyMeasurable (h4.mono fun X hX => by
        rwa [Real.norm_eq_abs, abs_of_nonneg (histLoss_nonneg _ _ _)])
    exact ⟨hi, (mul_le_mul_of_nonneg_left (integral_mono_ae hi h1 h4) (by positivity)).trans h2⟩
  refine ⟨hm, (up one_pos).mono fun n hn => hn.1, ?_⟩
  obtain ⟨C, -, hC⟩ := oracle_risk h
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [(oracle_tendsto h).eventually_const_lt ha, up one_pos,
      eventually_ge_atTop 1] with n h1 h2 hn
    refine h1.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact integral_mono (hC n hn).1 h2.1 fun X => oracleLoss_le f X (hB n hn X).1.1
  · filter_upwards [up (half_pos (sub_pos.mpr ha))] with n hn
    linarith [hn.2]

/-- The distance to the oracle. If the scaled risk of a rule has the limit of the oracle risk, then
n^(2/3) times its expected excess over the best histogram for the same sample tends to 0. This also
says something when the limit is 0, that is for the uniform density. -/
theorem excess_of_sharp {f : ℝ → ℝ} (h : H1Density f) {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hi : ∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n))
    (ht : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
      (𝓝 (limitRisk f))) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, (histLoss f X (B n X) - oracleLoss f X) ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := oracle_risk h
  have hd := ht.sub (oracle_tendsto h)
  rw [show limitRisk f = sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) from rfl,
    sub_self] at hd
  refine hd.congr' ?_
  filter_upwards [hi, eventually_ge_atTop 1] with n h1 hn
  rw [integral_sub h1 (hC n hn).1, mul_sub]

end OracleCount.FrequencyRule
