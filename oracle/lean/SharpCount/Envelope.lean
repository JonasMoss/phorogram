module

public import H1Counts.Charge
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The envelope of one window with all moments

`fixed_sample_envelope` gives a fourth moment only. The envelope of `MeshLaws.tube_envelope` has all
moments, and conditioning on the sample size preserves them. The number of observations in a window
with mean count at most two has all moments too. Together they give one constant per window. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

/-! ### The tube envelope -/

/-- `local_envelope` with all moments. -/
theorem local_envelope_moments {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℝ} {τ : Ω → Finset ℝ} {R : Ω → α} {K L : Ω → ℕ}
    (h : MeshLaws P ε τ) (ht : ∀ w, ∀ t ∈ τ w, t ∈ Ioc (0:ℝ) 1) (hm : Measurable R)
    (hk : Measurable[MeasurableSpace.comap R inferInstance] K)
    (hc : ∀ n k, k < n →
      Measurable[MeasurableSpace.comap R inferInstance] (cellData τ n k))
    (hi : IndepFun R L P) :
    ∃ Q : Ω → ℝ, Measurable Q ∧ (∀ w, 1 ≤ Q w) ∧
      (∀ k : ℕ, Integrable (fun w => Q w ^ k) P ∧
        (∫ w, Q w ^ k ∂P) ≤ Tube.momentBound 12 tubeFactor k ∧
        IndepFun (fun w => (Q w ^ k, K w)) L P) ∧
      ∀ᵐ w ∂P, ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1, tubeMass ε (τ w) u a ≤ Q w * a := by
  have hprob : IsProbabilityMeasure (P.trim hm.comap_le) := ⟨by
    rw [trim_measurableSet_eq hm.comap_le (@MeasurableSet.univ _ (MeasurableSpace.comap R _)),
      measure_univ]⟩
  obtain ⟨Q, hQ, h1, hmom, hs⟩ := @MeshLaws.tube_envelope Ω (MeasurableSpace.comap R inferInstance)
    (P.trim hm.comap_le) hprob ε τ (h.trim hm.comap_le ht hc)
  refine ⟨Q, hQ.mono hm.comap_le le_rfl, h1, fun k => ?_, ae_of_ae_trim hm.comap_le hs⟩
  obtain ⟨hint, hk'⟩ := hmom k
  have hpow := hQ.pow_const k
  exact ⟨integrable_of_integrable_trim hm.comap_le hint,
    (integral_trim hm.comap_le hpow.stronglyMeasurable).trans_le hk',
    indep_of_indep_of_le_left hi (hpow.prodMk hk).comap_le⟩

/-- `fixed_sample_envelope` with all moments. -/
theorem fixed_sample_moments :
    ∃ M : ℕ → ℝ, ∀ n : ℕ, 0 < n → ∀ a b ε : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 → b ≤ 1/2 →
      0 < ε → ε ≤ 1 → (n:ℝ)*b = 1/ε^2 →
    ∃ Q : (Fin n → ℝ) → ℝ, Measurable Q ∧ (∀ x, 1 ≤ Q x) ∧
      (∀ k : ℕ, Integrable (fun x => Q x ^ k) (iidLaw linearLaw n) ∧
        (∫ x, Q x ^ k ∂iidLaw linearLaw n) ≤ M k) ∧
      ∀ᵐ x ∂iidLaw linearLaw n, ∀ u, HasEnergyOn u 0 1 1 → ∀ d ∈ Icc ε 1,
        tubeMass ε (windowJumps a b (sampleTimes n x)) u d ≤ Q x * d := by
  obtain ⟨C, hC, h⟩ := iid_transfer uniformTime
  refine ⟨fun k => C * Tube.momentBound 12 tubeFactor k, ?_⟩
  intro n hn a b ε ha hb hab hhalf he he' hr
  have hmesh := window_mesh_laws (n:ℝ≥0) ha hb hab he he' (by simpa using hr)
  obtain ⟨Q, hQ, hQ1, hmom, hall⟩ := local_envelope_moments hmesh
    (fun _ _ ht => windowJumps_mem hb ht) (windowRecord_measurable hmesh)
    (windowField_count a b) (windowField_cells a b) (windowRecord_indep n a hb)
  let A := Ioc a (a+b)
  have hA : MeasurableSet A := measurableSet_Ioc
  refine ⟨fun x => Q (sampleTimes n x), hQ.comp (measurable_sampleTimes _), fun _ => hQ1 _,
    fun k => ?_, ae_sampleTimes hn hall⟩
  obtain ⟨hi, hb', hiL⟩ := hmom k
  have h0 (w) : 0 ≤ Q w ^ k := pow_nonneg (zero_le_one.trans (hQ1 w)) k
  obtain ⟨hi', hk'⟩ := (h n hn).2 (fun w => Q w ^ k) (countIn A) (countIn Aᶜ) _
    (hQ.pow_const k) hi h0 (measurable_countIn hA)
    (measurable_countIn hA.compl) (ae_of_all _ (size_partition A))
    (countIn_law uniformTime n hA.compl) (outside_rate n ha hb hab hhalf) hiL
  have hm := (hQ.pow_const k).aestronglyMeasurable (μ := (iidLaw linearLaw n).map (sampleTimes n))
  have hm' := (hQ.pow_const k).aestronglyMeasurable (μ := (iidLaw uniformTime n).map (draw n))
  constructor
  · have hi'' : Integrable (fun w => Q w ^ k) ((iidLaw linearLaw n).map (sampleTimes n)) := by
      rw [sampleTimes_law, integrable_map_measure hm' (measurable_draw _).aemeasurable]
      exact hi'
    exact hi''.comp_measurable (measurable_sampleTimes n)
  · rw [← integral_map (measurable_sampleTimes n).aemeasurable hm,
      sampleTimes_law, integral_map (measurable_draw _).aemeasurable hm']
    exact hk'.trans (mul_le_mul_of_nonneg_left hb' (zero_le_one.trans hC))

/-- `fixed_sample_envelope` with a bounded eighth moment. -/
theorem fixed_sample_envelope_eighth :
    ∃ M : ℝ, ∀ n : ℕ, 0 < n → ∀ a b ε : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 → b ≤ 1/2 →
      0 < ε → ε ≤ 1 → (n:ℝ)*b = 1/ε^2 →
    ∃ Q : (Fin n → ℝ) → ℝ, Measurable Q ∧ (∀ x, 1 ≤ Q x) ∧
      Integrable (fun x => Q x ^ 8) (iidLaw linearLaw n) ∧
      (∫ x, Q x ^ 8 ∂iidLaw linearLaw n) ≤ M ∧
      ∀ᵐ x ∂iidLaw linearLaw n, ∀ u, HasEnergyOn u 0 1 1 → ∀ d ∈ Icc ε 1,
        tubeMass ε (windowJumps a b (sampleTimes n x)) u d ≤ Q x * d := by
  obtain ⟨M, h⟩ := fixed_sample_moments
  refine ⟨M 8, fun n hn a b ε ha hb hab hh he he' hr => ?_⟩
  obtain ⟨Q, h1, h2, h3, h4⟩ := h n hn a b ε ha hb hab hh he he' hr
  exact ⟨Q, h1, h2, (h3 8).1, (h3 8).2, h4⟩

/-! ### Observations in a small window -/

variable {f g : ℝ → ℝ} {n : ℕ} {a b : ℝ}

theorem measurable_times_count (hD : Dens f g) (a b : ℝ) (n : ℕ) :
    Measurable fun X : Fin n → ℝ => (countIn (Ioc a (a+b)) (times f X) : ℝ) :=
  (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
    ((measurable_countIn measurableSet_Ioc).comp (hD.measurable_times n))

/-- The exponential moment of the number of observations in a window. -/
theorem count_exp (hD : Dens f g) (ha : 0 ≤ a) (hb : 0 < b) (hab : a+b ≤ 1) (n : ℕ) :
    Integrable (fun X => Real.exp (countIn (Ioc a (a+b)) (times f X))) (iidLaw (densLaw f) n) ∧
    (∫ X, Real.exp (countIn (Ioc a (a+b)) (times f X)) ∂iidLaw (densLaw f) n) ≤
      Real.exp (2*(n*b)) := by
  have := hD.prob
  let A := prim f ⁻¹' Ioc a (a+b)
  have hA : MeasurableSet A := (prim_cont hD.cont).measurable measurableSet_Ioc
  have hμ : (densLaw f).real A = b := by
    rw [measureReal_def, ← Measure.map_apply (prim_cont hD.cont).measurable measurableSet_Ioc,
      hD.map, uniformTime, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc ha hab), Real.volume_Ioc,
      add_sub_cancel_left, ENNReal.toReal_ofReal hb.le]
  let φ (x : ℝ) : ℝ := 1 + (Real.exp 1 - 1) * A.indicator (fun _ => 1) x
  have hi : Integrable φ (densLaw f) :=
    (integrable_const _).add (((integrable_const _).indicator hA).const_mul _)
  have hφ : (∫ x, φ x ∂densLaw f) = 1 + (Real.exp 1 - 1) * b := by
    unfold φ
    rw [integral_add (integrable_const _) (((integrable_const _).indicator hA).const_mul _),
      integral_const_mul, integral_indicator_const _ hA, hμ]
    simp
  have he : (fun X : Fin n → ℝ => Real.exp (countIn (Ioc a (a+b)) (times f X))) =
      fun X => ∏ i, φ (X i) := by
    funext X
    have h1 : (countIn (Ioc a (a+b)) (times f X) : ℝ) =
        ∑ i, A.indicator (fun _ => (1:ℝ)) (X i) := by
      unfold countIn times draw
      push_cast
      exact Finset.sum_congr rfl fun i _ => by simp [indicator, A]
    rw [h1, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : X i ∈ A <;> simp [φ, h]
  rw [he]
  constructor
  · exact Integrable.fintype_prod (f := fun _ => φ) fun _ => hi
  · rw [iidLaw, integral_fintype_prod_eq_prod (fun _ => φ), hφ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : 1 + (Real.exp 1 - 1) * b ≤ Real.exp (2*b) := by
      have h3 := Real.add_one_le_exp (2*b)
      have h4 := Real.exp_one_lt_three
      nlinarith
    have h5 : 0 ≤ 1 + (Real.exp 1 - 1) * b := by
      have := Real.add_one_le_exp (1:ℝ)
      nlinarith
    calc _ ≤ Real.exp (2*b) ^ n := pow_le_pow_left₀ h5 h2 n
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf

/-- All moments of the number of observations in a window of mean count at most two. -/
theorem count_moment (hD : Dens f g) (ha : 0 ≤ a) (hb : 0 < b) (hab : a+b ≤ 1) (hn : (n:ℝ)*b ≤ 2)
    (k : ℕ) :
    Integrable (fun X => (countIn (Ioc a (a+b)) (times f X) : ℝ) ^ k) (iidLaw (densLaw f) n) ∧
    (∫ X, (countIn (Ioc a (a+b)) (times f X) : ℝ) ^ k ∂iidLaw (densLaw f) n) ≤
      k.factorial * Real.exp 4 := by
  obtain ⟨h1, h2⟩ := count_exp hD ha hb hab n
  have h0 : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hle (X : Fin n → ℝ) : (countIn (Ioc a (a+b)) (times f X) : ℝ) ^ k ≤
      k.factorial * Real.exp (countIn (Ioc a (a+b)) (times f X)) := by
    have := Real.pow_div_factorial_le_exp (countIn (Ioc a (a+b)) (times f X) : ℝ)
      (Nat.cast_nonneg _) k
    rwa [div_le_iff₀' h0] at this
  have hi := h1.const_mul (k.factorial:ℝ)
  have hi' : Integrable (fun X => (countIn (Ioc a (a+b)) (times f X) : ℝ) ^ k)
      (iidLaw (densLaw f) n) := hi.mono'
    ((measurable_times_count hD a b n).pow_const k).aestronglyMeasurable
    (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (by positivity)]; exact hle X)
  refine ⟨hi', (integral_mono hi' hi hle).trans ?_⟩
  rw [integral_const_mul]
  gcongr
  exact h2.trans (Real.exp_le_exp.mpr (by linarith))

/-! ### One constant per window -/

/-- One constant for a window of a general density, with all moments. It bounds the tube mass of all
curves of energy one, and the number of observations if that has mean at most two. -/
theorem window_constant : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ (f g : ℝ → ℝ), Dens f g →
    ∀ n : ℕ, 0 < n → ∀ a b : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 → b ≤ 1/2 → 1 ≤ (n:ℝ)*b →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 2 ≤ K X) ∧
      (∀ k : ℕ, Integrable (fun X => K X ^ k) (iidLaw (densLaw f) n) ∧
        (∫ X, K X ^ k ∂iidLaw (densLaw f) n) ≤ M k) ∧
      ((n:ℝ)*b ≤ 2 → ∀ X, (countIn (Ioc a (a+b)) (times f X) : ℝ) ≤ K X) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ u, HasEnergyOn u 0 1 1 → ∀ d ∈ Icc (1/√((n:ℝ)*b)) 1,
        tubeMass (1/√((n:ℝ)*b)) (windowJumps a b (times f X)) u d + 2*d ≤ K X * d := by
  obtain ⟨M, hM⟩ := fixed_sample_moments
  refine ⟨fun k => 2^(k-1)*(2^(k-1)*(|M k| + 2^k) + k.factorial * Real.exp 4),
    fun k => by positivity, ?_⟩
  intro f g hD n hn a b ha hb hab hh hnb
  have := hD.prob
  have hs : 1 ≤ √((n:ℝ)*b) := Real.one_le_sqrt.mpr hnb
  have he : (0:ℝ) < 1/√((n:ℝ)*b) := by positivity
  have heq : (n:ℝ)*b = 1/(1/√((n:ℝ)*b))^2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
  obtain ⟨Q, hQ, hQ1, hmom, hall⟩ := hM n hn a b _ ha hb hab hh he
    ((div_le_one (by positivity)).mpr hs) heq
  have hp := hD.recode_law n
  let L (X : Fin n → ℝ) : ℝ := if (n:ℝ)*b ≤ 2 then countIn (Ioc a (a+b)) (times f X) else 0
  have hL : Measurable L := by
    unfold L; split_ifs
    · exact measurable_times_count hD a b n
    · exact measurable_const
  have hL0 (X) : 0 ≤ L X := by unfold L; split_ifs <;> positivity
  have hLm (k : ℕ) : Integrable (fun X => L X ^ k) (iidLaw (densLaw f) n) ∧
      (∫ X, L X ^ k ∂iidLaw (densLaw f) n) ≤ k.factorial * Real.exp 4 := by
    by_cases h : (n:ℝ)*b ≤ 2
    · simp only [L, ite_eq_left h]; exact count_moment hD ha hb hab h k
    · simp only [L, ite_eq_right h]
      refine ⟨integrable_const _, ?_⟩
      rw [integral_const, probReal_univ, one_smul]
      have h1 : (1:ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
      have h2 : (1:ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
      exact (pow_le_one₀ le_rfl zero_le_one).trans (one_le_mul_of_one_le_of_one_le h1 h2)
  have hq : Measurable (Q ∘ recode f) := hQ.comp hp.measurable
  have hq1 (X) : 1 ≤ (Q ∘ recode f) X := hQ1 _
  have hqm (k : ℕ) : Integrable (fun X => (Q ∘ recode f) X ^ k) (iidLaw (densLaw f) n) ∧
      (∫ X, (Q ∘ recode f) X ^ k ∂iidLaw (densLaw f) n) ≤ |M k| := by
    refine ⟨hp.integrable_comp_of_integrable (hmom k).1, ?_⟩
    refine le_of_eq_of_le ?_ ((hmom k).2.trans (le_abs_self _))
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
      (hQ.pow_const k).aestronglyMeasurable]
    rfl
  let K (X : Fin n → ℝ) := (Q ∘ recode f) X + 2 + L X
  have hK : Measurable K := (hq.add_const 2).add hL
  refine ⟨K, hK, fun X => ?_, fun k => ?_, fun h X => ?_, ?_⟩
  · change 2 ≤ (Q ∘ recode f) X + 2 + L X
    linarith [hq1 X, hL0 X]
  · let U (X : Fin n → ℝ) := 2^(k-1)*(2^(k-1)*((Q ∘ recode f) X ^ k + 2^k) + L X ^ k)
    have hle (X) : K X ^ k ≤ U X := by
      have h1 := add_pow_le (show 0 ≤ (Q ∘ recode f) X + 2 by linarith [hq1 X]) (hL0 X) k
      have h2 := add_pow_le (show 0 ≤ (Q ∘ recode f) X by linarith [hq1 X]) zero_le_two k
      refine h1.trans ?_
      unfold U
      gcongr
    have hi1 := ((hqm k).1.add (integrable_const ((2:ℝ)^k))).const_mul ((2:ℝ)^(k-1))
    have hiU : Integrable U (iidLaw (densLaw f) n) := (hi1.add (hLm k).1).const_mul _
    have h0 (X) : 0 ≤ K X ^ k := pow_nonneg (by
      change 0 ≤ (Q ∘ recode f) X + 2 + L X; linarith [hq1 X, hL0 X]) k
    have hi := hiU.mono' (hK.pow_const k).aestronglyMeasurable
      (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (h0 X)]; exact hle X)
    refine ⟨hi, (integral_mono hi hiU hle).trans ?_⟩
    have e : (∫ X, U X ∂iidLaw (densLaw f) n) = 2^(k-1)*(2^(k-1)*
        ((∫ X, (Q ∘ recode f) X ^ k ∂iidLaw (densLaw f) n) + 2^k) +
          ∫ X, L X ^ k ∂iidLaw (densLaw f) n) := by
      unfold U
      rw [integral_const_mul]
      congr 1
      refine (integral_add hi1 (hLm k).1).trans ?_
      congr 1
      rw [integral_const_mul]
      congr 1
      refine (integral_add (hqm k).1 (integrable_const _)).trans ?_
      simp
    rw [e]
    dsimp only
    gcongr
    · exact (hqm k).2
    · exact (hLm k).2
  · have h1 : L X = countIn (Ioc a (a+b)) (times f X) := ite_eq_left h
    change _ ≤ (Q ∘ recode f) X + 2 + L X
    linarith [hq1 X]
  · filter_upwards [hp.quasiMeasurePreserving.ae hall, hD.reg n] with X hX hr u hu d hd
    rw [recode_times hr] at hX
    have h1 := hX u hu d hd
    have h2 : 0 ≤ L X * d := mul_nonneg (hL0 X) (he.le.trans hd.1)
    change _ ≤ ((Q ∘ recode f) X + 2 + L X) * d
    have h3 : (Q ∘ recode f) X = Q (recode f X) := rfl
    rw [h3]; linarith

/-- `general_charge` with all moments, for the second moment of the majorant. -/
theorem general_charge_moments : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ (f g : ℝ → ℝ), Dens f g →
    ∀ n : ℕ, 0 < n → ∀ a b : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 → b ≤ 1/2 → 1 ≤ (n:ℝ)*b →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧
      (∀ k : ℕ, Integrable (fun X => K X ^ k) (iidLaw (densLaw f) n) ∧
        (∫ X, K X ^ k ∂iidLaw (densLaw f) n) ≤ M k) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v s l, Starts (times f X) v s l →
        ((n:ℝ)*b ≤ 2 ∨ HasEnergyOn v a (a+b) 1) →
        ((inWindow s a b).card:ℝ) ≤ √((n:ℝ)*b) * K X := by
  obtain ⟨M, hM, h⟩ := window_constant
  refine ⟨M, hM, fun f g hD n hn a b ha hb hab hh hnb => ?_⟩
  obtain ⟨K, hK, h2, hmom, hc, ht⟩ := h f g hD n hn a b ha hb hab hh hnb
  have hs : 1 ≤ √((n:ℝ)*b) := Real.one_le_sqrt.mpr hnb
  refine ⟨K, hK, fun X => zero_le_two.trans (h2 X), hmom, ?_⟩
  filter_upwards [ht, hD.reg n] with X hX hr v s l hst hstop
  rcases hstop with hlast | hu
  · have hch : ((inWindow s a b).card:ℝ) ≤ (countIn (Ioc a (a+b)) (times f X) : ℝ) := by
      exact_mod_cast hst.count_le a b
    exact hch.trans ((hc hlast X).trans
      (le_mul_of_one_le_left (zero_le_two.trans (h2 X)) hs))
  · exact hst.charge hr.inj hb hnb hu fun u hu =>
      hX u hu _ ⟨le_rfl, (div_le_one (zero_lt_one.trans_le hs)).mpr hs⟩

end OracleCount.SharpCount
