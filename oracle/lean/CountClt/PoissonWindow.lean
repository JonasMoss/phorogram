module

public import CountClt.Charge
public import SharpCount.Envelope
public import SharpCount.WindowTree
public import Mathlib.Probability.CDF
public import Mathlib.Tactic

/-! # Up-crossings of every curve in a window of a Poisson sample

For any law without atoms and any window with at least one expected observation there is a variable
K with bounds for all moments, which do not depend on the law, the rate and the window. Almost
surely every curve of energy E has at most √(expected number)·(K + 30E) up-crossings in the window.
The case E ≤ 1 is the tube envelope, and the general case uses the dyadic tree. -/

open MeasureTheory ProbabilityTheory Set Filter Topology OracleCount.Dyadic OracleCount.SharpCount
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-! ### Variables with bounded moments -/

/-- X is not negative, and its moment of order k is at most M k. -/
structure Moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (M : ℕ → ℝ) :
    Prop where
  meas : Measurable X
  nonneg : ∀ w, 0 ≤ X w
  int : ∀ k : ℕ, Integrable (fun w => X w ^ k) P
  le : ∀ k : ℕ, (∫ w, X w ^ k ∂P) ≤ M k

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {A B : ℕ → ℝ}

/-- A bound by the power gives a bound for the moments. -/
theorem Moments.of_le (hX : Measurable X) (h0 : ∀ w, 0 ≤ X w)
    (h : ∀ k : ℕ, ∃ U : Ω → ℝ, Integrable U P ∧ (∀ w, X w ^ k ≤ U w) ∧ (∫ w, U w ∂P) ≤ A k) :
    Moments P X A := by
  have h1 (k : ℕ) : Integrable (fun w => X w ^ k) P := by
    obtain ⟨U, hU, hle, -⟩ := h k
    exact hU.mono' (hX.pow_const k).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (pow_nonneg (h0 w) k)]; exact hle w)
  refine ⟨hX, h0, h1, fun k => ?_⟩
  obtain ⟨U, hU, hle, hA⟩ := h k
  exact (integral_mono (h1 k) hU hle).trans hA

theorem Moments.add (hX : Moments P X A) (hY : Moments P Y B) :
    Moments P (fun w => X w + Y w) fun k => 2^(k-1)*(A k + B k) := by
  refine .of_le (hX.meas.add hY.meas) (fun w => add_nonneg (hX.nonneg w) (hY.nonneg w))
    fun k => ⟨_, ((hX.int k).add (hY.int k)).const_mul (2^(k-1)),
      fun w => add_pow_le (hX.nonneg w) (hY.nonneg w) k, ?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [integral_add' (hX.int k) (hY.int k)]
  exact add_le_add (hX.le k) (hY.le k)

theorem Moments.const [IsProbabilityMeasure P] {c : ℝ} (hc : 0 ≤ c) :
    Moments P (fun _ => c) fun k => c^k :=
  ⟨measurable_const, fun _ => hc, fun _ => integrable_const _, fun _ => by simp⟩

theorem Moments.weaken (hX : Moments P X A) (h : ∀ k, A k ≤ B k) : Moments P X B :=
  ⟨hX.meas, hX.nonneg, hX.int, fun k => (hX.le k).trans (h k)⟩

/-- Convexity of a power, for weights with any sum. -/
theorem weighted_pow {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hz : ∀ i ∈ s, 0 ≤ z i) (q : ℕ) :
    (∑ i ∈ s, w i * z i)^(q+1) ≤ (∑ i ∈ s, w i)^q * ∑ i ∈ s, w i * z i^(q+1) := by
  rcases (Finset.sum_nonneg hw).eq_or_lt with h0 | h0
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp h0.symm
    rw [Finset.sum_eq_zero fun i hi => by rw [h1 i hi, zero_mul],
      Finset.sum_eq_zero (f := fun i => w i * z i^(q+1)) fun i hi => by rw [h1 i hi, zero_mul]]
    simp
  · set W := ∑ i ∈ s, w i
    have h1 := Real.pow_arith_mean_le_arith_mean_pow s (fun i => w i/W) z
      (fun i hi => div_nonneg (hw i hi) h0.le) (by rw [← Finset.sum_div, div_self h0.ne']) hz (q+1)
    simp only [div_mul_eq_mul_div, ← Finset.sum_div] at h1
    rw [div_pow, div_le_div_iff₀ (by positivity) h0] at h1
    have h2 : (∑ i ∈ s, w i * z i)^(q+1) * W ≤ (W^q * ∑ i ∈ s, w i * z i^(q+1)) * W := by
      calc _ ≤ _ := h1
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 h0

/-- All moments of `treeSum`. -/
theorem Moments.tree [IsProbabilityMeasure P] {K : ℕ → ℕ → Ω → ℝ} (J : ℕ)
    (h : ∀ j k, Moments P (K j k) A) :
    Moments P (fun w => treeSum J fun j k => K j k w) fun q => 10^q * A (3*q) := by
  have hm : Measurable fun w => treeSum J fun j k => K j k w := by
    have := fun j k => (h j k).meas
    unfold treeSum
    fun_prop
  refine .of_le hm (fun w => treeSum_nonneg fun j k => (h j k).nonneg w) fun q => ?_
  rcases q with _ | q
  · refine ⟨fun _ => 1, integrable_const _, fun w => by simp, ?_⟩
    simpa using (h 0 0).le 0
  let S (j : ℕ) (w : Ω) := (∑ k ∈ Finset.range (2^j), K j k w ^ (3*(q+1))) / 2^j
  have hS (j : ℕ) : Integrable (S j) P :=
    (integrable_finsetSum _ fun k _ => (h j k).int _).div_const _
  have hS' (j : ℕ) : (∫ w, S j w ∂P) ≤ A (3*(q+1)) := by
    unfold S
    rw [integral_div, integral_finsetSum _ fun k _ => (h j k).int _, div_le_iff₀ (by positivity)]
    calc _ ≤ ∑ _k ∈ Finset.range (2^j), A (3*(q+1)) := Finset.sum_le_sum fun k _ => (h j k).le _
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hA : 0 ≤ A (3*(q+1)) :=
    (integral_nonneg fun w => pow_nonneg ((h 0 0).nonneg w) _).trans ((h 0 0).le _)
  refine ⟨fun w => 10^q * ∑ j ∈ Finset.range (J+1), (9/10:ℝ)^j * S j w,
    (integrable_finsetSum _ fun j _ => (hS j).const_mul _).const_mul _, fun w => ?_, ?_⟩
  · have h1 (j : ℕ) : ((∑ k ∈ Finset.range (2^j), K j k w ^ 3)/2^j)^(q+1) ≤ S j w := by
      have h2 := weighted_pow (Finset.range (2^j)) (fun _ => (1/2^j:ℝ)) (fun k => K j k w ^ 3)
        (fun _ _ => by positivity) (fun k _ => pow_nonneg ((h j k).nonneg w) 3) q
      have h3 : ∑ _k ∈ Finset.range (2^j), (1/2^j:ℝ) = 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp
      rw [h3, one_pow, one_mul, ← Finset.mul_sum, ← Finset.mul_sum] at h2
      simp only [← pow_mul] at h2
      unfold S
      rw [div_eq_mul_one_div, mul_comm, div_eq_mul_one_div (∑ k ∈ _, _), mul_comm (∑ k ∈ _, _)]
      exact h2
    refine (weighted_pow (Finset.range (J+1)) (fun j => (9/10:ℝ)^j) _
      (fun _ _ => by positivity) (fun j _ => div_nonneg (Finset.sum_nonneg fun k _ =>
        pow_nonneg ((h j k).nonneg w) 3) (by positivity)) q).trans ?_
    have h4 : 0 ≤ ∑ j ∈ Finset.range (J+1), (9/10:ℝ)^j :=
      Finset.sum_nonneg fun _ _ => by positivity
    refine mul_le_mul (pow_le_pow_left₀ h4 (geom_nine _) q)
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (by positivity))
      (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (pow_nonneg (div_nonneg
        (Finset.sum_nonneg fun k _ => pow_nonneg ((h j k).nonneg w) 3) (by positivity)) _))
      (by positivity)
  · rw [integral_const_mul, integral_finsetSum _ fun j _ => (hS j).const_mul _, pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ ∑ j ∈ Finset.range (J+1), (9/10:ℝ)^j * A (3*(q+1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hS' j) (by positivity)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (geom_nine _) hA

/-! ### Poisson counts -/

theorem poisson_exp (r : ℝ≥0) :
    Integrable (fun n : ℕ => Real.exp n) (poissonMeasure r) ∧
      (∫ n : ℕ, Real.exp n ∂poissonMeasure r) ≤ Real.exp (2*r) := by
  have h1 (n : ℕ) : Real.exp (-r) * r^n/n.factorial * Real.exp n =
      Real.exp (-r) * ((r*Real.exp 1)^n/n.factorial) := by
    rw [mul_pow, ← Real.exp_natCast_mul, mul_one]; ring
  have h2 : HasSum (fun n : ℕ => Real.exp (-r) * r^n/n.factorial * Real.exp n)
      (Real.exp (-r) * Real.exp (r*Real.exp 1)) := by
    simp only [h1]
    have := (NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*Real.exp 1)).mul_left (Real.exp (-r))
    rwa [← Real.exp_eq_exp_ℝ] at this
  constructor
  · rw [integrable_poissonMeasure_iff]
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using h2.summable
  · rw [integral_poissonMeasure]
    simp only [smul_eq_mul]
    rw [h2.tsum_eq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [Real.exp_one_lt_three, r.coe_nonneg]

/-- All moments of a count with mean at most two. -/
theorem count_moments (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) {S : Set ℝ}
    (hS : MeasurableSet S) (h : r * μ.real S ≤ 2) :
    Moments (poissonSample μ r) (fun w => (countIn S w : ℝ))
      fun k => k.factorial * Real.exp 4 := by
  have hm := measurable_countIn hS
  have hlaw := countIn_law μ r hS
  obtain ⟨h1, h2⟩ := poisson_exp (r * (μ S).toNNReal)
  rw [← hlaw] at h1 h2
  have h3 : AEStronglyMeasurable (fun n : ℕ => Real.exp n) ((poissonSample μ r).map (countIn S)) :=
    .of_discrete
  rw [integral_map hm.aemeasurable h3] at h2
  refine .of_le ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp hm) (fun _ => by positivity)
    fun k => ⟨_, (h1.comp_measurable hm).const_mul (k.factorial:ℝ), fun w => ?_, ?_⟩
  · have := Real.pow_div_factorial_le_exp (countIn S w : ℝ) (Nat.cast_nonneg _) k
    rwa [div_le_iff₀' (by positivity)] at this
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (h2.trans (Real.exp_le_exp.mpr ?_)) (by positivity)
    have : ((r * (μ S).toNNReal : ℝ≥0) : ℝ) = r * μ.real S := rfl
    linarith

theorem uniform_window {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) :
    uniformTime.real (Ioc a (a+b)) = b := by
  rw [measureReal_def, uniformTime, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc ha hab), Real.volume_Ioc,
    add_sub_cancel_left, ENNReal.toReal_ofReal hb]

/-! ### Uniform time -/

/-- The bounds of the moments for one cell. -/
def cellBound (k : ℕ) : ℝ :=
  2^(k-1)*(2^(k-1)*(Tube.momentBound 12 tubeFactor k + 2^k) + k.factorial * Real.exp 4)

/-- One constant for a cell, for curves of energy at most one, and for all curves if the mean number
of observations is at most two. -/
theorem cell_constant (r : ℝ≥0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a+b ≤ 1)
    (hr : 1 ≤ r*b) :
    ∃ K : Batch → ℝ, Moments (poissonSample uniformTime r) K cellBound ∧
      ∀ᵐ w' ∂poissonSample uniformTime r, ∀ G w, Monotone G → mapBatch G w = w' →
        ∀ v a' s l c, a' ≤ a → UpSet G r c w v a' s l →
          (r*b ≤ 2 ∨ HasEnergyOn v a (a+b) 1) →
            ((upsIn G s (Ioc a (a+b))).card:ℝ) ≤ √(r*b)*K w' := by
  have hs : 1 ≤ √(r*b) := Real.one_le_sqrt.mpr hr
  have he : (0:ℝ) < 1/√(r*b) := by positivity
  have heq : (r:ℝ)*b = 1/(1/√(r*b))^2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hmesh := window_mesh_laws r ha hb hab he ((div_le_one (by positivity)).mpr hs) heq
  obtain ⟨Q, hQ, hQ1, hmom, hall⟩ := local_envelope_moments hmesh
    (fun _ _ ht => windowJumps_mem hb ht) (windowRecord_measurable hmesh)
    (windowField_count a b) (windowField_cells a b) (windowRecord_indep r a hb)
  have hQ' : Moments (poissonSample uniformTime r) Q fun k => Tube.momentBound 12 tubeFactor k :=
    ⟨hQ, fun w => zero_le_one.trans (hQ1 w), fun k => (hmom k).1, fun k => (hmom k).2.1⟩
  let N (w : Batch) : ℝ := if (r:ℝ)*b ≤ 2 then countIn (Ioc a (a+b)) w else 0
  have hN : Moments (poissonSample uniformTime r) N fun k => k.factorial * Real.exp 4 := by
    unfold N
    split_ifs with h
    · exact count_moments _ r measurableSet_Ioc (by rwa [uniform_window ha hb.le hab])
    · refine (Moments.const le_rfl).weaken fun k => (pow_le_one₀ le_rfl zero_le_one).trans ?_
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast k.factorial_pos)
        (Real.one_le_exp (by norm_num))
  refine ⟨_, (hQ'.add (.const zero_le_two)).add hN, ?_⟩
  filter_upwards [hall, poissonSample_injective r] with w' h1 hinj G w hG hw v a' s l c ha' hU hE
  subst hw
  have hN0 := hN.nonneg (mapBatch G w)
  have hq1 := hQ1 (mapBatch G w)
  rcases hE with h2 | h2
  · have h3 : ((upsIn G s (Ioc a (a+b))).card:ℝ) ≤ N (mapBatch G w) := by
      unfold N
      rw [ite_eq_left h2]
      exact_mod_cast hU.count_le _
    exact (h3.trans (by linarith)).trans (le_mul_of_one_le_left (by linarith) hs)
  · refine (hU.mono ha' Finset.Subset.rfl).charge hG hinj hb hr h2 fun u hu => ?_
    have h3 := h1 u hu _ ⟨le_rfl, (div_le_one (by positivity)).mpr hs⟩
    have h4 := mul_nonneg hN0 he.le
    linarith

/-- The bounds of the moments for a window. -/
def windowBound (k : ℕ) : ℝ := 2^(k-1)*(cellBound k + 10^k * cellBound (3*k))

theorem upsIn_sub (G : ℝ → ℝ) (s : Finset ℝ) : SubCount fun S => ((upsIn G s S).card:ℝ) where
  empty := by simp [upsIn]
  mono h := Nat.cast_le.mpr (Finset.card_le_card fun _ ht =>
    mem_upsIn.mpr ⟨(mem_upsIn.mp ht).1, h (mem_upsIn.mp ht).2⟩)
  union S R := by
    classical
    have h : upsIn G s (S ∪ R) ⊆ upsIn G s S ∪ upsIn G s R := fun t ht => by
      obtain ⟨h1, h2⟩ := mem_upsIn.mp ht
      exact Finset.mem_union.mpr (h2.imp (fun h => mem_upsIn.mpr ⟨h1, h⟩)
        fun h => mem_upsIn.mpr ⟨h1, h⟩)
    exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)

theorem uniform_window_ups (r : ℝ≥0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a+b ≤ 1)
    (hr : 1 ≤ r*b) :
    ∃ K : Batch → ℝ, Moments (poissonSample uniformTime r) K windowBound ∧
      ∀ᵐ w' ∂poissonSample uniformTime r, ∀ G w, Monotone G → mapBatch G w = w' →
        ∀ v s l c E, HasEnergyOn v a (a+b) E → UpSet G r c w v a s l →
          ((upsIn G s (Ioc a (a+b))).card:ℝ) ≤ √(r*b)*(K w' + 30*E) := by
  have hr0 : (0:ℝ) < r*b := by linarith
  obtain ⟨J, hJ1, hJ2⟩ := covering_radius (show 0 < 1/((r:ℝ)*b) by positivity)
    ((div_le_one hr0).mpr hr)
  have hlen (j : ℕ) (hj : j ≤ J) : 1 ≤ (r:ℝ)*(b*width j) := by
    have h1 := hJ1.trans (width_anti.antitone hj)
    rw [div_le_iff₀' hr0] at h1; linarith
  have hlast : (r:ℝ)*(b*width J) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hJ2 hr0.le
    have h2 : (r:ℝ)*b*(2*(1/((r:ℝ)*b))) = 2 := by
      rw [mul_left_comm, mul_one_div_cancel hr0.ne', mul_one]
    linarith
  have hroot (j : ℕ) : √((r:ℝ)*(b*width j)) = √((r:ℝ)*b)/√((2:ℝ)^j) := by
    rw [← Real.sqrt_div hr0.le]; congr 1; unfold width; rw [one_div_pow]; ring
  have hcell (j k : ℕ) (hk : k < 2^j) : 0 ≤ a + b*left j k ∧ a + b*left j k + b*width j ≤ 1 := by
    have h1 : left j k + width j ≤ 1 := by
      rw [← right_sub_left j k, add_sub_cancel]; exact right_le hk
    exact ⟨add_nonneg ha (mul_nonneg hb.le (left_nonneg j k)), by nlinarith⟩
  have hK (j k : ℕ) : ∃ K : Batch → ℝ, Moments (poissonSample uniformTime r) K cellBound ∧
      ∀ᵐ w' ∂poissonSample uniformTime r, j ≤ J → k < 2^j → ∀ G w, Monotone G →
        mapBatch G w = w' → ∀ v s l c, UpSet G r c w v a s l → (j = J ∨ CalmCell v a b j k) →
          ((upsIn G s (treeCell a b j k)).card:ℝ) ≤ √(r*b)/√((2:ℝ)^j)*K w' := by
    by_cases hjk : j ≤ J ∧ k < 2^j
    · obtain ⟨hj, hk⟩ := hjk
      obtain ⟨h1, h2⟩ := hcell j k hk
      obtain ⟨K, h3, h4⟩ := cell_constant r h1 (mul_pos hb (width_pos j)) h2 (hlen j hj)
      refine ⟨K, h3, ?_⟩
      filter_upwards [h4] with w' h5 _ _ G w hG hw v s l c hU hE
      rw [← hroot]
      exact h5 G w hG hw v a s l c (le_add_of_nonneg_right (mul_nonneg hb.le (left_nonneg j k))) hU
        (hE.imp (fun h => by rw [h]; exact hlast) id)
    · obtain ⟨K, h3, -⟩ := cell_constant r ha hb hab hr
      exact ⟨K, h3, ae_of_all _ fun _ h1 h2 => (hjk ⟨h1, h2⟩).elim⟩
  choose K hKm hKa using hK
  refine ⟨_, (hKm 0 0).add (.tree J hKm), ?_⟩
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hKa j)]
    with w' h1 G w hG hw v s l c E hE hU
  have h2 := tree_bound (J := J) (A := 1) (upsIn_sub G s) hb hE (Real.sqrt_nonneg (r*b)) le_rfl
    (fun j k => (hKm j k).nonneg w')
    fun j hj k hk hc => h1 j k hj hk G w hG hw v s l c hU hc
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have h3 := (hKm 0 0).nonneg w'
  have h4 := hE.nonneg
  rw [one_pow, div_one]
  split_ifs <;> linarith

/-! ### Any law -/

theorem measurable_mapBatch {G : ℝ → ℝ} (hG : Measurable G) : Measurable (mapBatch G) :=
  measurable_batch fun n => (measurable_draw n).comp
    (Measurable.of_eval fun i => hG.comp (measurable_pi_apply i))

/-- In the time G a Poisson sample is again a Poisson sample. -/
theorem mapBatch_law (μ : Measure ℝ) [IsProbabilityMeasure μ] {G : ℝ → ℝ} (hG : Measurable G)
    (r : ℝ≥0) : (poissonSample μ r).map (mapBatch G) = poissonSample (μ.map G) r := by
  have : IsProbabilityMeasure (μ.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  rw [poissonSample, poissonSample, Measure.map_sum (measurable_mapBatch hG).aemeasurable]
  congr 1
  funext n
  rw [Measure.map_smul _ (measurable_mapBatch hG).aemeasurable,
    Measure.map_map (measurable_mapBatch hG) (measurable_draw n)]
  congr 1
  have h1 : iidLaw (μ.map G) n = (iidLaw μ n).map fun x i => G (x i) :=
    (Measure.pi_map_pi (f := fun _ => G) fun _ => hG.aemeasurable).symm
  have h2 : Measurable fun (x : Fin n → ℝ) i => G (x i) :=
    Measurable.of_eval fun i => hG.comp (measurable_pi_apply i)
  rw [h1, Measure.map_map (measurable_draw n) h2]
  rfl

/-- No observation at a fixed point. -/
theorem no_point (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (r : ℝ≥0)
    (a : ℝ) : ∀ᵐ w ∂poissonSample μ r, ∀ i, w.2 i ≠ a := by
  have hs : MeasurableSet {w : Batch | ∀ i, w.2 i ≠ a} := by
    have : {w : Batch | ∀ i, w.2 i ≠ a} = countIn {a} ⁻¹' {0} := by
      ext w; simp [countIn]
    rw [this]
    exact measurable_countIn (measurableSet_singleton a) (measurableSet_singleton 0)
  refine ae_poissonSample hs fun n => ?_
  change ∀ᵐ x ∂iidLaw μ n, ∀ i : Fin n, x i ≠ a
  refine ae_all_iff.mpr fun i => ?_
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae
    (compl_mem_ae_iff.mpr (measure_singleton a))

/-- Up-crossings of every curve in a window. The time G is monotone, and it maps the law to the
uniform law. The window has the times from a to a+b, so rb observations are expected. The curve v
is a function of time, and its energy does not change if time and height are scaled to the
window. -/
theorem poisson_window (μ : Measure ℝ) [IsProbabilityMeasure μ] {G : ℝ → ℝ} (hG : Monotone G)
    (hμ : μ.map G = uniformTime) (r : ℝ≥0) {a b : ℝ} (ha : 0 ≤ a) (hab : a+b ≤ 1)
    (hr : 1 ≤ r*b) :
    ∃ K : Batch → ℝ, Moments (poissonSample μ r) K windowBound ∧
      ∀ᵐ w ∂poissonSample μ r, ∀ v s l c E, HasEnergyOn v a (a+b) E → UpSet G r c w v a s l →
        ((upsIn G s (Icc a (a+b))).card:ℝ) ≤ √(r*b)*(K w + 30*E) := by
  have hb : 0 < b := pos_of_mul_pos_right (zero_lt_one.trans_le hr) r.coe_nonneg
  obtain ⟨K, hK, h⟩ := uniform_window_ups r ha hb hab hr
  have hm := measurable_mapBatch hG.measurable
  have hlaw := mapBatch_law μ hG.measurable r
  rw [hμ] at hlaw
  have hq : QuasiMeasurePreserving (mapBatch G) (poissonSample μ r)
      (poissonSample uniformTime r) := 
    ⟨hm.aemeasurable, by rw [hlaw]⟩
  refine ⟨K ∘ mapBatch G, ⟨hK.meas.comp hm, fun w => hK.nonneg _, fun k => ?_, fun k => ?_⟩, ?_⟩
  · have := hK.int k
    rw [← hlaw] at this
    exact this.comp_measurable hm
  · have := hK.le k
    rwa [← hlaw, integral_map hm.aemeasurable (hK.meas.pow_const k).aestronglyMeasurable] at this
  · filter_upwards [hq.ae h, hq.ae (no_point uniformTime r a)] with w h1 h2 v s l c E hE hU
    have h3 : upsIn G s (Icc a (a+b)) ⊆ upsIn G s (Ioc a (a+b)) := fun t ht => by
      obtain ⟨h3, h4⟩ := mem_upsIn.mp ht
      obtain ⟨i, rfl⟩ := hU.sample t h3
      exact mem_upsIn.mpr ⟨h3, h4.1.lt_of_ne (h2 i).symm, h4.2⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card h3)).trans (h1 G w hG rfl v s l c E hE hU)

/-- The distribution function as a function. (`cdf` alone is the one of the line density here.) -/
abbrev lawTime (μ : Measure ℝ) : ℝ → ℝ := ProbabilityTheory.cdf μ

theorem monotone_lawTime (μ : Measure ℝ) : Monotone (lawTime μ) := monotone_cdf μ

/-- The distribution function of a law without atoms is continuous. -/
theorem continuous_lawTime (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (lawTime μ) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [lawTime, (monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim,
    (ProbabilityTheory.cdf μ).rightLim_eq]
  have h1 := (ProbabilityTheory.cdf μ).measure_singleton x
  rw [measure_cdf, measure_singleton] at h1
  exact le_antisymm ((monotone_lawTime μ).leftLim_le le_rfl)
    (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h1.symm))

/-- The distribution function maps a law without atoms to the uniform law. -/
theorem map_lawTime (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    μ.map (lawTime μ) = uniformTime := by
  have hc := continuous_lawTime μ
  have : IsProbabilityMeasure (μ.map (lawTime μ)) :=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hc.measurable measurableSet_Iic, uniformTime,
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with h0 | h0
  · rw [show lawTime μ ⁻¹' Iic t = ∅ from eq_empty_of_forall_notMem fun x hx =>
        ((cdf_nonneg μ x).trans hx).not_gt h0,
      show Iic t ∩ Ioc (0:ℝ) 1 = ∅ from eq_empty_of_forall_notMem fun x hx =>
        (hx.2.1.trans_le hx.1).not_ge h0.le]
    simp
  rcases le_or_gt 1 t with h1 | h1
  · have h2 : Ioc (0:ℝ) 1 ⊆ Iic t := fun x hx => hx.2.trans h1
    rw [show lawTime μ ⁻¹' Iic t = univ from eq_univ_of_forall fun x => (cdf_le_one μ x).trans h1,
      inter_eq_self_of_subset_right h2]
    simp
  rw [show Iic t ∩ Ioc (0:ℝ) 1 = Ioc 0 t from by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans h1.le⟩⟩, Real.volume_Ioc, sub_zero]
  obtain ⟨z, hz⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt h1).exists
  have hbdd : BddAbove (lawTime μ ⁻¹' Iic t) := ⟨z, fun x hx =>
    le_of_not_gt fun h => (hz.trans_le (monotone_lawTime μ h.le)).not_ge hx⟩
  have hpos : 0 < t → ∃ x, lawTime μ x = t := fun h => by
    obtain ⟨y, hy⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const h).exists
    exact mem_range_of_exists_le_of_exists_ge hc ⟨y, hy.le⟩ ⟨z, hz.le⟩
  rcases (lawTime μ ⁻¹' Iic t).eq_empty_or_nonempty with he | hne
  · have h2 : t = 0 := by
      refine le_antisymm (le_of_not_gt fun h => ?_) h0
      obtain ⟨x, hx⟩ := hpos h
      have h2 : x ∈ lawTime μ ⁻¹' Iic t := hx.le
      rw [he] at h2
      exact h2
    rw [he, h2]; simp
  · have h2 := (isClosed_Iic.preimage hc).csSup_mem hne hbdd
    set x := sSup (lawTime μ ⁻¹' Iic t)
    have h3 : lawTime μ ⁻¹' Iic t = Iic x := subset_antisymm (fun y hy => le_csSup hbdd hy)
      fun y hy => (monotone_lawTime μ hy).trans h2
    rw [h3, ← ofReal_cdf]
    congr 1
    refine le_antisymm h2 ?_
    rcases h0.eq_or_lt with h | h
    · rw [← h]; exact cdf_nonneg μ x
    · obtain ⟨y, hy⟩ := hpos h
      rw [← hy]
      exact monotone_lawTime μ (le_csSup hbdd hy.le)

/-- `poisson_window` for any law without atoms, with its distribution function as the time, and for
the observations in [x,y). -/
theorem poisson_window_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (r : ℝ≥0) {x y : ℝ} (hr : 1 ≤ r * μ.real (Ico x y)) :
    ∃ K : Batch → ℝ, Moments (poissonSample μ r) K windowBound ∧
      ∀ᵐ w ∂poissonSample μ r, ∀ v s l c E, HasEnergyOn v (lawTime μ x) (lawTime μ y) E →
        UpSet (lawTime μ) r c w v (lawTime μ x) s l → (∀ t ∈ s, t ∈ Ico x y) →
          (s.card:ℝ) ≤ √(r * μ.real (Ico x y))*(K w + 30*E) := by
  have hxy : x ≤ y := by
    by_contra h
    rw [Ico_eq_empty (fun h' => h h'.le), measureReal_empty, mul_zero] at hr
    exact absurd hr (by norm_num)
  have h1 : lawTime μ x + μ.real (Ico x y) = lawTime μ y := by
    rw [lawTime, cdf_eq_real, cdf_eq_real, measureReal_congr Ico_ae_eq_Ioc,
      ← measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic hxy]
  obtain ⟨K, hK, h⟩ := poisson_window μ (monotone_lawTime μ) (map_lawTime μ) r (cdf_nonneg μ x)
    (h1.trans_le (cdf_le_one μ y)) hr
  refine ⟨K, hK, ?_⟩
  rw [h1] at h
  filter_upwards [h] with w hw v s l c E hE hU hs
  have h2 : upsIn (lawTime μ) s (Icc (lawTime μ x) (lawTime μ y)) = s :=
    Finset.ext fun t => mem_upsIn.trans <| and_iff_left_of_imp fun ht =>
      ⟨monotone_lawTime μ (hs t ht).1, monotone_lawTime μ (hs t ht).2.le⟩
  have h3 := hw v s l c E hE hU
  rwa [h2] at h3

end OracleCount.CLT
