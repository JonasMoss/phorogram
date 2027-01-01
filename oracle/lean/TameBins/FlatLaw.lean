module

public import TameBins.FlatWindow
import Mathlib.Tactic

/-!
# Several flat intervals: independent Rayleigh variables in the limit

`means_replace`: in the mean of a product of functions of the numbers of meetings in disjoint flat
intervals each factor may be replaced by its mean for the number of observations there. These numbers
are close to `n p_k`. So the mean of the product converges to the product of the means for
independent Rayleigh variables (`prod_limit`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open OracleCount (inside sub iidLaw slice slice_meas sub_meas mem_inside uniformLaw)

variable {f : ℝ → ℝ} {n K : ℕ} {a b : Fin K → ℝ}

/-! ### Measurability -/

theorem meas_inside {β : Type*} [MeasurableSpace β] {S : Set ℝ} (hS : MeasurableSet S)
    {F : Finset (Fin n) → (Fin n → ℝ) → β} (hF : ∀ A, Measurable (F A)) :
    Measurable fun X => F (inside X S) X := fun T hT => by
  have e : (fun X => F (inside X S) X) ⁻¹' T = ⋃ A, slice S A ∩ F A ⁻¹' T := by
    ext X
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨inside X S, rfl, h⟩, fun ⟨A, h1, h2⟩ => by
      have h1 : inside X S = A := h1
      rw [h1]; exact h2⟩
  rw [e]
  exact MeasurableSet.iUnion fun A => (slice_meas hS A).inter (hF A hT)

/-- The number of observations in [a,b). -/
def num (a b : ℝ) (X : Fin n → ℝ) : ℕ := (inside X (Ico a b)).card

theorem num_le (a b : ℝ) (X : Fin n → ℝ) : num a b X ≤ n :=
  ((inside X (Ico a b)).card_le_univ).trans_eq (by simp)

theorem measurable_num (a b : ℝ) : Measurable fun X : Fin n → ℝ => num a b X :=
  meas_inside measurableSet_Ico fun _ => measurable_const

theorem measurable_flatNo (a b : ℝ) : Measurable fun X : Fin n → ℝ => flatNo a b X :=
  meas_inside (F := fun A X => meetNo (sub a (b-a) A X)) measurableSet_Ico fun _ =>
    measurable_meetNo.comp (sub_meas _ _ _)

theorem flatNo_le (a b : ℝ) (X : Fin n → ℝ) : flatNo a b X ≤ n :=
  (meetNo_le _).trans (num_le a b X)

/-! ### Replacing the factors by their means -/

theorem inside_eq_of_disjoint {S T : Set ℝ} (h : Disjoint S T) {X Y : Fin n → ℝ}
    (h1 : inside X T = inside Y T) (h2 : ∀ i ∉ inside X T, X i = Y i) :
    inside X S = inside Y S ∧ ∀ i ∈ inside X S, X i = Y i := by
  have key (i : Fin n) (hi : i ∉ inside X T) : X i = Y i := h2 i hi
  refine ⟨?_, fun i hi => h2 i fun h' =>
    disjoint_left.mp h (mem_inside.mp hi) (mem_inside.mp h')⟩
  ext i
  by_cases hi : i ∈ inside X T
  · have hi' : i ∈ inside Y T := h1 ▸ hi
    rw [mem_inside, mem_inside]
    exact ⟨fun h3 => (disjoint_left.mp h h3 (mem_inside.mp hi)).elim,
      fun h3 => (disjoint_left.mp h h3 (mem_inside.mp hi')).elim⟩
  · rw [mem_inside, mem_inside, key i hi]

theorem outside_inside {S T : Set ℝ} (h : Disjoint S T) {F : Finset (Fin n) → (Fin n → ℝ) → ℂ}
    (hF : ∀ A X Y, (∀ i ∈ A, X i = Y i) → F A X = F A Y) :
    Outside T fun X => F (inside X S) X := fun X Y h1 h2 => by
  obtain ⟨h3, h4⟩ := inside_eq_of_disjoint h h1 h2
  simp only [← h3]; exact hF _ X Y h4

theorem outside_num {T : Set ℝ} {a b : ℝ} (h : Disjoint (Ico a b) T) (g : ℕ → ℂ) :
    Outside T fun X : Fin n → ℝ => g (num a b X) :=
  outside_inside (F := fun A _ => g A.card) h fun _ _ _ _ => rfl

theorem outside_flatNo {T : Set ℝ} {a b : ℝ} (h : Disjoint (Ico a b) T) (g : ℕ → ℂ) :
    Outside T fun X : Fin n → ℝ => g (flatNo a b X) :=
  outside_inside (F := fun A X => g (meetNo (sub a (b-a) A X))) h fun A X Y hXY => by
    have : sub a (b-a) A X = sub a (b-a) A Y := funext fun j => by
      simp only [OracleCount.sub, hXY _ (A.orderEmbOfFin_mem rfl j)]
    simp only [this]

/-- The mean for a uniform sample of size `k`. -/
def uniMean (g : ℕ → ℂ) (k : ℕ) : ℂ := ∫ y, g (meetNo y) ∂iidLaw uniformLaw k

/-- **Each factor may be replaced by its mean.** -/
theorem means_replace {μ : Measure ℝ} [IsProbabilityMeasure μ] (hab : ∀ k, a k < b k)
    (hd : Pairwise fun i j => Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)))
    (hR : ∀ k, Restricts n μ uniformLaw (Ico (a k) (b k)) (a k) (b k - a k)) (g : Fin K → ℕ → ℂ) :
    ∫ X, ∏ k, g k (flatNo (a k) (b k) X) ∂OracleCount.sampleLaw n μ =
      ∫ X, ∏ k, uniMean (g k) (num (a k) (b k) X) ∂OracleCount.sampleLaw n μ := by
  classical
  -- a bound for all values that occur
  let B (k : Fin K) : ℝ := ∑ m ∈ Finset.range (n+1), ‖g k m‖
  have hB (k) {m : ℕ} (hm : m ≤ n) : ‖g k m‖ ≤ B k :=
    Finset.single_le_sum (f := fun m => ‖g k m‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have hB' (k) {m : ℕ} (hm : m ≤ n) : ‖uniMean (g k) m‖ ≤ B k := by
    refine (norm_integral_le_of_norm_le_const (C := B k)
      (ae_of_all _ fun y => hB k ((meetNo_le y).trans hm))).trans ?_
    simp
  let term (s : Finset (Fin K)) (k : Fin K) (X : Fin n → ℝ) : ℂ :=
    if k ∈ s then uniMean (g k) (num (a k) (b k) X) else g k (flatNo (a k) (b k) X)
  have hterm (s k) : Measurable (term s k) := by
    by_cases h : k ∈ s <;> simp only [term, h, ite_true, ite_false]
    · exact (measurable_of_countable (uniMean (g k))).comp (measurable_num _ _)
    · exact (measurable_of_countable (g k)).comp (measurable_flatNo _ _)
  have hbd (s k X) : ‖term s k X‖ ≤ B k := by
    by_cases h : k ∈ s <;> simp only [term, h, ite_true, ite_false]
    · exact hB' k (num_le _ _ _)
    · exact hB k (flatNo_le _ _ _)
  have key (s : Finset (Fin K)) : ∫ X, ∏ k, term s k X ∂OracleCount.sampleLaw n μ =
      ∫ X, ∏ k, term ∅ k X ∂OracleCount.sampleLaw n μ := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hj ih =>
      rw [← ih]
      let F (X : Fin n → ℝ) : ℂ := ∏ k ∈ Finset.univ.erase j, term s k X
      have e1 (X) : ∏ k, term (insert j s) k X = F X * uniMean (g j) (num (a j) (b j) X) := by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
        congr 1
        · refine Finset.prod_congr rfl fun k hk => ?_
          have : k ≠ j := Finset.ne_of_mem_erase hk
          simp only [term, Finset.mem_insert, this, false_or]
        · simp only [term, Finset.mem_insert_self, ite_true]
      have e2 (X) : ∏ k, term s k X = F X * g j (flatNo (a j) (b j) X) := by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
        congr 1
        simp only [term, hj, ite_false]
      simp only [e1, e2]
      refine (split_mean (G := fun k y => g j (meetNo y)) (B := ∏ k ∈ Finset.univ.erase j, B k)
        (B' := B j) measurableSet_Ico ⟨a j, le_rfl, hab j⟩ (hR j)
        (Finset.measurable_prod _ fun k _ => hterm s k) (Outside.prod fun k hk => ?_) (fun X => ?_)
        (fun k => (measurable_of_countable _).comp measurable_meetNo)
        fun k hk y => hB j ((meetNo_le y).trans hk)).symm
      · have h := hd (Finset.ne_of_mem_erase hk)
        by_cases h' : k ∈ s <;> simp only [term, h', ite_true, ite_false]
        · exact outside_num h _
        · exact outside_flatNo h _
      · rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hbd s k X
  have h1 := key Finset.univ
  simpa [term] using h1.symm

/-! ### The numbers of observations -/

/-- The filter "n is large and the shares are close to `p`" on sizes and numbers. -/
def near (p : Fin K → ℝ) : Filter (ℕ × (Fin K → ℕ)) :=
  comap Prod.fst atTop ⊓ ⨅ k, comap (fun q => (q.2 k : ℝ)/q.1) (𝓝 (p k))

instance (p : Fin K → ℝ) : (near p).IsCountablyGenerated := by unfold near; infer_instance

theorem near_fst (p : Fin K → ℝ) : Tendsto Prod.fst (near p) atTop :=
  tendsto_comap.mono_left inf_le_left

theorem near_share (p : Fin K → ℝ) (k : Fin K) :
    Tendsto (fun q : ℕ × (Fin K → ℕ) => (q.2 k : ℝ)/q.1) (near p) (𝓝 (p k)) :=
  tendsto_comap.mono_left (inf_le_right.trans (iInf_le _ k))

/-- The numbers of observations in the intervals. -/
def nums (a b : Fin K → ℝ) (X : Fin n → ℝ) (k : Fin K) : ℕ := num (a k) (b k) X

theorem measurable_nums : Measurable (nums a b : (Fin n → ℝ) → Fin K → ℕ) :=
  Measurable.of_eval fun _ => measurable_num _ _

/-- The numbers of observations are near `n p` with probability tending to 1. -/
theorem nums_near {μ : Measure ℝ} [IsProbabilityMeasure μ] {U : Set (ℕ × (Fin K → ℕ))}
    (hU : U ∈ near fun k => μ.real (Ico (a k) (b k))) :
    Tendsto (fun n => (OracleCount.sampleLaw n μ).real {X | (n, nums a b X) ∉ U}) atTop (𝓝 0) := by
  let Φ : Filter (ℕ × (Fin K → ℕ)) :=
    { sets := {U | Tendsto (fun n => (OracleCount.sampleLaw n μ).real {X | (n, nums a b X) ∉ U})
        atTop (𝓝 0)}
      univ_sets := by simp
      sets_of_superset := fun {U V} hU hUV => by
        refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hU
        exact measureReal_mono fun X hX h => hX (hUV h)
      inter_sets := fun {U V} hU hV => by
        have h := hU.add hV
        rw [add_zero] at h
        refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h
        refine (measureReal_mono fun X hX => ?_).trans (measureReal_union_le _ _)
        by_cases h1 : (n, nums a b X) ∈ U
        · exact .inr fun h2 => hX ⟨h1, h2⟩
        · exact .inl h1 }
  have hle : Φ ≤ near fun k => μ.real (Ico (a k) (b k)) := by
    refine le_inf ?_ (le_iInf fun k => ?_)
    · refine tendsto_iff_comap.mp (tendsto_atTop.mpr fun N => ?_)
      change Tendsto _ _ _
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [hn]
    · refine tendsto_iff_comap.mp (Metric.tendsto_nhds.mpr fun ε hε => ?_)
      change Tendsto (fun n => (OracleCount.sampleLaw n μ).real
        {X | ¬ dist ((num (a k) (b k) X : ℝ)/n) (μ.real (Ico (a k) (b k))) < ε}) atTop (𝓝 0)
      set p := μ.real (Ico (a k) (b k))
      have h0 : Tendsto (fun n : ℕ => (2*p/ε^2)/(n:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h0
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      obtain ⟨-, -, h1, h2⟩ := OracleCount.tally_moments (n := n) (ν := μ) (S := Ico (a k) (b k))
        measurableSet_Ico
      have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => sq_nonneg _) h1 ((n*ε)^2)
      have h4 : {X : Fin n → ℝ | ¬ dist ((num (a k) (b k) X : ℝ)/n) p < ε} ⊆
          {X | (n*ε)^2 ≤ ((OracleCount.tally X (Ico (a k) (b k)) : ℝ) - n*p)^2} := fun X hX => by
        have hX : ε ≤ |(num (a k) (b k) X : ℝ)/n - p| := not_lt.mp hX
        have h5 : (num (a k) (b k) X : ℝ) - n*p = n*((num (a k) (b k) X : ℝ)/n - p) := by
          field_simp
        change (n*ε)^2 ≤ ((num (a k) (b k) X : ℝ) - n*p)^2
        rw [h5, mul_pow, mul_pow, ← sq_abs (_ - p)]
        gcongr
      have h5 := (measureReal_mono (μ := OracleCount.sampleLaw n μ) h4)
      have h6 : (n*ε)^2 * (OracleCount.sampleLaw n μ).real
          {X : Fin n → ℝ | ¬ dist ((num (a k) (b k) X : ℝ)/n) p < ε} ≤ 2*(n*p) :=
        (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)).trans (h3.trans h2)
      rw [div_div, le_div_iff₀ (by positivity)]
      have h7 : (n:ℝ) * ((OracleCount.sampleLaw n μ).real
          {X : Fin n → ℝ | ¬ dist ((num (a k) (b k) X : ℝ)/n) p < ε} * (ε^2*n)) ≤ n*(2*p) := by
        linarith
      exact le_of_mul_le_mul_left h7 hn'
  exact hle hU

/-- The mean of a bounded function of the numbers converges. -/
theorem nums_mean {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℕ × (Fin K → ℕ) → ℂ} {L : ℂ}
    (hh : Tendsto h (near fun k => μ.real (Ico (a k) (b k))) (𝓝 L)) {B : ℝ}
    (hB : ∀ n m, 0 < n → (∀ k, m k ≤ n) → ‖h (n, m)‖ ≤ B) :
    Tendsto (fun n => ∫ X, h (n, nums a b X) ∂OracleCount.sampleLaw n μ) atTop (𝓝 L) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 0 one_pos fun _ => Nat.zero_le _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let U : Set (ℕ × (Fin K → ℕ)) := {q | dist (h q) L < ε/2}
  have h1 := nums_near (a := a) (b := b) (μ := μ) (U := U)
    (Metric.tendsto_nhds.mp hh _ (half_pos hε))
  have hη : 0 < ε/(2*(B+‖L‖+1)) := by positivity
  filter_upwards [h1.eventually (gt_mem_nhds hη), eventually_gt_atTop 0] with n hn hn0
  have hm : Measurable fun X : Fin n → ℝ => h (n, nums a b X) :=
    (measurable_of_countable fun m : Fin K → ℕ => h (n, m)).comp measurable_nums
  have hbd (X : Fin n → ℝ) : ‖h (n, nums a b X)‖ ≤ B := hB n _ hn0 fun k => num_le _ _ _
  have hi : Integrable (fun X : Fin n → ℝ => h (n, nums a b X)) (OracleCount.sampleLaw n μ) :=
    .of_bound hm.aestronglyMeasurable B (ae_of_all _ hbd)
  let V : Set (Fin n → ℝ) := {X | (n, nums a b X) ∉ U}
  have hV : MeasurableSet V :=
    measurable_nums (MeasurableSet.of_discrete (s := {m : Fin K → ℕ | (n, m) ∉ U}))
  have e : ∫ X, h (n, nums a b X) ∂OracleCount.sampleLaw n μ - L =
      ∫ X, (h (n, nums a b X) - L) ∂OracleCount.sampleLaw n μ := by
    rw [integral_sub hi (integrable_const _)]; simp
  rw [dist_eq_norm, e]
  calc _ ≤ ∫ X, (ε/2 + V.indicator (fun _ => B+‖L‖) X) ∂OracleCount.sampleLaw n μ := by
        refine norm_integral_le_of_norm_le ((integrable_const _).add
          ((integrable_const _).indicator hV)) (ae_of_all _ fun X => ?_)
        by_cases hX : X ∈ V
        · rw [indicator_of_mem hX]
          have := (norm_sub_le (h (n, nums a b X)) L).trans (add_le_add_left (hbd X) _)
          linarith
        · rw [indicator_of_notMem hX, add_zero, ← dist_eq_norm]
          exact le_of_lt (not_not.mp hX)
    _ = ε/2 + (OracleCount.sampleLaw n μ).real V * (B+‖L‖) := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hV),
          integral_indicator_const _ hV]
        simp
    _ < ε := by
        have h0 := norm_nonneg L
        have h2 : (OracleCount.sampleLaw n μ).real V * (B+‖L‖) ≤
            ε/(2*(B+‖L‖+1)) * (B+‖L‖) := by gcongr
        have h3 : ε/(2*(B+‖L‖+1)) * (B+‖L‖) < ε/2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith
        linarith

/-! ### The limit -/

/-- Smooth functions with a derivative of at most linear growth. -/
def Smooth (G : ℝ → ℂ) : Prop := ∃ (G' : ℝ → ℂ) (C : ℝ), (∀ x, HasDerivAt G (G' x) x) ∧
  Continuous G' ∧ ∀ x, 0 ≤ x → ‖G' x‖ ≤ C * (1 + x)

/-- **Joint limit of the numbers of meetings.** -/
theorem prod_limit {μ : Measure ℝ} [IsProbabilityMeasure μ] (hab : ∀ k, a k < b k)
    (hd : Pairwise fun i j => Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)))
    (hR : ∀ n k, Restricts n μ uniformLaw (Ico (a k) (b k)) (a k) (b k - a k))
    (hp : ∀ k, 0 < μ.real (Ico (a k) (b k))) {G : Fin K → ℝ → ℂ} (hG : ∀ k, Smooth (G k)) :
    Tendsto (fun n : ℕ => ∫ X, ∏ k, G k ((flatNo (a k) (b k) X : ℝ)/√n)
      ∂OracleCount.sampleLaw n μ) atTop
      (𝓝 (∏ k, ∫ z, G k (√(μ.real (Ico (a k) (b k))) * z) ∂rayleigh)) := by
  choose G' C h1 h2 h3 using hG
  choose B hB0 hB using fun k => meet_bound (h1 k) (h2 k) (h3 k)
  let h (q : ℕ × (Fin K → ℕ)) : ℂ := ∏ k, uniMean (fun m => G k ((m:ℝ)/√q.1)) (q.2 k)
  have hh : Tendsto h (near fun k => μ.real (Ico (a k) (b k)))
      (𝓝 (∏ k, ∫ z, G k (√(μ.real (Ico (a k) (b k))) * z) ∂rayleigh)) :=
    tendsto_finsetProd _ fun k _ =>
      meet_tendsto (near_fst _) (hp k) (near_share _ k) (h1 k) (h2 k) (h3 k)
  have hb : ∀ n m, 0 < n → (∀ k, m k ≤ n) → ‖h (n, m)‖ ≤ ∏ k, B k := fun n m hn hm => by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hB k n (m k) hn (hm k)
  refine (nums_mean hh hb).congr fun n => ?_
  exact (means_replace hab hd (hR n) fun k m => G k ((m:ℝ)/√n)).symm

end TameBins.FlatPiece
