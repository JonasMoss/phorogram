import FlatPrice.Spread
import FlatPrice.Rule

/-! # Theorem 13: the inequality for the constant price

`flat_bound`: let T be a tree whose intervals have mass at least 2K log n / n. The mean loss of the rule is at most 5 lam
times the bias of T plus its price, and 5 lam / n, and a remainder of order n^(-2). The proof follows section 6 of
`oracle/entries/roughness.md`. `flat_compare` is the comparison with T for one sample, `excess` bounds the noise minus
price of the intervals that the rule cuts and T does not. -/

open Set MeasureTheory Filter
noncomputable section
namespace OracleCount.PrunedTree.Flat
open PrunedTree.Good (rest)
open GeneralPilot hiding bias
variable {n : ℕ} {K lam : ℝ} {f : ℝ → ℝ} {X : Fin n → ℝ} {S T : Finset (ℕ × ℕ)} {i : ℕ × ℕ}

/-- T cuts only intervals with mass at least 2K log n / n. -/
def Massive (K : ℝ) (f : ℝ → ℝ) (n : ℕ) (T : Finset (ℕ × ℕ)) : Prop := ∀ i ∈ T, 2 * (K * Real.log n) ≤ n * mass f i

theorem heavy_of_full (hX : Fine K f X) (hS : FullTree K X S) (hi : i ∈ S) : Heavy K f n i := by
  have h1 := (hS.1 i hi).1
  refine ⟨h1, ?_⟩
  by_contra hb
  exact ((hX.2 i h1.used.1).2 hb).not_ge (hS.2 i hi)

theorem heavy_of_massive (hK : 0 ≤ K) (hT : IsTree n T) (hm : Massive K f n T) (hi : i ∈ T) : Heavy K f n i := by
  have h1 := hm i hi
  have h2 : 0 ≤ K * Real.log n := mul_nonneg hK (Real.log_natCast_nonneg n)
  exact ⟨(hT i hi).1, show K * Real.log n ≤ 2 * (n * mass f i) by linarith⟩

theorem full_of_massive (hK : 0 ≤ K) (hX : Fine K f X) (hT : IsTree n T) (hm : Massive K f n T) : FullTree K X T := by
  refine ⟨hT, fun i hi => ?_⟩
  have h1 := hm i hi
  have h2 := ((hX.2 i (hT i hi).1.used.1).1 (heavy_of_massive hK hT hm hi).2).1
  linarith

/-- The price at the sample is the true one up to a factor 2. -/
theorem price_near (hn : 0 < n) (hX : Fine K f X) (hi : Heavy K f n i) :
    noise f n i ≤ 2 * (2^i.1 * share X i / n) ∧ 2^i.1 * share X i / n ≤ 2 * noise f n i := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := (hX.2 i hi.1.used.1).1 hi.2
  have a1 : mass f i ≤ 2 * share X i := le_of_mul_le_mul_left (by linarith) hn0
  have a2 : share X i ≤ 2 * mass f i := le_of_mul_le_mul_left (by linarith) hn0
  have h3 : (0:ℝ) ≤ 2^i.1 / n := by positivity
  have e (y : ℝ) : 2^i.1 * y / n = 2^i.1 / n * y := by ring
  rw [noise, e, e]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left a1 h3, mul_le_mul_of_nonneg_left a2 h3]

/-- **Comparison** for one sample: S is best, T is any tree that could have been taken. -/
theorem flat_compare (hn : 0 < n) (hlam : 0 ≤ lam) (hf : MemLp f 2 unitVol) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (hX : Fine K f X) (hS : IsTree n S) (hT : IsTree n T) (hS' : ∀ i ∈ S, Heavy K f n i) (hT' : ∀ i ∈ T, Heavy K f n i)
    (best : flatScore lam (share X) n T ≤ flatScore lam (share X) n S) :
    histLoss f X (leafBins S) ≤ 5 * bias f T + ∑ i ∈ T, (4 * lam * noise f n i + 2 * miss f X i) +
      ∑ i ∈ S \ T, gain lam f X i := by
  rw [hS.loss_eq hn hf h1 hX.1]
  have hb := (hS.union hT).bias_nonneg hf h1
  rw [bias, ← Finset.sdiff_union_self_eq_union, Finset.sum_union Finset.sdiff_disjoint] at hb
  have split (g : ℕ × ℕ → ℝ) : ∑ i ∈ S, g i = ∑ i ∈ S ∩ T, g i + ∑ i ∈ S \ T, g i :=
    (Finset.sum_inter_add_sum_sdiff S T g).symm
  have split' (g : ℕ × ℕ → ℝ) : ∑ i ∈ T, g i = ∑ i ∈ S ∩ T, g i + ∑ i ∈ T \ S, g i := by
    rw [Finset.inter_comm]; exact (Finset.sum_inter_add_sum_sdiff T S g).symm
  have q1 : ∑ i ∈ S \ T, (haar (share X) i ^ 2 - lam * (2^i.1 * share X i / n)) ≤
      ∑ i ∈ S \ T, (2 * coef f i ^ 2 + 2 * miss f X i - lam * noise f n i / 2) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h2 := mul_le_mul_of_nonneg_left (price_near hn hX (hS' i (Finset.mem_sdiff.mp hi).1)).1 hlam
    unfold miss
    nlinarith [sq_nonneg (haar (share X) i - 2 * coef f i)]
  have q2 : ∑ i ∈ T \ S, (coef f i ^ 2 / 2 - miss f X i - 2 * lam * noise f n i) ≤
      ∑ i ∈ T \ S, (haar (share X) i ^ 2 - lam * (2^i.1 * share X i / n)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h2 := mul_le_mul_of_nonneg_left (price_near hn hX (hT' i (Finset.mem_sdiff.mp hi).1)).2 hlam
    unfold miss
    nlinarith [sq_nonneg (2 * haar (share X) i - coef f i)]
  have n1 : 0 ≤ ∑ i ∈ S ∩ T, (4 * lam * noise f n i + miss f X i) := Finset.sum_nonneg fun i hi => by
    have h2 := (price_near hn hX (hS' i (Finset.mem_inter.mp hi).1)).2
    have h3 := share_nonneg X i
    have h4 : 0 ≤ 2^i.1 * share X i / n := by positivity
    have h5 : 0 ≤ miss f X i := sq_nonneg _
    have := mul_nonneg hlam (show 0 ≤ noise f n i by linarith)
    linarith
  have n2 : 0 ≤ ∑ i ∈ S \ T, coef f i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [flatScore, flatScore, split, split'] at best
  change bias f S + ∑ i ∈ S, miss f X i ≤ _
  rw [bias, bias, split, split (miss f X), split' (fun i => 4 * lam * noise f n i + 2 * miss f X i)]
  rw [split'] at hb ⊢
  simp only [gain, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, mul_assoc]
    at q1 q2 n1 best ⊢
  linarith

/-- The number of levels. -/
theorem levels_le (hn : 2 ≤ n) : ((Nat.log 2 (n^2) + 1 : ℕ) : ℝ) ≤ 5 * Real.log n := by
  have hn2 : n^2 ≠ 0 := by positivity
  have a1 : (2:ℝ)^(Nat.log 2 (n^2)) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.pow_log_le_self 2 hn2
  have a2 := Real.log_le_log (by positivity) a1
  rw [Real.log_pow, Real.log_pow] at a2
  have h1 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  push_cast at a2 ⊢
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n^2))]

theorem fresh_mul (c : ℝ) (φ : ℕ → ℕ × ℕ → ℝ) (d : ℕ) (J i : ℕ × ℕ) :
    fresh K f n (fun d i => c * φ d i) d J i = c * fresh K f n φ d J i := by
  induction d generalizing J i with
  | zero => simp [fresh]
  | succ d ih => simp only [fresh, ih]; split_ifs <;> ring

open Classical in
/-- A bound of the noise minus price of all intervals that the rule cuts and T does not. -/
def excess (K lam : ℝ) (f : ℝ → ℝ) (T : Finset (ℕ × ℕ)) (X : Fin n → ℝ) : ℝ :=
  ∑ q ∈ (leaves T).filter (Heavy K f n), (top K lam f (Nat.log 2 (n^2) + 1 - q.1) q X +
    fresh K f n (fun d i => top K lam f d i X) (Nat.log 2 (n^2) + 1 - q.1) q q)

open Classical in
theorem excess_nonneg (hn : 2 ≤ n) (hK : 100 ≤ K) (T : Finset (ℕ × ℕ)) (X : Fin n → ℝ) : 0 ≤ excess K lam f T X :=
  Finset.sum_nonneg fun _ hq => add_nonneg (top_nonneg hn hK (Finset.mem_filter.mp hq).2 _)
    (fresh_nonneg (fun _ _ h => top_nonneg hn hK h _) _ _ _)

theorem le_excess (hn : 2 ≤ n) (hK : 100 ≤ K) (hX : Fine K f X) (hS : IsTree n S) (hT : IsTree n T)
    (hS' : ∀ i ∈ S, Heavy K f n i) : ∑ i ∈ S \ T, gain lam f X i ≤ excess K lam f T X := by
  classical
  rw [sum_below hS hT _ (M := Nat.log 2 (n^2) + 1) fun i hi => Nat.lt_succ_of_le (Nat.le_log_of_pow_le one_lt_two hi.2),
    excess, Finset.sum_filter]
  refine Finset.sum_le_sum fun q _ => ?_
  split_ifs with hq
  · obtain ⟨t, h1, h2, h3⟩ := path (g := gain lam f X) (φ := fun d i => top K lam f d i X) hS'
      (fun i hi => (noise_pos hn hK hi).le) (fun _ _ h => top_nonneg hn hK h _)
      (fun d i hi t ht hP => le_top hn hK hi hX ht hP) (Nat.log 2 (n^2) + 1 - q.1) q q
    exact h3.trans (add_le_add (le_top hn hK hq hX h1 h2) le_rfl)
  · have h0 : q ∉ S := fun h => hq (hS' q h)
    cases Nat.log 2 (n^2) + 1 - q.1 <;> simp [below, h0]

/-- **The mean of the excess.** -/
theorem excess_mean (hn : 2 ≤ n) (hK : 100 ≤ K) (hlam : 2500 ≤ lam) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hf : MemLp f 2 unitVol) (hT : IsTree n T) :
    Integrable (excess (n := n) K lam f T) (GeneralPilot.sampleLaw f n) ∧
      ∫ X, excess K lam f T X ∂GeneralPilot.sampleLaw f n ≤
        1280 * (1/n + ∑ i ∈ T, noise f n i) + 512 * bias f T := by
  classical
  have hi := hf.integrable one_le_two
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have tm (d i) (h : Heavy K f n i) := top_mean hn hK hlam h0 h1 hi h d
  have fm (d J i) := fresh_mean (K := K) (f := f) (n := n) (μ := GeneralPilot.sampleLaw f n)
    (φ := fun d i X => top K lam f d i X) (fun d i h => (tm d i h).1) d J i
  have ht (q) (hq : q ∈ (leaves T).filter (Heavy K f n)) := (tm (Nat.log 2 (n^2) + 1 - q.1) q (Finset.mem_filter.mp hq).2)
  have ha (q) (hq : q ∈ (leaves T).filter (Heavy K f n)) : Integrable (fun X : Fin n → ℝ =>
      top K lam f (Nat.log 2 (n^2) + 1 - q.1) q X +
        fresh K f n (fun d i => top K lam f d i X) (Nat.log 2 (n^2) + 1 - q.1) q q) (GeneralPilot.sampleLaw f n) :=
    (ht q hq).1.add (fm _ q q).1
  refine ⟨integrable_finsetSum _ ha, ?_⟩
  simp only [excess]
  rw [integral_finsetSum _ ha]
  have hin (q) (hq : q ∈ leaves T) : Inside q := (hT.leaf hq).1
  have hN (q) (hq : q ∈ leaves T) : 0 ≤ noise f n q := by
    have := mass_nonneg h0 (hin q hq)
    unfold noise; positivity
  calc _ ≤ ∑ q ∈ (leaves T).filter (Heavy K f n), (1280 * noise f n q + 512 * rest f q) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq' := (Finset.mem_filter.mp hq).1
        refine (integral_add (ht q hq).1 (fm _ q q).1).trans_le (add_le_add (ht q hq).2 ?_)
        rw [(fm _ q q).2]
        refine (fresh_mono (fun d i h => (tm d i h).2) _ _ _).trans ?_
        rw [fresh_mul 1280 (fun _ => noise f n)]
        have a1 := fresh_le (K := K) hn (by linarith) h0 hf (Nat.log 2 (n^2) + 1 - q.1) q q (hin q hq') (hin q hq')
        have a2 : jump f q q = 0 := by simp [jump]
        rw [a2, zero_add] at a1
        have r0 := rest_nonneg hf (hin q hq')
        have a3 : ((Nat.log 2 (n^2) + 1 - q.1 : ℕ) : ℝ) ≤ 5 * Real.log n :=
          (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (levels_le hn)
        have a4 : 8/(K * Real.log n) * (((Nat.log 2 (n^2) + 1 - q.1 : ℕ) : ℝ) * rest f q) ≤ 2/5 * rest f q := by
          calc _ ≤ 8/(100 * Real.log n) * (5 * Real.log n * rest f q) := by gcongr
            _ = _ := by field_simp; ring
        linarith
    _ ≤ ∑ q ∈ leaves T, (1280 * noise f n q + 512 * rest f q) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ =>
          add_nonneg (mul_nonneg (by norm_num) (hN q hq)) (mul_nonneg (by norm_num) (rest_nonneg hf (hin q hq)))
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, noise_leaves hT hi h1, ← bias_leaves hT hf h1]

/-- The squared error of one coefficient, on the event `Fine`. -/
theorem miss_mean (hn : 2 ≤ n) (hK : 100 ≤ K) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (hf : Integrable f unitVol) (hi : Heavy K f n i) :
    Integrable ({X : Fin n → ℝ | Fine K f X}.indicator fun X => miss f X i) (GeneralPilot.sampleLaw f n) ∧
      ∫ X, {X : Fin n → ℝ | Fine K f X}.indicator (fun X => miss f X i) X ∂GeneralPilot.sampleLaw f n ≤
        256 * noise f n i := by
  have hw := noise_pos hn hK hi
  have hG := measurableSet_fine (n := n) K f
  have h := miss_moment hn hK h0 h1 hf (t := .node .leaf .leaf) (by simp)
    ⟨⟨hi, near_self hw.le⟩, trivial, trivial⟩ hi
  refine mean_of_lintegral ((measurable_miss f i).indicator hG) (fun X => indicator_nonneg (fun _ _ => sq_nonneg _) _)
    (by positivity) ?_
  have pw (X : Fin n → ℝ) : ENNReal.ofReal ({X : Fin n → ℝ | Fine K f X}.indicator (fun X => miss f X i) X) ≤
      {X : Fin n → ℝ | Fine K f X}.indicator (fun X => ENNReal.ofReal (64 * noise f n i) *
        ENNReal.ofReal (Real.exp ((Shape.node .leaf .leaf).sum (miss f X) i / (64 * noise f n i)))) X := by
    by_cases hX : X ∈ {X : Fin n → ℝ | Fine K f X}
    · rw [indicator_of_mem hX, indicator_of_mem hX, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [Shape.sum, add_zero]
      rw [← div_le_iff₀' (by positivity)]
      linarith [Real.add_one_le_exp (miss f X i / (64 * noise f n i))]
    · rw [indicator_of_notMem hX, indicator_of_notMem hX]; simp
  refine (lintegral_mono pw).trans ?_
  rw [lintegral_indicator hG, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [show (256:ℝ) * noise f n i = 64 * noise f n i * 4 by ring, ENNReal.ofReal_mul (q := 4) (by positivity)]
  congr 1
  simp only [Shape.size]; norm_num

/-- **Theorem 13.** The mean loss of the rule with a constant price, against any tree T whose intervals have mass at least
2K log n / n. -/
theorem flat_bound (hn : 2 ≤ n) (hK : 100 ≤ K) (hlam : 2500 ≤ lam) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hf : MemLp f 2 unitVol) :
    Integrable (fun X => histLoss f X (flat lam K X)) (GeneralPilot.sampleLaw f n) ∧
    ∀ T, IsTree n T → Massive K f n T → ∫ X, histLoss f X (flat lam K X) ∂GeneralPilot.sampleLaw f n ≤
      5 * lam * (bias f T + ∑ i ∈ T, noise f n i) + 5 * lam / n + 16 / n^2 * (1 + ∫ x in (0:ℝ)..1, f x^2) := by
  have hi := hf.integrable one_le_two
  have hP := law_prob h0 h1 hi
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : 0 < n := by omega
  have hK0 : 0 ≤ K := by linarith
  have hlam0 : 0 ≤ lam := by linarith
  set F := ∫ x in (0:ℝ)..1, f x^2
  have hF : 0 ≤ F := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have crude (X : Fin n → ℝ) : histLoss f X (flat lam K X) ≤ 2 * n^2 + F :=
    (flatTree_full lam K X).1.loss_crude hn0 hf h0 X
  have hm : Measurable fun X : Fin n → ℝ => histLoss f X (flat lam K X) :=
    (flat_rule n lam K).measurable_comp (JumpRisk.measurable_histLoss_memLp hf)
  have hint : Integrable (fun X => histLoss f X (flat lam K X)) (GeneralPilot.sampleLaw f n) :=
    Integrable.of_bound hm.aestronglyMeasurable (2 * n^2 + F) (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (histLoss_nonneg _ _ _)]; exact crude X)
  refine ⟨hint, fun T hT hTm => ?_⟩
  have hTH : ∀ i ∈ T, Heavy K f n i := fun i hi => heavy_of_massive hK0 hT hTm hi
  have hw : ∀ i ∈ T, 0 ≤ noise f n i := fun i hi => (noise_pos hn hK (hTH i hi)).le
  have hB := hT.bias_nonneg hf h1
  have hb : MeasurableSet {X : Fin n → ℝ | ¬ Fine K f X} := (measurableSet_fine K f).compl
  let M (X : Fin n → ℝ) : ℝ := ∑ i ∈ T, 2 * {X : Fin n → ℝ | Fine K f X}.indicator (fun X => miss f X i) X
  let E (X : Fin n → ℝ) : ℝ := {X : Fin n → ℝ | ¬ Fine K f X}.indicator (fun _ => 2 * (n:ℝ)^2 + F) X
  let A : ℝ := 5 * bias f T + 4 * lam * ∑ i ∈ T, noise f n i
  have hA : 0 ≤ A := by
    have := Finset.sum_nonneg hw
    simp only [A]; positivity
  have hM0 (X) : 0 ≤ M X := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  have pw (X : Fin n → ℝ) : histLoss f X (flat lam K X) ≤ A + M X + excess K lam f T X + E X := by
    have e0 := excess_nonneg (lam := lam) (f := f) hn hK T X
    by_cases hX : Fine K f X
    · have hS := flatTree_full lam K X
      have hSH : ∀ i ∈ flatTree lam K X, Heavy K f n i := fun i hi => heavy_of_full hX hS hi
      have c1 := flat_compare hn0 hlam0 hf h1 hX hS.1 hT hSH hTH (flatTree_best lam K X (full_of_massive hK0 hX hT hTm))
      have c2 := le_excess (lam := lam) hn hK hX hS.1 hT hSH
      have e1 : E X = 0 := indicator_of_notMem (by simpa using hX) _
      have e2 : ∑ i ∈ T, (4 * lam * noise f n i + 2 * miss f X i) = 4 * lam * ∑ i ∈ T, noise f n i + M X := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [indicator_of_mem (by exact hX)]
      rw [e1]; rw [e2] at c1
      change histLoss f X (leafBins _) ≤ _
      simp only [A]; linarith
    · have e1 : E X = 2 * (n:ℝ)^2 + F := indicator_of_mem (by exact hX) _
      rw [e1]; linarith [crude X, hM0 X]
  have mi (i) (hi' : i ∈ T) := miss_mean hn hK h0 h1 hi (hTH i hi')
  have iM : Integrable M (GeneralPilot.sampleLaw f n) := integrable_finsetSum _ fun i hi => (mi i hi).1.const_mul 2
  obtain ⟨iX, mX⟩ := excess_mean hn hK hlam h0 h1 hf hT
  have iE : Integrable E (GeneralPilot.sampleLaw f n) := (integrable_const _).indicator hb
  have mM : ∫ X, M X ∂GeneralPilot.sampleLaw f n ≤ 512 * ∑ i ∈ T, noise f n i := by
    simp only [M]
    rw [integral_finsetSum _ fun i hi => (mi i hi).1.const_mul 2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [integral_const_mul]; linarith [(mi i hi).2]
  have mE : ∫ X, E X ∂GeneralPilot.sampleLaw f n ≤ 16 / n^2 * (1 + F) := by
    have e : ∫ X, E X ∂GeneralPilot.sampleLaw f n =
        (GeneralPilot.sampleLaw f n).real {X | ¬ Fine K f X} * (2 * (n:ℝ)^2 + F) := by
      simp only [E]; rw [integral_indicator hb, setIntegral_const]; simp
    rw [e]
    refine (mul_le_mul_of_nonneg_right (fine_prob hn0 hK h0 h1 hi) (by positivity)).trans ?_
    have h3 : 8 / (n:ℝ)^4 * (2 * n^2 + F) = 16 / n^2 + 8 / n^2 * (F / n^2) := by field_simp; ring
    have h4 : F / (n:ℝ)^2 ≤ F := div_le_self hF (by nlinarith)
    have h5 : 0 ≤ 8 / (n:ℝ)^2 := by positivity
    have h6 : 16 / (n:ℝ)^2 = 2 * (8 / n^2) := by ring
    rw [h3, h6]
    nlinarith [mul_le_mul_of_nonneg_left h4 h5, mul_nonneg h5 hF]
  have i1 : Integrable (fun X => A + M X) (GeneralPilot.sampleLaw f n) := (integrable_const A).add iM
  have i2 : Integrable (fun X => A + M X + excess K lam f T X) (GeneralPilot.sampleLaw f n) := i1.add iX
  refine (integral_mono hint (i2.add iE) pw).trans ?_
  have e : ∫ X, (A + M X + excess K lam f T X + E X) ∂GeneralPilot.sampleLaw f n = A +
      ∫ X, M X ∂GeneralPilot.sampleLaw f n + ∫ X, excess K lam f T X ∂GeneralPilot.sampleLaw f n +
        ∫ X, E X ∂GeneralPilot.sampleLaw f n := by
    rw [integral_add i2 iE, integral_add i1 iX, integral_add (integrable_const A) iM]; simp
  refine e.trans_le ?_
  have hW := Finset.sum_nonneg hw
  have z1 := mul_le_mul_of_nonneg_right hlam hB
  have z2 := mul_le_mul_of_nonneg_right hlam hW
  have z3 := mul_le_mul_of_nonneg_right hlam (show (0:ℝ) ≤ 1/n by positivity)
  have z5 : (0:ℝ) ≤ 1/n := by positivity
  have z4 : 5 * lam / n = 5 * (lam * (1/n)) := by ring
  rw [z4]
  simp only [A]
  linarith

end OracleCount.PrunedTree.Flat
