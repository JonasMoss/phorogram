module

public import SharpRisk.Constant
import Mathlib.Tactic

/-! # One third of the constant is bias, two thirds are noise

The constant C is the least cost per unit of length of a partition of a long interval. A bin of
length l costs l³/12 (bias) plus (ΔW)²/l (noise). Weigh the bias by r³. By scaling, the least cost
becomes r C. Any partitions with cost near C can be used in the weighted problem, so their bias B
satisfies r C ≤ C + (r³ - 1) B. Let r tend to 1 from both sides: B = C/3. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk

/-! ### Partitions -/

/-- Total cost of the bins with ends i, the knots ks, and m, in this order. -/
def total (c : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℕ → ℝ
  | i, [], m => c i m
  | i, k :: ks, m => c i k + total c k ks m

/-- The knots ks lie strictly between i and m, in increasing order. -/
def Knots : ℕ → List ℕ → ℕ → Prop
  | i, [], m => i < m
  | i, k :: ks, m => i < k ∧ Knots k ks m

variable {c c' : ℕ → ℕ → ℝ} {m : ℕ} {ks : List ℕ}

theorem Knots.lt : ∀ {ks : List ℕ} {i m : ℕ}, Knots i ks m → i < m
  | [], _, _, h => h
  | _ :: _, _, _, h => h.1.trans h.2.lt

theorem opt_le_total : ∀ {ks : List ℕ} {i : ℕ}, Knots i ks m → opt c m ≤ opt c i + total c i ks m
  | [], _, h => opt_le c h
  | _ :: _, _, h => by
    have h1 := opt_le c h.1
    have h2 := opt_le_total h.2
    rw [total]; linarith

theorem total_append (c : ℕ → ℕ → ℝ) : ∀ (ks : List ℕ) (i k m : ℕ),
    total c i (ks ++ [k]) m = total c i ks k + c k m
  | [], _, _, _ => rfl
  | k' :: ks, i, k, m => by
    change c i k' + total c k' (ks ++ [k]) m = c i k' + total c k' ks k + c k m
    rw [total_append c ks]; ring

theorem knots_append : ∀ {ks : List ℕ} {i k m : ℕ}, Knots i ks k → k < m → Knots i (ks ++ [k]) m
  | [], _, _, _, h, h' => ⟨h, h'⟩
  | _ :: _, _, _, _, h, h' => ⟨h.1, knots_append h.2 h'⟩

/-- `opt c m` is the least total cost over all partitions of {0, …, m}. -/
theorem opt_attained (c : ℕ → ℕ → ℝ) (hm : 0 < m) : ∃ ks, Knots 0 ks m ∧ total c 0 ks m = opt c m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨i, hi, he⟩ := opt_eq c hm
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact ⟨[], hi, by rw [he, opt_zero, zero_add]; rfl⟩
    · obtain ⟨ks, h1, h2⟩ := ih i hi h0
      exact ⟨ks ++ [i], knots_append h1 hi, by rw [total_append, h2, he]⟩

theorem total_combine (x y : ℝ) : ∀ (ks : List ℕ) (i m : ℕ),
    total (fun i j => x * c i j + y * c' i j) i ks m = x * total c i ks m + y * total c' i ks m
  | [], _, _ => rfl
  | k :: ks, i, m => by
    change x * c i k + y * c' i k + total _ k ks m =
      x * (c i k + total c k ks m) + y * (c' i k + total c' k ks m)
    rw [total_combine x y ks]; ring

theorem total_nonneg (h : ∀ i j, i < j → 0 ≤ c i j) : ∀ {ks : List ℕ} {i : ℕ}, Knots i ks m →
    0 ≤ total c i ks m
  | [], _, h1 => h _ _ h1
  | _ :: _, _, h1 => add_nonneg (h _ _ h1.1) (total_nonneg h h1.2)

/-- The cost is at most the sum of the costs of all bins. -/
theorem total_le (h : ∀ i j, i < j → 0 ≤ c i j) : ∀ {ks : List ℕ} {i : ℕ}, Knots i ks m →
    total c i ks m ≤ ∑ p ∈ (Finset.Ico i m ×ˢ Finset.range (m+1)).filter (fun p => p.1 < p.2),
      c p.1 p.2
  | [], i, h1 => by
    have h1 : i < m := h1
    exact Finset.single_le_sum (f := fun p : ℕ × ℕ => c p.1 p.2) (fun p hp => h _ _ (Finset.mem_filter.mp hp).2)
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, h1⟩,
        Finset.mem_range.mpr (Nat.lt_succ_self m)⟩, h1⟩ : (i, m) ∈ _)
  | k :: ks, i, h1 => by
    refine (add_le_add le_rfl (total_le h h1.2)).trans ?_
    have h2 := h1.2.lt
    rw [← Finset.sum_insert (a := (i, k)) (f := fun p : ℕ × ℕ => c p.1 p.2) (by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, not_and, and_imp]
      intro h3; have := h1.1; omega)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun p hp _ => h _ _ (Finset.mem_filter.mp hp).2
    have h3 := h1.1
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range]; omega
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hp ⊢
      omega

/-! ### Bias and noise -/

/-- The bias of the bin of the cells i, …, j-1 of width δ: its length cubed, over 12. -/
def biasCost (δ : ℝ) (i j : ℕ) : ℝ := (((j:ℝ) - i) * δ)^3 / 12

/-- Its noise (ΔW)² / length, where W has the increment √δ g l over the cell l. -/
def noiseCost (δ : ℝ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (∑ l ∈ Finset.Ico i j, √δ * g l)^2 / (((j:ℝ) - i) * δ)

theorem noiseCost_eq {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) (i j : ℕ) :
    noiseCost δ g i j = (∑ l ∈ Finset.Ico i j, g l)^2 / ((j:ℝ) - i) := by
  rw [noiseCost, ← Finset.mul_sum, mul_pow, Real.sq_sqrt hδ.le, mul_comm δ,
    mul_div_mul_right _ _ hδ.ne']

theorem modelCost_split {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (g : ℕ → ℝ) :
    modelCost a 1 δ g = fun i j => a^2 * biasCost δ i j + 1 * noiseCost δ g i j := by
  funext i j; rw [noiseCost_eq hδ, modelCost, biasCost]; ring

theorem biasCost_nonneg {δ : ℝ} (hδ : 0 < δ) {i j : ℕ} (h : i < j) : 0 ≤ biasCost δ i j := by
  have : (0:ℝ) < (j:ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr h)
  unfold biasCost; positivity

theorem noiseCost_nonneg {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) {i j : ℕ} (h : i < j) :
    0 ≤ noiseCost δ g i j := by
  have : (0:ℝ) < (j:ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr h)
  unfold noiseCost; positivity

/-- A partition of the cells 0, …, m-1 that depends measurably on the path. -/
structure Partition (m : ℕ) (π : (ℕ → ℝ) → List ℕ) : Prop where
  knots : ∀ g, Knots 0 (π g) m
  meas : ∀ ks, MeasurableSet {g | π g = ks}

/-- Mean bias of the partition π of m cells of width δ. -/
def meanBias (δ : ℝ) (m : ℕ) (π : (ℕ → ℝ) → List ℕ) : ℝ :=
  ∫ g, total (biasCost δ) 0 (π g) m ∂gaussLaw

/-- Mean noise of the partition. -/
def meanNoise (δ : ℝ) (m : ℕ) (π : (ℕ → ℝ) → List ℕ) : ℝ :=
  ∫ g, total (noiseCost δ g) 0 (π g) m ∂gaussLaw

variable {δ : ℝ} {π : (ℕ → ℝ) → List ℕ}

theorem total_meas {c : (ℕ → ℝ) → ℕ → ℕ → ℝ} (h : ∀ i j, Measurable fun g => c g i j) :
    ∀ (ks : List ℕ) (i : ℕ), Measurable fun g => total (c g) i ks m
  | [], i => h i m
  | k :: ks, i => (h i k).add (total_meas h ks k)

theorem Partition.integrable (hπ : Partition m π) {c : (ℕ → ℝ) → ℕ → ℕ → ℝ}
    (h0 : ∀ g i j, i < j → 0 ≤ c g i j) (hm : ∀ i j, Measurable fun g => c g i j)
    (hi : ∀ i j, Integrable (fun g => c g i j) gaussLaw) :
    Integrable (fun g => total (c g) 0 (π g) m) gaussLaw := by
  have h1 : Measurable fun g => total (c g) 0 (π g) m := by
    intro s hs
    have e : (fun g => total (c g) 0 (π g) m) ⁻¹' s =
        ⋃ ks, {g | π g = ks} ∩ (fun g => total (c g) 0 ks m) ⁻¹' s := by ext g; simp
    rw [e]
    exact MeasurableSet.iUnion fun ks => (hπ.meas ks).inter (total_meas hm ks 0 hs)
  refine (integrable_finsetSum ((Finset.Ico 0 m ×ˢ Finset.range (m+1)).filter
    (fun p : ℕ × ℕ => p.1 < p.2)) fun p _ => hi p.1 p.2).mono'
    h1.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (total_nonneg (h0 g) (hπ.knots g))]
  exact total_le (h0 g) (hπ.knots g)

theorem bias_int (hδ : 0 < δ) (hπ : Partition m π) :
    Integrable (fun g => total (biasCost δ) 0 (π g) m) gaussLaw :=
  hπ.integrable (c := fun _ => biasCost δ) (fun _ _ _ h => biasCost_nonneg hδ h)
    (fun _ _ => measurable_const) fun _ _ => integrable_const _

theorem noise_int (hδ : 0 < δ) (hπ : Partition m π) :
    Integrable (fun g => total (noiseCost δ g) 0 (π g) m) gaussLaw := by
  have e (i j) : (fun g => noiseCost δ g i j) = fun g => modelCost 0 1 δ g i j := by
    funext g; rw [noiseCost_eq hδ, modelCost]; ring
  exact hπ.integrable (fun g _ _ h => noiseCost_nonneg hδ g h)
    (fun i j => by rw [e]; exact modelCost_measurable 0 1 δ i j)
    fun i j => by rw [e]; exact modelCost_integrable 0 1 δ i j

/-- **The weighted problem.** Any partition has weighted cost at least r C per unit of length,
if the bias has weight r³. -/
theorem weighted_ge (hδ : 0 < δ) (hm : 0 < m) (hπ : Partition m π) {r : ℝ} (hr : 0 < r) :
    r * sharpC * (m*δ) ≤ r^3 * meanBias δ m π + meanNoise δ m π := by
  have h1 := modelRisk_ge (Real.sqrt_nonneg (r^3)) zero_le_one hδ hm
  have h2 : (√(r^3) * 1)^(2/3:ℝ) = r := by
    rw [mul_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      ← Real.rpow_mul hr.le]
    norm_num
  rw [h2, mul_comm sharpC] at h1
  refine h1.trans ?_
  rw [meanBias, meanNoise, ← integral_const_mul,
    ← integral_add ((bias_int hδ hπ).const_mul _) (noise_int hδ hπ)]
  refine integral_mono (modelOpt_integrable _ _ _ _)
    (((bias_int hδ hπ).const_mul _).add (noise_int hδ hπ)) fun g => ?_
  have h3 := opt_le_total (c := modelCost (√(r^3)) 1 δ g) (hπ.knots g)
  rw [opt_zero, zero_add] at h3
  refine h3.trans_eq ?_
  rw [modelCost_split hδ, total_combine, Real.sq_sqrt (by positivity), one_mul]

/-- **One third is bias.** Take partitions of longer and longer intervals, or of any others, whose
mean cost per unit of length tends to the least possible value C. Then their mean bias per unit of
length tends to C/3 and their mean noise to 2C/3. -/
theorem cost_shares {δ : ℕ → ℝ} {m : ℕ → ℕ} {π : ℕ → (ℕ → ℝ) → List ℕ} (hδ : ∀ q, 0 < δ q)
    (hm : ∀ q, 0 < m q) (hπ : ∀ q, Partition (m q) (π q))
    (h : Tendsto (fun q => (meanBias (δ q) (m q) (π q) + meanNoise (δ q) (m q) (π q)) /
      (m q * δ q)) atTop (𝓝 sharpC)) :
    Tendsto (fun q => meanBias (δ q) (m q) (π q) / (m q * δ q)) atTop (𝓝 (sharpC/3)) ∧
    Tendsto (fun q => meanNoise (δ q) (m q) (π q) / (m q * δ q)) atTop (𝓝 (2*sharpC/3)) := by
  set B := fun q => meanBias (δ q) (m q) (π q) / (m q * δ q)
  set c := fun q => (meanBias (δ q) (m q) (π q) + meanNoise (δ q) (m q) (π q)) / (m q * δ q)
  have key (r : ℝ) (hr : 0 < r) (q) : r * sharpC ≤ c q + (r^3 - 1) * B q := by
    have hT : 0 < (m q:ℝ) * δ q := mul_pos (Nat.cast_pos.mpr (hm q)) (hδ q)
    have h1 := (le_div_iff₀ hT).mpr (weighted_ge (hδ q) (hm q) (hπ q) hr)
    refine h1.trans_eq ?_
    simp only [c, B]; ring
  have hcont : Tendsto (fun r : ℝ => sharpC / (r^2+r+1)) (𝓝 1) (𝓝 (sharpC/3)) := by
    have : ContinuousAt (fun r : ℝ => sharpC / (r^2+r+1)) 1 :=
      continuousAt_const.div (by fun_prop) (by norm_num)
    have h1 := this.tendsto
    norm_num at h1; exact h1
  have hB : Tendsto B atTop (𝓝 (sharpC/3)) := by
    refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨r, h1, h2⟩ := (((hcont.mono_left nhdsWithin_le_nhds).eventually_const_lt hy).and
        (self_mem_nhdsWithin : Ioi (1:ℝ) ∈ 𝓝[>] 1)).exists
      have h2 : 1 < r := h2
      have h3 : 0 < r^3 - 1 := by nlinarith [mul_pos (sub_pos.mpr h2) (by positivity : 0 < r^2+r+1)]
      have h4 : Tendsto (fun q => (r * sharpC - c q) / (r^3-1)) atTop
          (𝓝 ((r * sharpC - sharpC) / (r^3-1))) := (h.const_sub _).div_const _
      have h5 : (r * sharpC - sharpC) / (r^3-1) = sharpC / (r^2+r+1) := by
        rw [div_eq_div_iff h3.ne' (by positivity)]; ring
      rw [h5] at h4
      filter_upwards [h4.eventually_const_lt h1] with q hq
      exact hq.trans_le ((div_le_iff₀ h3).mpr (by linarith [key r (by linarith) q]))
    · obtain ⟨r, h1, h2⟩ := (((hcont.mono_left nhdsWithin_le_nhds).eventually_lt_const hy).and
        (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
      have h3 : 0 < 1 - r^3 := by
        nlinarith [mul_pos (sub_pos.mpr h2.2) (by have := h2.1; positivity : 0 < r^2+r+1)]
      have h4 : Tendsto (fun q => (c q - r * sharpC) / (1-r^3)) atTop
          (𝓝 ((sharpC - r * sharpC) / (1-r^3))) := (h.sub_const _).div_const _
      have h5 : (sharpC - r * sharpC) / (1-r^3) = sharpC / (r^2+r+1) := by
        rw [div_eq_div_iff h3.ne' (by have := h2.1; positivity)]; ring
      rw [h5] at h4
      filter_upwards [h4.eventually_lt_const h1] with q hq
      exact ((le_div_iff₀ h3).mpr (by linarith [key r h2.1 q])).trans_lt hq
  refine ⟨hB, ?_⟩
  have h1 := h.sub hB
  rw [show sharpC - sharpC/3 = 2*sharpC/3 by ring] at h1
  refine h1.congr fun q => ?_
  simp only [c, B]; ring

/-- A best partition can be chosen measurably. Its mean cost is `modelRisk 1 1 δ m`. -/
theorem exists_best (hδ : 0 < δ) (hm : 0 < m) : ∃ π, Partition m π ∧
    meanBias δ m π + meanNoise δ m π = modelRisk 1 1 δ m := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (List ℕ)
  have hex (g : ℕ → ℝ) : ∃ i, Knots 0 (e i) m ∧
      total (modelCost 1 1 δ g) 0 (e i) m = opt (modelCost 1 1 δ g) m := by
    obtain ⟨ks, h1, h2⟩ := opt_attained (modelCost 1 1 δ g) hm
    obtain ⟨i, rfl⟩ := he ks
    exact ⟨i, h1, h2⟩
  have hN : Measurable fun g => Nat.find (hex g) := measurable_find hex fun i =>
    (MeasurableSet.const _).inter (measurableSet_eq_fun
      (total_meas (fun i j => modelCost_measurable 1 1 δ i j) _ _) (modelOpt_measurable 1 1 δ m))
  have hπ : Partition m fun g => e (Nat.find (hex g)) :=
    ⟨fun g => (Nat.find_spec (hex g)).1,
      fun ks => hN (MeasurableSet.of_discrete (s := {i | e i = ks}))⟩
  refine ⟨_, hπ, ?_⟩
  rw [meanBias, meanNoise, ← integral_add (bias_int hδ hπ) (noise_int hδ hπ), modelRisk]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only
  refine Eq.trans ?_ (Nat.find_spec (hex g)).2
  generalize e (Nat.find (hex g)) = ks
  rw [modelCost_split hδ, total_combine]; ring

/-- The best partitions of intervals of length q with cells of width 1/q satisfy the hypotheses of
`cost_shares`, so they have the shares 1/3 and 2/3. -/
theorem best_shares : ∃ π : ℕ → (ℕ → ℝ) → List ℕ,
    (∀ q, 0 < q → Partition (q*q) (π q) ∧
      meanBias (1/q) (q*q) (π q) + meanNoise (1/q) (q*q) (π q) = modelRisk 1 1 (1/q) (q*q)) ∧
    Tendsto (fun q : ℕ => meanBias (1/q) (q*q) (π q) / q) atTop (𝓝 (sharpC/3)) ∧
    Tendsto (fun q : ℕ => meanNoise (1/q) (q*q) (π q) / q) atTop (𝓝 (2*sharpC/3)) := by
  have h1 (q : ℕ) : ∃ π, 0 < q → Partition (q*q) π ∧
      meanBias (1/q) (q*q) π + meanNoise (1/q) (q*q) π = modelRisk 1 1 (1/q) (q*q) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact ⟨fun _ => [], fun h => (lt_irrefl _ h).elim⟩
    · obtain ⟨π, h⟩ := exists_best (δ := 1/q) (one_div_pos.mpr (Nat.cast_pos.mpr hq))
        (Nat.mul_pos hq hq)
      exact ⟨π, fun _ => h⟩
  choose π hπ using h1
  have hl := modelRisk_tendsto (a := 1) (b := 1) zero_le_one zero_le_one
  rw [mul_one, Real.one_rpow, mul_one] at hl
  have e (q : ℕ) : ((((q+1)*(q+1) : ℕ):ℝ) * (1/((q+1:ℕ):ℝ))) = ((q+1:ℕ):ℝ) := by
    push_cast; field_simp
  have H := cost_shares (δ := fun q => 1/((q+1:ℕ):ℝ)) (m := fun q => (q+1)*(q+1))
    (π := fun q => π (q+1)) (fun q => by positivity) (fun q => by positivity)
    (fun q => (hπ (q+1) q.succ_pos).1) (by
      simp only [e]
      refine ((tendsto_add_atTop_iff_nat 1).mpr hl).congr fun q => ?_
      rw [(hπ (q+1) q.succ_pos).2])
  simp only [e] at H
  exact ⟨π, hπ, (tendsto_add_atTop_iff_nat 1).mp H.1, (tendsto_add_atTop_iff_nat 1).mp H.2⟩

end OracleCount.SharpRisk
