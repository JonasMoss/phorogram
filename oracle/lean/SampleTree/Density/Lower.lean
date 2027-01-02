import SampleTree.Density.Signs
import SampleTree.Density.TwoCopies

/-! # The lower bound for densities -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SampleTree

variable {M K c E X : ℝ} {n N : ℕ} {f : ℝ → ℝ} {Θ : Set (ℝ → ℝ)} {B : Set ℝ}

lemma DensityLE.bd (h : DensityLE M f) : Bd f :=
  .of_le h.meas fun x => abs_le.2 ⟨by linarith [h.nonneg x, h.le x], h.le x⟩
lemma DensityLE.avg (h : DensityLE M f) : avg f = 1 := by rw [avg_eq, h.mass]
lemma DensityLE.one_le (h : DensityLE M f) : 1 ≤ M := h.avg ▸ (avg_mem h.bd h.nonneg h.le).2

lemma Swapped.mem_class (hΘ : ClosedClass Θ) {a b : ℝ → ℝ} (h : Swapped a b) (ha : a ∈ Θ) : b ∈ Θ := by
  induction h with
  | refl => exact ha
  | swap I _ ih => exact hΘ.swap _ ih I

/-- A prior bounds the risk, after its functions are multiplied by √c. -/
lemma DPrior.risk_le (hn : 1 ≤ n) (h : DPrior c n f E X B) (hB : B ⊆ Icc (-K) K) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hK : Real.sqrt c * K ≤ 1/2) (hX : 0 < X) (hΘ : ClosedClass Θ) (hf : f ∈ Θ)
    {est : Survey.Sample n → ℝ → ℝ} (hest : Measurable (Function.uncurry est)) :
    ENNReal.ofReal ((c * E - 4 * Real.log X) / n) ≤ ⨆ f ∈ Θ, sampleRisk est f := by
  obtain ⟨ι, _, _, a, θ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set κ := Real.sqrt c with hκ
  have k0 : 0 ≤ κ := Real.sqrt_nonneg _
  have k1 : κ ≤ 1 := Real.sqrt_le_one.2 hc1
  have k2 : κ * κ = c := Real.mul_self_sqrt hc
  have bd : ∀ y ∈ B, |κ * y| ≤ 1/2 := fun y hy => by
    rw [abs_mul, abs_of_nonneg k0]
    exact (mul_le_mul_of_nonneg_left (abs_le.2 (hB hy)) k0).trans hK
  have ba : ∀ i, Bd (a i) := fun i => bd_of (h1 i) (h2 i) hB
  have bt : ∀ i, Bd (θ i) := fun i => (h5 i).bd (ba i)
  have ht : ∀ i x, θ i x ∈ B := fun i => (h5 i).mem (h2 i)
  have e : ∀ i j, avg (fun x => κ * θ i x * (κ * θ j x)) = c * avg fun x => θ i x * θ j x := fun i j => by
    rw [← k2, ← avg_smul]; congr 1; funext x; ring
  obtain ⟨i, hi⟩ := two_samples (n := n) (θ := fun i x => κ * θ i x) (E := c * E / n) (X := X) hn
    (fun i => ((bt i).smul κ).1) (fun i x => bd _ (ht i x)) (fun i => by rw [avg_smul, h6, mul_zero])
    (fun i => by simp only [sq, e]; rw [← h7 i]; simp only [sq]; field_simp) hX
    (by simp only [e]; convert h8 using 4; ring) hest
  have e1 : c * E / n - 4 / n * Real.log X = (c * E - 4 * Real.log X) / n := by ring
  rw [e1] at hi
  refine hi.trans (le_iSup₂_of_le (fun x => 1 + κ * θ i x) ?_ le_rfl)
  refine ((h5 i).comp fun y => 1 + κ * y).mem_class hΘ (hΘ.shrink f hf _ ?_ (fun x => ?_) fun I => ?_)
  · refine ⟨((ba i).smul κ).1.const_add 1, fun x => ?_, fun x => ?_, ?_⟩
    · linarith [(abs_le.1 (bd _ (h2 i x))).1]
    · linarith [(abs_le.1 (bd _ (h2 i x))).2]
    · rw [← avg_eq, avg_add (.const _) ((ba i).smul κ), avg_const, avg_smul, h3, mul_zero, add_zero]
  · linarith [(abs_le.1 (bd _ (h2 i x))).1]
  · rw [haar_le_iff, step_congr (g := fun x => κ * a i x) (t := 1) (fun _ _ => rfl) ((ba i).smul κ), step_smul, abs_mul,
      abs_of_nonneg k0]
    exact (mul_le_of_le_one_left (abs_nonneg _) k1).trans (h4 i I)

/-- What a bound r/n on the risk says about f. -/
lemma lower_real {r : ℝ} (hM : 1 ≤ M) (h1 : 2^N ≤ (n:ℝ)) (h2 : (n:ℝ) ≤ 2 * 2^N) (hf : DensityLE M f) (hr : 0 ≤ r)
    (H : ∀ {c E X K B}, DPrior c n f E X B → B ⊆ Icc (-K) K → 0 ≤ c → c ≤ 1 → Real.sqrt c * K ≤ 1/2 → 0 < X →
      c * E - 4 * Real.log X ≤ r) :
    ∃ T, IsTree T ∧ T ⊆ words N ∧
      (∑ I ∈ words N, (if I ∈ T then 1 else wt n f I ^ 2)) + n * res N f ≤ 110000 * M^2 * r := by
  have hM0 : 0 < M := by linarith
  have hp2 : (1:ℝ) ≤ 2^N := one_le_pow₀ one_le_two
  have hn : (1:ℝ) ≤ n := hp2.trans h1
  obtain ⟨d0, d1⟩ := slack_mem hn
  have a1 := H (signs_prior hM N n f h1 h2 hf.bd hf.nonneg hf.le) subset_rfl zero_le_one le_rfl
    (by rw [Real.sqrt_one]; linarith) (Real.exp_pos _)
  rw [Real.log_exp] at a1
  have r0 : 0 ≤ n * res N f := mul_nonneg (by linarith) (res_nonneg _ _)
  have v0 : 0 ≤ ∑ I ∈ words N, min 1 (wt n f I ^ 2) := Finset.sum_nonneg fun _ _ => le_min zero_le_one (sq_nonneg _)
  have a2 : signEnergy M N n f ≤ 4/3 * r := by linarith
  have a3 : 0 ≤ n * res N f / (64 * M^2) := by positivity
  rw [signEnergy] at a2
  have a4 : ∑ I ∈ words N, min 1 (wt n f I ^ 2) ≤ 192 * r := by linarith
  have a5 : n * res N f ≤ 86 * M^2 * r := by
    have : n * res N f / (64 * M^2) ≤ 4/3 * r := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith [mul_nonneg hr (sq_nonneg M)]
  obtain ⟨T, t1, t2, t3⟩ := exists_tree N (wt n f)
  refine ⟨T, t1, t2, ?_⟩
  have hs : ∑ I ∈ words N, min 1 (wt n f I ^ 2) = count N (wt n f) + ∑ I ∈ words N, small (wt n f I) := by
    rw [count]; push_cast; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    unfold small; split_ifs with h
    · simp [h]
    · simp [(not_le.1 h).le]
  have s0 : 0 ≤ ∑ I ∈ words N, small (wt n f I) := Finset.sum_nonneg fun I _ => by
    unfold small; split_ifs <;> positivity
  have hk : ((2 * count N (wt n f) - 1 : ℕ) : ℝ) ≤ 2 * count N (wt n f) := by exact_mod_cast Nat.sub_le _ _
  have hc : (1:ℝ)/(100*M^2) ≤ 1/5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨Hd, b0, b1, b2, b3⟩ := hidden (by positivity) hc N n f h1 hf.bd hf.nonneg hf.le
  have hsq : Real.sqrt (1/(100*M^2)) = 1/(10*M) := by
    rw [show 1/(100*M^2) = (1/(10*M))^2 by field_simp; ring]; exact Real.sqrt_sq (by positivity)
  have b4 := H ((b3 0 le_rfl).2 (by linarith)) subset_rfl (by positivity) (hc.trans (by norm_num))
    (by rw [hsq, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) (by positivity)
  rw [mul_zero, Real.exp_zero, one_mul, Real.log_pow, add_zero] at b4
  have hl := Real.log_two_lt_d9
  have hl' : ((2 * count N (wt n f) - 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * count N (wt n f) * 0.7 :=
    mul_le_mul hk (by linarith) (Real.log_nonneg one_le_two) (by positivity)
  have b5 : 1/(100*M^2) * Hd ≤ 1077 * r := by linarith
  have b6 : Hd ≤ 107700 * M^2 * r := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at b5; linarith
  have b7 : r ≤ M^2 * r := le_mul_of_one_le_left hr (one_le_pow₀ hM)
  linarith

/-- The cost of a tree of long intervals. -/
lemma flatCost_le (hn : 1 ≤ n) (hf : Bd f) {T : Finset Node} (hT : IsTree T) (h : T ⊆ words N) :
    flatCost n f ≤ ENNReal.ofReal (((∑ I ∈ words N, (if I ∈ T then 1 else wt n f I ^ 2)) + n * res N f) / n) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  refine (iInf₂_le T hT).trans ?_
  have e : ∀ I, (if I ∈ T then 0 else ENNReal.ofReal (haar f I ^ 2)) =
      (if I ∈ words N then (if I ∈ T then 0 else ENNReal.ofReal (haar f I ^ 2)) else 0) +
        if I ∈ words N then 0 else ENNReal.ofReal (haar f I ^ 2) := fun I => by
    by_cases h1 : I ∈ words N
    · simp [h1]
    · have h2 : I ∉ T := fun h2 => h1 (h h2)
      simp [h1, h2]
  have e2 : ∀ I, (if I ∈ T then 1 else wt n f I ^ 2) / n = (if I ∈ T then 0 else haar f I ^ 2) + if I ∈ T then 1/(n:ℝ) else 0 := fun I => by
    split_ifs
    · rw [zero_add]
    · rw [wt_sq hn0.le, haar_sq]; field_simp; ring
  have e3 : ENNReal.ofReal (1/n) * T.card = ENNReal.ofReal (∑ I ∈ words N, if I ∈ T then 1/(n:ℝ) else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 h, Finset.sum_const, nsmul_eq_mul, mul_comm,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  rw [tsum_congr e, tsum_add, parseval_tail N hf, tsum_eq_sum (s := words N) fun I hI => ite_eq_right hI, Real.sq_sqrt (by positivity), e3,
    add_div, Finset.sum_div, mul_div_cancel_left₀ _ hn0.ne']
  have n1 : 0 ≤ ∑ I ∈ words N, if I ∈ T then 0 else haar f I ^ 2 := Finset.sum_nonneg fun I _ => by split_ifs <;> positivity
  have n2 : 0 ≤ ∑ I ∈ words N, if I ∈ T then 1/(n:ℝ) else 0 := Finset.sum_nonneg fun I _ => by split_ifs <;> positivity
  rw [Finset.sum_congr rfl fun I _ => e2 I, Finset.sum_add_distrib, ENNReal.ofReal_add (add_nonneg n1 n2) (res_nonneg _ _),
    ENNReal.ofReal_add n1 n2, add_right_comm]
  refine le_of_eq ?_
  congr 2
  rw [ENNReal.ofReal_sum_of_nonneg fun I _ => by split_ifs <;> positivity]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [ite_eq_left hI]; split_ifs <;> simp

/-- **The lower bound.** -/
theorem lower_density (hn : 1 ≤ n) (hΘ : ClosedClass Θ) (hM : ∀ f ∈ Θ, DensityLE M f) (hf : f ∈ Θ)
    {est : Survey.Sample n → ℝ → ℝ} (hest : Measurable (Function.uncurry est)) :
    flatCost n f ≤ ENNReal.ofReal (110000 * M^2) * ⨆ f ∈ Θ, sampleRisk est f := by
  have hd := hM f hf
  have hM1 := hd.one_le
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  by_cases hR : ⨆ f ∈ Θ, sampleRisk est f = ∞
  · rw [hR, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  obtain ⟨r, hr⟩ : ∃ r, r = (⨆ f ∈ Θ, sampleRisk est f).toReal := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ ENNReal.toReal_nonneg
  have hr' : ⨆ f ∈ Θ, sampleRisk est f = ENNReal.ofReal r := by rw [hr, ENNReal.ofReal_toReal hR]
  rw [hr']
  obtain ⟨T, t1, t2, t3⟩ := lower_real (N := Nat.log 2 n) (n := n) (r := n * r) hM1
    (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    (by have := (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n).le; rw [pow_succ, mul_comm] at this; exact_mod_cast this)
    hd (by positivity) fun h hB hc hc1 hK hX => by
      have := h.risk_le hn hB hc hc1 hK hX hΘ hf hest
      rw [hr', ENNReal.ofReal_le_ofReal_iff hr0, div_le_iff₀ hn0] at this; linarith
  refine (flatCost_le hn hd.bd t1 t2).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hn0]; linarith

end SampleTree
