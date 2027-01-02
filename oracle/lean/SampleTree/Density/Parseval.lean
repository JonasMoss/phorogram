import SampleTree.Density.Haar

/-! # The squared Haar coefficients add up to the squared distance from the mean

`res N f` is the squared distance of f from its averages over the dyadic intervals of length 2^(-N). It tends to 0, and it
is the sum of the squared coefficients of all intervals of at most this length. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace SampleTree

variable {f g : ℝ → ℝ}

/-- The squared distance of f from its averages over the dyadic intervals of length 2^(-N). -/
def res : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => avg fun x => (f x - avg f)^2
  | N + 1, f => (res N (half false f) + res N (half true f)) / 2

lemma res_nonneg (N : ℕ) (f : ℝ → ℝ) : 0 ≤ res N f := by
  induction N generalizing f with
  | zero => exact avg_nonneg fun _ => sq_nonneg _
  | succ N ih => have := ih (half false f); have := ih (half true f); rw [res]; positivity

lemma avg_mono' (hf : Bd f) (hg : Bd g) (h : ∀ x ∈ Ico (0:ℝ) 1, f x ≤ g x) : avg f ≤ avg g :=
  integral_mono_ae hf.int hg.int (ae_unit h)

lemma avg_dev (hf : Bd f) (r : ℝ) : avg (fun x => (f x - r)^2) = avg (fun x => f x ^ 2) - 2 * r * avg f + r^2 := by
  have : ∀ x, (f x - r)^2 = (f x ^ 2 - 2 * r * f x) + r^2 := fun x => by ring
  simp only [this]
  rw [avg_add (hf.sq.sub (hf.smul _)) (.const _), avg_sub hf.sq (hf.smul _), avg_smul, avg_const]

/-- One level of Parseval's identity. -/
lemma res_top (hf : Bd f) : res 0 f = step [] f ^ 2 + res 1 f := by
  obtain ⟨h1, h2⟩ := avg_half hf
  have h3 := avg_split (p := fun x => half false f x ^ 2) (q := fun x => half true f x ^ 2) hf.sq (fun _ _ => rfl) fun _ _ => rfl
  simp only [res]
  rw [avg_dev hf, avg_dev (hf.half _), avg_dev (hf.half _), h1, h2, h3]; ring

lemma res_osc {N : ℕ} {ε : ℝ} (hg : Bd g) (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x - y| ≤ (1/2)^N → |g x - g y| ≤ ε) :
    res N g ≤ ε^2 := by
  induction N generalizing g with
  | zero =>
    have h1 : ∀ x ∈ Ico (0:ℝ) 1, |g x - avg g| ≤ ε := fun x hx => by
      have h2 : ∀ y ∈ Ico (0:ℝ) 1, |g x - g y| ≤ ε := fun y hy =>
        h x (Ico_subset_Icc_self hx) y (Ico_subset_Icc_self hy) (by
          rw [pow_zero, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
      have a1 := avg_mono' (.const (g x - ε)) hg fun y hy => by linarith [(abs_le.1 (h2 y hy)).2]
      have a2 := avg_mono' hg (.const (g x + ε)) fun y hy => by linarith [(abs_le.1 (h2 y hy)).1]
      rw [avg_const] at a1 a2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    exact (avg_mono' (hg.sub (.const _)).sq (.const (ε^2)) fun x hx => sq_le_sq' (abs_le.1 (h1 x hx)).1 (abs_le.1 (h1 x hx)).2).trans_eq
      (avg_const _)
  | succ N ih =>
    have e : ∀ c, res N (half c g) ≤ ε^2 := fun c => ih (hg.half c) fun x hx y hy hxy => by
      have : ∀ d : ℝ, 0 ≤ d → d ≤ 1 → |g ((x+d)/2) - g ((y+d)/2)| ≤ ε := fun d d0 d1 =>
        h _ ⟨by linarith [hx.1], by linarith [hx.2]⟩ _ ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by
          rw [show (x+d)/2 - (y+d)/2 = (x-y)/2 by ring, abs_div, abs_two, pow_succ]; linarith)
      cases c
      · simpa [half] using this 0 le_rfl zero_le_one
      · exact this 1 zero_le_one le_rfl
    rw [res]; linarith [e false, e true]

lemma res_near (N : ℕ) (hf : Bd f) (hg : Bd g) : res N f ≤ 2 * avg (fun x => (f x - g x)^2) + 2 * res N g := by
  induction N generalizing f g with
  | zero =>
    have h1 : res 0 f ≤ avg fun x => (f x - avg g)^2 := by
      rw [res, avg_dev hf, avg_dev hf]; nlinarith [sq_nonneg (avg f - avg g)]
    refine h1.trans ?_
    rw [res, ← avg_smul, ← avg_smul, ← avg_add ((hf.sub hg).sq.smul _) ((hg.sub (.const _)).sq.smul _)]
    exact avg_mono (hf.sub (.const _)).sq (((hf.sub hg).sq.smul _).add ((hg.sub (.const _)).sq.smul _)) fun x => by
      nlinarith [sq_nonneg ((f x - g x) - (g x - avg g))]
  | succ N ih =>
    have h := avg_split (p := fun x => (half false f x - half false g x)^2) (q := fun x => (half true f x - half true g x)^2)
      (hf.sub hg).sq (fun _ _ => rfl) fun _ _ => rfl
    rw [res, res, h]
    linarith [ih (hf.half false) (hg.half false), ih (hf.half true) (hg.half true)]

/-- The averages over short intervals tend to f. -/
lemma res_tendsto (hf : Bd f) : Tendsto (fun N => res N f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < Real.sqrt (ε/5) := by positivity
  obtain ⟨g, h1, -⟩ := (MemLp.of_bound hf.1.aestronglyMeasurable hf.2.choose (ae_of_all _ hf.2.choose_spec) :
    MemLp f 2 unit).exists_boundedContinuous_eLpNorm_sub_le (by norm_num) (ENNReal.ofReal_pos.2 hδ).ne'
  have hg : Bd g := ⟨g.continuous.measurable, ‖g‖, fun x => g.norm_coe_le_norm x⟩
  have h2 : avg (fun x => (f x - g x)^2) ≤ ε/5 := by
    have h3 := ENNReal.rpow_le_rpow h1 (by norm_num : (0:ℝ) ≤ 2)
    have h4 := eLpNorm_nnreal_pow_eq_lintegral (μ := unit) (f := f - ⇑g) (p := 2) (by norm_num)
    rw [show (((2:NNReal):ℝ)) = 2 by norm_num, show ((2:NNReal):ℝ≥0∞) = 2 by norm_num] at h4
    rw [h4 (hf.1.sub hg.1).aestronglyMeasurable, ENNReal.ofReal_rpow_of_pos hδ, Real.rpow_ofNat, Real.sq_sqrt (by positivity)] at h3
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), avg,
      ofReal_integral_eq_lintegral_ofReal (hf.sub hg).sq.int (ae_of_all _ fun x => sq_nonneg _)]
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h3
    rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_ofNat, sq_abs]
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0:ℝ) 1) g.continuous.continuousOn
  obtain ⟨d, d0, hd⟩ := Metric.uniformContinuousOn_iff_le.1 hu _ hδ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one d0 (by norm_num : (1/2:ℝ) < 1)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := res_osc (N := n) (ε := Real.sqrt (ε/5)) hg fun x hx y hy hxy => hd x hx y hy
    (hxy.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN.le))
  rw [Real.sq_sqrt (by positivity)] at h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (res_nonneg _ _)]
  linarith [res_near n hf hg]

lemma words_tendsto : Tendsto words atTop atTop := tendsto_atTop_finset_of_monotone
  (fun _ _ h _ hI => mem_words.2 ((mem_words.1 hI).trans_le h)) fun I => ⟨I.length + 1, mem_words.2 (Nat.lt_succ_self _)⟩

/-- A sum over all intervals, split at the top. -/
lemma tsum_node (F : Node → ℝ≥0∞) : ∑' I, F I = F [] + (∑' I, F (false :: I) + ∑' I, F (true :: I)) := by
  have h : ∀ G : Node → ℝ≥0∞, Tendsto (fun n => ∑ I ∈ words n, G I) atTop (𝓝 (∑' I, G I)) := fun G =>
    CompleteLattice.summable.hasSum.comp words_tendsto
  refine tendsto_nhds_unique ((h F).comp (tendsto_add_atTop_nat 1)) ?_
  simp only [Function.comp_def, sum_words]
  exact ((h fun I => F (false :: I)).add (h fun I => F (true :: I))).const_add _

lemma sum_res (N : ℕ) (hf : Bd f) : ∑ I ∈ words N, haar f I ^ 2 + res N f = res 0 f := by
  induction N generalizing f with
  | zero => simp [words]
  | succ N ih =>
    rw [res_top hf, sum_words]
    simp only [haar_cons, ← Finset.sum_div]
    have h1 := ih (hf.half false); have h2 := ih (hf.half true)
    rw [haar_sq]; simp only [len, List.length_nil, pow_zero, one_mul, res] at h1 h2 ⊢
    linarith

/-- **Parseval's identity** for the Haar coefficients. -/
theorem parseval (hf : Bd f) : ∑' I, ENNReal.ofReal (haar f I ^ 2) = ENNReal.ofReal (avg fun x => (f x - avg f)^2) := by
  have h : Tendsto (fun n => ∑ I ∈ words n, ENNReal.ofReal (haar f I ^ 2)) atTop (𝓝 (∑' I, ENNReal.ofReal (haar f I ^ 2))) :=
    CompleteLattice.summable.hasSum.comp words_tendsto
  refine tendsto_nhds_unique h ?_
  simp only [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine ENNReal.tendsto_ofReal ?_
  have : ∀ n, ∑ I ∈ words n, haar f I ^ 2 = res 0 f - res n f := fun n => by linarith [sum_res n hf]
  simp only [this]
  simpa [res] using (res_tendsto hf).const_sub (res 0 f)

/-- The same for the intervals of length at most 2^(-N). -/
lemma parseval_tail (N : ℕ) (hf : Bd f) :
    ∑' I, (if I ∈ words N then 0 else ENNReal.ofReal (haar f I ^ 2)) = ENNReal.ofReal (res N f) := by
  induction N generalizing f with
  | zero => simpa [words, res] using parseval hf
  | succ N ih =>
    have e : ∀ c I, (if (c :: I) ∈ words (N+1) then 0 else ENNReal.ofReal (haar f (c :: I) ^ 2)) =
        ENNReal.ofReal (1/2) * if I ∈ words N then 0 else ENNReal.ofReal (haar (half c f) I ^ 2) := fun c I => by
      simp only [mem_words, List.length_cons, add_lt_add_iff_right, haar_cons]
      split_ifs
      · simp
      · rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    rw [tsum_node]
    simp only [e, ENNReal.tsum_mul_left]
    rw [ih (hf.half _), ih (hf.half _), ite_eq_left (by simp [mem_words]), zero_add, ← mul_add,
      ← ENNReal.ofReal_add (res_nonneg _ _) (res_nonneg _ _), ← ENNReal.ofReal_mul (by norm_num), res]
    congr 1; ring

end SampleTree
