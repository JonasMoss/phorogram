module

public import Budget.Defs
import Mathlib.Tactic

/-! # The Gaussian model with a price per bin

`costP s a b δ g` is the cost of the model plus a price s for each step. The rules for `modelRisk`
(subadditivity, refinement, wider cells, scaling) hold with the price. The proofs are those of
`SharpRisk.Model` and `SharpRisk.Constant`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

/-! ### Chains with a price -/

theorem opt_add_le (c : ℕ → ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    SharpRisk.opt (fun i j => c i j + s) m ≤ SharpRisk.opt c m + m*s := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq c hm
      have h1 := opt_le (fun i j => c i j + s) hi
      have h2 := ih i hi
      have h3 : ((i:ℝ)+1)*s ≤ m*s :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hs
      rw [he]; linarith

/-- The optimum is concave in the price. -/
theorem opt_concave (c : ℕ → ℕ → ℝ) {x y p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1)
    (m : ℕ) :
    p * SharpRisk.opt (fun i j => c i j + x) m + q * SharpRisk.opt (fun i j => c i j + y) m ≤
      SharpRisk.opt (fun i j => c i j + (p*x+q*y)) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq (fun i j => c i j + (p*x+q*y)) hm
      have h1 := mul_le_mul_of_nonneg_left (opt_le (fun i j => c i j + x) hi) hp
      have h2 := mul_le_mul_of_nonneg_left (opt_le (fun i j => c i j + y) hi) hq
      have h3 := ih i hi
      have h4 : c i m = p * c i m + q * c i m := by rw [← add_mul, h, one_mul]
      rw [he]
      linarith

/-- If every step costs at least κ per cell, so does the optimum. -/
theorem opt_ge_linear {c : ℕ → ℕ → ℝ} {κ : ℝ}
    (h : ∀ i j : ℕ, i < j → κ*((j:ℝ)-i) ≤ c i j) (m : ℕ) :
    κ*m ≤ SharpRisk.opt c m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq c hm
      rw [he]
      linarith [ih i hi, h i m hi]

/-! ### The cost of the model -/

/-- The cost of the model with a price s per step. -/
def costP (s a b δ : ℝ) (g : ℕ → ℝ) (i j : ℕ) : ℝ := SharpRisk.modelCost a b δ g i j + s

theorem priceRisk_def (s a b δ : ℝ) (m : ℕ) :
    priceRisk s a b δ m = ∫ g, SharpRisk.opt (costP s a b δ g) m ∂gaussLaw := rfl

variable {s a b δ : ℝ}

theorem costP_nonneg (hs : 0 ≤ s) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (g : ℕ → ℝ) {i j : ℕ}
    (h : i < j) : 0 ≤ costP s a b δ g i j := add_nonneg (modelCost_nonneg hb hδ g h) hs

theorem optP_measurable (s a b δ : ℝ) (m : ℕ) :
    Measurable fun g => SharpRisk.opt (costP s a b δ g) m :=
  opt_measurable (fun i j => (modelCost_measurable a b δ i j).add_const s) m

theorem optP_integrable (s a b δ : ℝ) (m : ℕ) :
    Integrable (fun g => SharpRisk.opt (costP s a b δ g) m) gaussLaw := by
  refine (integrable_finsetSum (Finset.range (m+1) ×ˢ Finset.range (m+1)) fun p _ =>
    ((modelCost_integrable a b δ p.1 p.2).add (integrable_const s)).abs).mono'
    (optP_measurable s a b δ m).aestronglyMeasurable (ae_of_all _ fun g => ?_)
  simpa [opt_zero_cost, costP] using opt_lip (costP s a b δ g) (fun _ _ => 0) m

theorem priceRisk_nonneg (hs : 0 ≤ s) (a : ℝ) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (m : ℕ) :
    0 ≤ priceRisk s a b δ m :=
  integral_nonneg fun g => opt_nonneg (fun _ _ h => costP_nonneg hs hb hδ g h) m

theorem priceRisk_nil (s a b δ : ℝ) : priceRisk s a b δ 0 = 0 := by simp [priceRisk, opt_zero]

theorem priceRisk_free (a b δ : ℝ) (m : ℕ) : priceRisk 0 a b δ m = modelRisk a b δ m := by
  simp [priceRisk, modelRisk]

/-- One step. -/
theorem priceRisk_one (s a b δ : ℝ) {m : ℕ} (hm : 0 < m) :
    priceRisk s a b δ m ≤ a^2 * (m*δ)^3 / 12 + b + s := by
  have h : ∫ g, costP s a b δ g 0 m ∂gaussLaw = a^2 * (m*δ)^3 / 12 + b + s := by
    unfold costP
    rw [integral_add (modelCost_integrable a b δ 0 m) (integrable_const s)]
    unfold modelCost
    rw [integral_add (integrable_const _)
      (((gaussLaw_sum_sq_integrable _).const_mul b).div_const _),
      integral_div _ fun g : ℕ → ℝ => b * (∑ l ∈ Finset.Ico 0 m, g l)^2,
      integral_const_mul b, gaussLaw_sum_sq]
    have : (m:ℝ) ≠ 0 := by positivity
    simp [this]
  rw [← h]
  exact integral_mono (optP_integrable s a b δ m)
    ((modelCost_integrable a b δ 0 m).add (integrable_const s)) fun g => opt_le_one _ hm

theorem priceRisk_mono {s' : ℝ} (h : s ≤ s') (a b δ : ℝ) (m : ℕ) :
    priceRisk s a b δ m ≤ priceRisk s' a b δ m :=
  integral_mono (optP_integrable s a b δ m) (optP_integrable s' a b δ m)
    fun _ => opt_mono fun _ _ _ _ => add_le_add le_rfl h

theorem priceRisk_le_add (hs : 0 ≤ s) (a b δ : ℝ) (m : ℕ) :
    priceRisk s a b δ m ≤ modelRisk a b δ m + m*s := by
  have h := integral_mono (optP_integrable s a b δ m)
    ((modelOpt_integrable a b δ m).add (integrable_const ((m:ℝ)*s)))
    fun g => opt_add_le (modelCost a b δ g) hs m
  have e := integral_add (modelOpt_integrable a b δ m) (integrable_const (μ := gaussLaw) ((m:ℝ)*s))
  simp only [integral_const, probReal_univ, one_smul] at e
  exact h.trans_eq e

theorem priceRisk_concave {x y p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1)
    (a b δ : ℝ) (m : ℕ) : p * priceRisk x a b δ m + q * priceRisk y a b δ m ≤
      priceRisk (p*x+q*y) a b δ m := by
  have h1 := (optP_integrable x a b δ m).const_mul p
  have h2 := (optP_integrable y a b δ m).const_mul q
  rw [priceRisk_def, priceRisk_def, priceRisk_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h1 h2]
  exact integral_mono (h1.add h2) (optP_integrable _ a b δ m)
    fun g => opt_concave (modelCost a b δ g) hp hq h m

/-! ### Continuity in slope and density -/

theorem priceRisk_sub_le (s a b a' b' δ : ℝ) (m : ℕ) :
    |priceRisk s a b δ m - priceRisk s a' b' δ m| ≤
      ∑ p ∈ Finset.range (m+1) ×ˢ Finset.range (m+1),
        (|a^2 - a'^2| * |(((p.2:ℝ) - p.1) * δ)^3 / 12| +
          |b - b'| * ∫ g, |(∑ l ∈ Finset.Ico p.1 p.2, g l)^2 / ((p.2:ℝ) - p.1)| ∂gaussLaw) := by
  have hI (p : ℕ × ℕ) : Integrable
      (fun g : ℕ → ℝ => |(∑ l ∈ Finset.Ico p.1 p.2, g l)^2 / ((p.2:ℝ) - p.1)|) gaussLaw :=
    ((gaussLaw_sum_sq_integrable _).div_const _).abs
  have hJ (p : ℕ × ℕ) : Integrable (fun g : ℕ → ℝ =>
      |a^2 - a'^2| * |(((p.2:ℝ) - p.1) * δ)^3 / 12| +
        |b - b'| * |(∑ l ∈ Finset.Ico p.1 p.2, g l)^2 / ((p.2:ℝ) - p.1)|) gaussLaw :=
    (integrable_const _).add ((hI p).const_mul _)
  have h1 : ∑ p ∈ Finset.range (m+1) ×ˢ Finset.range (m+1),
        (|a^2 - a'^2| * |(((p.2:ℝ) - p.1) * δ)^3 / 12| +
          |b - b'| * ∫ g, |(∑ l ∈ Finset.Ico p.1 p.2, g l)^2 / ((p.2:ℝ) - p.1)| ∂gaussLaw) =
      ∫ g, ∑ p ∈ Finset.range (m+1) ×ˢ Finset.range (m+1),
        (|a^2 - a'^2| * |(((p.2:ℝ) - p.1) * δ)^3 / 12| +
          |b - b'| * |(∑ l ∈ Finset.Ico p.1 p.2, g l)^2 / ((p.2:ℝ) - p.1)|) ∂gaussLaw := by
    rw [integral_finsetSum _ fun p _ => hJ p]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_add (integrable_const _) ((hI p).const_mul _), integral_const_mul |b - b'|]
    simp
  rw [h1, priceRisk_def, priceRisk_def,
    ← integral_sub (optP_integrable s a b δ m) (optP_integrable s a' b' δ m)]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((optP_integrable s a b δ m).sub (optP_integrable s a' b' δ m)).abs
    (integrable_finsetSum _ fun p _ => hJ p) fun g => ?_)
  refine (opt_lip _ _ m).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← abs_mul, ← abs_mul]
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  unfold costP modelCost
  congr 1; ring

theorem priceRisk_continuous (s δ : ℝ) (m : ℕ) :
    Continuous fun p : ℝ × ℝ => priceRisk s p.1 p.2 δ m := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun p => priceRisk_sub_le s p.1 p.2 p₀.1 p₀.2 δ m) ?_
  refine Continuous.tendsto' (by fun_prop) p₀ _ ?_
  simp

/-! ### Subadditivity and refinement -/

theorem priceRisk_add (s a b δ : ℝ) (m m' : ℕ) :
    priceRisk s a b δ (m+m') ≤ priceRisk s a b δ m + priceRisk s a b δ m' := by
  have hm : Measurable fun (g : ℕ → ℝ) l => g (m+l) := by fun_prop
  have hi := optP_integrable s a b δ m'
  rw [← gaussLaw_shift m] at hi
  have hs : priceRisk s a b δ m' =
      ∫ g, SharpRisk.opt (costP s a b δ fun l => g (m+l)) m' ∂gaussLaw := by
    conv_lhs => rw [priceRisk_def, ← gaussLaw_shift m]
    exact integral_map hm.aemeasurable (optP_measurable s a b δ m').aestronglyMeasurable
  have hi' : Integrable (fun g => SharpRisk.opt (costP s a b δ fun l => g (m+l)) m') gaussLaw :=
    hi.comp_measurable hm
  rw [hs, priceRisk_def, priceRisk_def, ← integral_add (optP_integrable s a b δ m) hi']
  refine integral_mono (optP_integrable s a b δ _)
    ((optP_integrable s a b δ m).add hi') fun g => ?_
  have h := opt_add (costP s a b δ g) m m'
  have e : (fun i j => costP s a b δ g (m+i) (m+j)) = costP s a b δ fun l => g (m+l) := by
    funext i j; rw [costP, costP, modelCost_shift]
  rwa [e] at h

theorem priceRisk_mul (s a b δ : ℝ) (u m : ℕ) :
    priceRisk s a b δ (u*m) ≤ u * priceRisk s a b δ m := by
  induction u with
  | zero => simp [priceRisk_nil]
  | succ u ih =>
    rw [Nat.succ_mul]
    push_cast
    linarith [priceRisk_add s a b δ (u*m) m]

/-- Grouping q cells. -/
theorem priceRisk_refine (s a b δ : ℝ) {q : ℕ} (hq : 0 < q) (m : ℕ) :
    priceRisk s a b δ (q*m) ≤ priceRisk s a b (q*δ) m := by
  have hm := groupSum_measurable q
  have hi := optP_integrable s a b (q*δ) m
  rw [← gaussLaw_group hq] at hi
  have hs : priceRisk s a b (q*δ) m =
      ∫ g, SharpRisk.opt (costP s a b (q*δ) (groupSum q g)) m ∂gaussLaw := by
    conv_lhs => rw [priceRisk_def, ← gaussLaw_group hq]
    exact integral_map hm.aemeasurable (optP_measurable s a b (q*δ) m).aestronglyMeasurable
  rw [hs, priceRisk_def]
  refine integral_mono (optP_integrable s a b δ _) (hi.comp_measurable hm) fun g => ?_
  exact (opt_refine (costP s a b δ g) hq m).trans
    (opt_mono fun i j h _ => add_le_add (modelCost_group a b δ hq g i j h).le le_rfl)

/-- One bin per unit of length. -/
theorem priceRisk_le (s : ℝ) {a b : ℝ} {T k : ℕ} (hk : 0 < k) :
    priceRisk s a b (1/k) (T*k) ≤ T * (a^2/12 + b + s) := by
  refine (priceRisk_mul s a b _ T k).trans (mul_le_mul_of_nonneg_left ?_ T.cast_nonneg)
  have h := priceRisk_one s a b (1/k) hk
  have h0 : (k:ℝ) ≠ 0 := by positivity
  rwa [mul_one_div_cancel h0, one_pow, mul_one] at h

/-- Wider cells by a factor at most r cost at most r³ times as much. -/
theorem priceRisk_widen (hs : 0 ≤ s) {δ δ' r : ℝ} (hδ' : 0 ≤ δ') (hr : 1 ≤ r) (h : δ' ≤ r*δ)
    (m : ℕ) : priceRisk s 1 1 δ' m ≤ r^3 * priceRisk s 1 1 δ m := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  rw [priceRisk_def, priceRisk_def, ← integral_const_mul]
  refine integral_mono (optP_integrable _ _ _ _ _) ((optP_integrable _ _ _ _ _).const_mul _)
    fun g => ?_
  change _ ≤ r^3 * SharpRisk.opt (costP s 1 1 δ g) m
  rw [← opt_smul _ (by positivity)]
  refine opt_mono fun i j hij _ => ?_
  have hd : (0:ℝ) ≤ (j:ℝ) - i := sub_nonneg.2 (Nat.cast_le.2 hij.le)
  have h1 : (((j:ℝ) - i) * δ')^3 ≤ (((j:ℝ) - i) * (r*δ))^3 := by gcongr
  have h2 : (0:ℝ) ≤ (∑ l ∈ Finset.Ico i j, g l)^2 / ((j:ℝ) - i) := by positivity
  have h3 : 1 ≤ r^3 := one_le_pow₀ hr
  have h4 := mul_le_mul_of_nonneg_right h3 (add_nonneg h2 hs)
  unfold costP modelCost
  calc _ = (((j:ℝ) - i) * δ')^3 / 12 + 1 * ((∑ l ∈ Finset.Ico i j, g l)^2 / ((j:ℝ) - i) + s) := by
        ring
    _ ≤ (((j:ℝ) - i) * (r*δ))^3 / 12 +
        r^3 * ((∑ l ∈ Finset.Ico i j, g l)^2 / ((j:ℝ) - i) + s) := by linarith
    _ = _ := by ring

/-- Scaling of length by t. -/
theorem priceRisk_scale {t : ℝ} (hb : 0 < b) (h : b*t^3 = a^2) (s δ : ℝ) (m : ℕ) :
    priceRisk s a b δ m = b * priceRisk (s/b) 1 1 (t*δ) m := by
  rw [priceRisk_def, priceRisk_def, ← integral_const_mul]
  congr 1
  ext g
  rw [← opt_smul _ hb.le]
  congr 1
  ext i j
  unfold costP modelCost
  rw [← h]
  field_simp

end OracleCount.Budget
