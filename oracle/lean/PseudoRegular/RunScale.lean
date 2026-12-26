module

public import PseudoRegular.RunGrid
import Mathlib.Tactic

/-! Subadditivity and rescaling for Gaussian runs with a common price. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {s a b δ : ℝ}

private theorem bin_widen {δ δ' r : ℝ} (hδ' : 0 ≤ δ') (hr : 1 ≤ r) (h : δ' ≤ r*δ)
    (g : ℕ → ℝ) {i j : ℕ} (hij : i < j) :
    modelCost 1 1 δ' g i j ≤ r^3 * modelCost 1 1 δ g i j := by
  have hd : (0:ℝ) ≤ (j:ℝ) - i := sub_nonneg.2 (Nat.cast_le.2 hij.le)
  have h1 : (((j:ℝ) - i) * δ')^3 ≤ (((j:ℝ) - i) * (r*δ))^3 := by gcongr
  have h2 : (0:ℝ) ≤ (∑ l ∈ Finset.Ico i j, g l)^2 / ((j:ℝ) - i) := by positivity
  have h3 : 1 ≤ r^3 := one_le_pow₀ hr
  have h4 := mul_le_mul_of_nonneg_right h3 h2
  unfold modelCost
  simp only [one_pow,one_mul] at *
  linarith only [h1,h4]

private theorem bin_scale {t : ℝ} (h : b*t^3 = a^2) (g : ℕ → ℝ) (i j : ℕ) :
    modelCost a b δ g i j = b * modelCost 1 1 (t*δ) g i j := by
  unfold modelCost
  rw [← h]
  ring

private theorem edge_compare {c d : ℕ → ℕ → ℝ} {p r : ℝ} {m q i j : ℕ}
    (hq : 0 < q) (hij : i < j)
    (hc : ∀ x y : ℕ, x < y → c (m+q*x) (m+q*y) ≤ r*d x y)
    (hp : s ≤ r*p) :
    runEdge c (m+q*i) (m+q*j) + s ≤ r * (runEdge d i j + p) := by
  obtain ⟨w,k,hw,hk,he,hd⟩ := runEdge_eq d hij
  have he' : m+q*i+k*(q*w) = m+q*j := by rw [← he]; ring
  rw [hd,mul_add]
  refine add_le_add ((runEdge_le c (mul_pos hq hw) hk he').trans ?_) hp
  unfold stretch
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have h := hc (i+z*w) (i+(z+1)*w) (by rw [Nat.add_mul,one_mul]; omega)
  convert h using 2 <;> ring

private theorem edge_scale {c d : ℕ → ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ∀ x y : ℕ, c x y = r*d x y) {i j : ℕ} (hij : i < j) :
    runEdge c i j = r * runEdge d i j := by
  apply le_antisymm
  · simpa using edge_compare (q := 1) (m := 0) (s := 0) (p := 0)
      (c := c) (d := d) (r := r) one_pos hij (by simp [hc]) (by simp)
  · have h := edge_compare (q := 1) (m := 0) (s := 0) (p := 0)
      (c := d) (d := c) (r := r⁻¹) one_pos hij (by simp [hc,hr.ne']) (by simp)
    apply (le_inv_mul_iff₀ hr).mp
    simpa using h

theorem runRisk_add (s a b δ : ℝ) (m m' : ℕ) :
    runRisk s a b δ (m+m') ≤ runRisk s a b δ m + runRisk s a b δ m' := by
  have hm : Measurable fun (g : ℕ → ℝ) l => g (m+l) := by fun_prop
  have hi := optU_integrable s a b δ m'
  rw [← gaussLaw_shift m] at hi
  have hs : runRisk s a b δ m' =
      ∫ g, SharpRisk.opt (costU s a b δ fun l => g (m+l)) m' ∂gaussLaw := by
    conv_lhs => rw [runRisk_def, ← gaussLaw_shift m]
    exact integral_map hm.aemeasurable (optU_measurable s a b δ m').aestronglyMeasurable
  have hi' : Integrable (fun g => SharpRisk.opt (costU s a b δ fun l => g (m+l)) m') gaussLaw :=
    hi.comp_measurable hm
  rw [hs, runRisk_def, runRisk_def, ← integral_add (optU_integrable s a b δ m) hi']
  refine integral_mono (optU_integrable s a b δ _)
    ((optU_integrable s a b δ m).add hi') fun g => ?_
  have h := opt_add (costU s a b δ g) m m'
  refine h.trans (add_le_add le_rfl (opt_mono fun i j hij _ => ?_))
  simpa [costU] using edge_compare (q := 1) (m := m) (s := s) (p := s)
    (c := modelCost a b δ g) (d := modelCost a b δ (fun l => g (m+l))) (r := 1)
    one_pos hij (by simp [modelCost_shift]) (by simp)

theorem runRisk_mul (s a b δ : ℝ) (u m : ℕ) :
    runRisk s a b δ (u*m) ≤ u * runRisk s a b δ m := by
  induction u with
  | zero => simp [runRisk_nil]
  | succ u ih =>
    rw [Nat.succ_mul]
    push_cast
    linarith [runRisk_add s a b δ (u*m) m]

/-- Grouping q cells. -/
theorem runRisk_refine (s a b δ : ℝ) {q : ℕ} (hq : 0 < q) (m : ℕ) :
    runRisk s a b δ (q*m) ≤ runRisk s a b (q*δ) m := by
  have hm := groupSum_measurable q
  have hi := optU_integrable s a b (q*δ) m
  rw [← gaussLaw_group hq] at hi
  have hs : runRisk s a b (q*δ) m =
      ∫ g, SharpRisk.opt (costU s a b (q*δ) (groupSum q g)) m ∂gaussLaw := by
    conv_lhs => rw [runRisk_def, ← gaussLaw_group hq]
    exact integral_map hm.aemeasurable (optU_measurable s a b (q*δ) m).aestronglyMeasurable
  rw [hs, runRisk_def]
  refine integral_mono (optU_integrable s a b δ _) (hi.comp_measurable hm) fun g => ?_
  refine (opt_refine (costU s a b δ g) hq m).trans (opt_mono fun i j hij _ => ?_)
  simpa [costU] using edge_compare (q := q) (m := 0) (s := s) (p := s)
    (c := modelCost a b δ g) (d := modelCost a b (q*δ) (groupSum q g)) (r := 1)
    hq hij (by intro x y h; simp [modelCost_group a b δ hq g x y h]) (by simp)

/-- One step. -/
theorem runRisk_one (s a b δ : ℝ) {m : ℕ} (hm : 0 < m) :
    runRisk s a b δ m ≤ a^2 * (m*δ)^3 / 12 + b + s := by
  have h : ∫ g, modelCost a b δ g 0 m + s ∂gaussLaw = a^2 * (m*δ)^3 / 12 + b + s := by
    rw [integral_add (modelCost_integrable a b δ 0 m) (integrable_const s)]
    unfold modelCost
    rw [integral_add (integrable_const _)
      (((gaussLaw_sum_sq_integrable _).const_mul b).div_const _),
      integral_div _ fun g : ℕ → ℝ => b * (∑ l ∈ Finset.Ico 0 m, g l)^2,
      integral_const_mul b, gaussLaw_sum_sq]
    have : (m:ℝ) ≠ 0 := by positivity
    simp [this]
  rw [← h]
  exact integral_mono (optU_integrable s a b δ m)
    ((modelCost_integrable a b δ 0 m).add (integrable_const s)) fun g => by
      apply (opt_le_one _ hm).trans
      apply add_le_add_left
      simpa [stretch] using runEdge_le (modelCost a b δ g) (i := 0) (j := m)
        hm one_pos (by simp)

/-- One bin per unit of length. -/
theorem runRisk_le (s : ℝ) {a b : ℝ} {T k : ℕ} (hk : 0 < k) :
    runRisk s a b (1/k) (T*k) ≤ T * (a^2/12 + b + s) := by
  refine (runRisk_mul s a b _ T k).trans (mul_le_mul_of_nonneg_left ?_ T.cast_nonneg)
  have h := runRisk_one s a b (1/k) hk
  have h0 : (k:ℝ) ≠ 0 := by positivity
  rwa [mul_one_div_cancel h0, one_pow, mul_one] at h

/-- Wider cells by a factor at most r cost at most r³ times as much. -/
theorem runRisk_widen (hs : 0 ≤ s) {δ δ' r : ℝ} (hδ' : 0 ≤ δ') (hr : 1 ≤ r) (h : δ' ≤ r*δ)
    (m : ℕ) : runRisk s 1 1 δ' m ≤ r^3 * runRisk s 1 1 δ m := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  rw [runRisk_def, runRisk_def, ← integral_const_mul]
  refine integral_mono (optU_integrable _ _ _ _ _) ((optU_integrable _ _ _ _ _).const_mul _)
    fun g => ?_
  change _ ≤ r^3 * SharpRisk.opt (costU s 1 1 δ g) m
  rw [← opt_smul _ (by positivity)]
  refine opt_mono fun i j hij _ => ?_
  simpa [costU] using edge_compare (q := 1) (m := 0) (s := s) (p := s)
    (c := modelCost 1 1 δ' g) (d := modelCost 1 1 δ g) (r := r^3)
    one_pos hij (by intro x y hxy; simpa using bin_widen hδ' hr h g hxy)
    (le_mul_of_one_le_left hs (one_le_pow₀ hr))

/-- Scaling of length by t. -/
theorem runRisk_scale {t : ℝ} (hb : 0 < b) (h : b*t^3 = a^2) (s δ : ℝ) (m : ℕ) :
    runRisk s a b δ m = b * runRisk (s/b) 1 1 (t*δ) m := by
  rw [runRisk_def, runRisk_def, ← integral_const_mul]
  congr 1
  ext g
  rw [← opt_smul _ hb.le]
  have he (i j : ℕ) (hij : i < j) :
      costU s a b δ g i j = b * costU (s/b) 1 1 (t*δ) g i j := by
    unfold costU
    rw [edge_scale hb (bin_scale h g) hij,mul_add,mul_div_cancel₀ _ hb.ne']
  exact le_antisymm (opt_mono fun i j hij _ => (he i j hij).le)
    (opt_mono fun i j hij _ => (he i j hij).ge)

end OracleCount.PseudoRegular
