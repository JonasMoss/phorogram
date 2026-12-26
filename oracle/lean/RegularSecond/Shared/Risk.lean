module

public import RegularSecond.Shared.Loss

/-! # The risk of a histogram -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {h a : ℝ} {f f' : ℝ → ℝ} {j : ℤ} {n : ℕ} {X : Fin n → ℝ}

theorem measurable_count (h a : ℝ) (n : ℕ) (j : ℤ) :
    Measurable fun X : Fin n → ℝ => count h a X j := by
  have h1 : (fun X : Fin n → ℝ => count h a X j) =
      fun X => ∑ i, if bin h a (X i) = j then 1 else 0 := by
    ext X; simp [count]
  rw [h1]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite
    (((measurable_bin h a).comp (measurable_pi_apply i)) (measurableSet_singleton j))
    measurable_const measurable_const

theorem measurable_loss (hh : 0 < h) (hf : MemLp f 2 volume) (n : ℕ) :
    Measurable fun X : Fin n → ℝ => loss f h a X := by
  simp_rw [loss_eq_sum hh hf]
  have hb (i : Fin n) : Measurable fun X : Fin n → ℝ => bin h a (X i) :=
    (measurable_bin h a).comp (measurable_pi_apply i)
  refine measurable_const.add (((Finset.measurable_sum _ fun i _ => Finset.measurable_sum _
    fun k _ => Measurable.ite (measurableSet_eq_fun (hb k) (hb i)) measurable_const
      measurable_const).div_const _).sub ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (measurable_of_countable (mass f h a)).comp (hb i))).div_const _))

theorem measurable_noise (hh : 0 < h) (hf : MemLp f 2 volume) (n : ℕ) :
    Measurable fun X : Fin n → ℝ => noise f h a X := by
  have h1 : (fun X : Fin n → ℝ => noise f h a X) = fun X => loss f h a X - bias f h a := by
    ext X; rw [loss_eq hh hf]; ring
  rw [h1]
  exact (measurable_loss hh hf n).sub_const _

theorem density_mass_nonneg_weak (hf : WeakDensity f) (h a : ℝ) (j : ℤ) : 0 ≤ mass f h a j :=
  mass_nonneg hf.nonneg j

theorem density_mass_nonneg (hf : Density f f') (h a : ℝ) (j : ℤ) : 0 ≤ mass f h a j :=
  density_mass_nonneg_weak hf.weak h a j

theorem density_mass_le_one_weak (hf : WeakDensity f) (h a : ℝ) (j : ℤ) : mass f h a j ≤ 1 := by
  rw [← hf.mass]
  exact setIntegral_le_integral hf.integrable (.of_forall hf.nonneg)

theorem density_mass_le_one (hf : Density f f') (h a : ℝ) (j : ℤ) : mass f h a j ≤ 1 :=
  density_mass_le_one_weak hf.weak h a j

theorem loss_le_weak (hf : WeakDensity f) (hh : 0 < h) (hn : 0 < n) (X : Fin n → ℝ) :
    loss f h a X ≤ (∫ x, f x ^ 2) + 1 / h := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [loss_eq_sum hh hf.sq]
  have h1 : (∑ i, ∑ k, if bin h a (X k) = bin h a (X i) then (1:ℝ) else 0) ≤ (n:ℝ) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
      (by split <;> norm_num : _ ≤ (1:ℝ))).trans ?_
    simp [sq]
  have h2 : 0 ≤ 2 * (∑ i, mass f h a (bin h a (X i))) / (n * h) := by
    have := Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ Finset.univ) =>
      density_mass_nonneg_weak hf h a (bin h a (X i))
    exact div_nonneg (by linarith) (by positivity)
  have h3 : (∑ i, ∑ k, if bin h a (X k) = bin h a (X i) then (1:ℝ) else 0) / (n ^ 2 * h) ≤
      (n:ℝ) ^ 2 / (n ^ 2 * h) := by gcongr
  rw [show (n:ℝ) ^ 2 / (n ^ 2 * h) = 1 / h by field_simp] at h3
  linarith

theorem loss_le (hf : Density f f') (hh : 0 < h) (hn : 0 < n) (X : Fin n → ℝ) :
    loss f h a X ≤ (∫ x, f x ^ 2) + 1 / h :=
  loss_le_weak hf.weak hh hn X

theorem integrable_loss_weak (hf : WeakDensity f) (hh : 0 < h) (n : ℕ) :
    Integrable (fun X : Fin n → ℝ => loss f h a X) (sampleLaw f n) := by
  have := hf.isProbability_sample n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Integrable.of_bound (measurable_loss hh hf.sq 0).aestronglyMeasurable
      (‖loss f h a (0 : Fin 0 → ℝ)‖) (.of_forall fun X => by rw [Subsingleton.elim X 0])
  · refine Integrable.of_bound (measurable_loss hh hf.sq n).aestronglyMeasurable
      ((∫ x, f x ^ 2) + 1 / h) (.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (loss_nonneg f h a X)]
    exact loss_le_weak hf hh hn X

theorem integrable_loss (hf : Density f f') (hh : 0 < h) (n : ℕ) :
    Integrable (fun X : Fin n → ℝ => loss f h a X) (sampleLaw f n) :=
  integrable_loss_weak hf.weak hh n

theorem integral_eval_weak (hf : WeakDensity f) {u : ℝ → ℝ} (hu : Measurable u) (i : Fin n) :
    ∫ X, u (X i) ∂sampleLaw f n = ∫ x, f x * u x := by
  have := hf.isProbability
  have h1 := (measurePreserving_eval (fun _ : Fin n => volume.withDensity
    fun x => ENNReal.ofReal (f x)) i)
  rw [← hf.integral_law u, ← h1.map_eq,
    integral_map h1.measurable.aemeasurable (h1.map_eq ▸ hu.aestronglyMeasurable)]
  rfl

theorem integral_eval (hf : Density f f') {u : ℝ → ℝ} (hu : Measurable u) (i : Fin n) :
    ∫ X, u (X i) ∂sampleLaw f n = ∫ x, f x * u x :=
  integral_eval_weak hf.weak hu i

theorem integral_mass_weak (hf : WeakDensity f) (hh : 0 < h) :
    ∫ x, f x * mass f h a (bin h a x) = ∑' j, mass f h a j ^ 2 := by
  have hi : Integrable fun x => f x * mass f h a (bin h a x) := by
    refine hf.integrable.mul_bdd (c := 1) (measurable_step h a _).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (density_mass_nonneg_weak hf _ _ _)]
    exact density_mass_le_one_weak hf _ _ _
  refine (hasSum_cells (a := a) hh hi).tsum_eq.symm.trans ?_
  congr 1; ext j
  rw [setIntegral_step hh fun j x => f x * mass f h a j, integral_mul_const, sq]
  rfl

theorem integral_mass (hf : Density f f') (hh : 0 < h) :
    ∫ x, f x * mass f h a (bin h a x) = ∑' j, mass f h a j ^ 2 :=
  integral_mass_weak hf.weak hh

theorem integral_pair_weak (hf : WeakDensity f) (hh : 0 < h) {i k : Fin n} (hik : i ≠ k) :
    ∫ X, (if bin h a (X k) = bin h a (X i) then (1:ℝ) else 0) ∂sampleLaw f n =
      ∑' j, mass f h a j ^ 2 := by
  have hp := hf.isProbability
  have hs := hf.isProbability_sample n
  set μ := volume.withDensity fun x => ENNReal.ofReal (f x)
  have hind : IndepFun (fun X : Fin n → ℝ => X i) (fun X => X k) (sampleLaw f n) :=
    (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ x => x)
      fun _ => aemeasurable_id).indepFun hik
  have hm : (sampleLaw f n).map (fun X => (X i, X k)) = μ.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply k).aemeasurable).mp hind]
    congr 1
    · exact (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq
    · exact (measurePreserving_eval (fun _ : Fin n => μ) k).map_eq
  let F : ℝ × ℝ → ℝ := fun p => if bin h a p.2 = bin h a p.1 then 1 else 0
  have hF : Measurable F := Measurable.ite (measurableSet_eq_fun
    ((measurable_bin h a).comp measurable_snd) ((measurable_bin h a).comp measurable_fst))
    measurable_const measurable_const
  have hFi : Integrable F (μ.prod μ) := Integrable.of_bound hF.aestronglyMeasurable 1
    (.of_forall fun p => by simp only [F]; split <;> simp)
  calc _ = ∫ p, F p ∂(sampleLaw f n).map (fun X => (X i, X k)) := by
        rw [integral_map (by fun_prop) hF.aestronglyMeasurable]
    _ = ∫ x, ∫ y, F (x, y) ∂μ ∂μ := by rw [hm, integral_prod _ hFi]
    _ = ∫ x, mass f h a (bin h a x) ∂μ := by
        congr 1; ext x
        have : (fun y => F (x, y)) = (cell h a (bin h a x)).indicator 1 := by
          ext y
          simp only [F, indicator, ← bin_eq_iff hh, Pi.one_apply]
        rw [this, integral_indicator_one (measurableSet_cell _ _ _),
          hf.law_real (measurableSet_cell _ _ _)]
        rfl
    _ = _ := by rw [hf.integral_law, integral_mass_weak hf hh]

theorem integral_pair (hf : Density f f') (hh : 0 < h) {i k : Fin n} (hik : i ≠ k) :
    ∫ X, (if bin h a (X k) = bin h a (X i) then (1:ℝ) else 0) ∂sampleLaw f n =
      ∑' j, mass f h a j ^ 2 :=
  integral_pair_weak hf.weak hh hik

/-- **Risk identity**, with Σp² in place of the average of the squared bin averages. -/
theorem risk_eq_weak (hf : WeakDensity f) (hh : 0 < h) (hn : 0 < n) :
    risk f n h a = bias f h a + 1 / (n * h) - (∑' j, mass f h a j ^ 2) / (n * h) := by
  have := hf.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set Q := ∑' j, mass f h a j ^ 2
  have hb (i : Fin n) : Measurable fun X : Fin n → ℝ => bin h a (X i) :=
    (measurable_bin h a).comp (measurable_pi_apply i)
  have i1 (i k : Fin n) : Integrable (fun X : Fin n → ℝ =>
      if bin h a (X k) = bin h a (X i) then (1:ℝ) else 0) (sampleLaw f n) :=
    Integrable.of_bound (Measurable.ite (measurableSet_eq_fun (hb k) (hb i)) measurable_const
      measurable_const).aestronglyMeasurable 1 (.of_forall fun p => by split <;> simp)
  have i2 (i : Fin n) : Integrable (fun X : Fin n → ℝ => mass f h a (bin h a (X i)))
      (sampleLaw f n) :=
    Integrable.of_bound ((measurable_of_countable (mass f h a)).comp (hb i)).aestronglyMeasurable 1
      (.of_forall fun p => by
        rw [Real.norm_of_nonneg (density_mass_nonneg_weak hf _ _ _)]; exact density_mass_le_one_weak hf _ _ _)
  have e1 (i : Fin n) : ∑ k, ∫ X, (if bin h a (X k) = bin h a (X i) then (1:ℝ) else 0)
      ∂sampleLaw f n = 1 + (n - 1) * Q := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · rw [Finset.sum_congr rfl fun k hk => integral_pair_weak hf hh (Finset.ne_of_mem_erase hk).symm]
      simp [Finset.card_erase_of_mem, Nat.cast_sub (Nat.succ_le_of_lt hn), Q]
  have e2 (i : Fin n) : ∫ X, mass f h a (bin h a (X i)) ∂sampleLaw f n = Q := by
    rw [integral_eval_weak hf (u := fun x => mass f h a (bin h a x)) (measurable_step h a _) i,
      integral_mass_weak hf hh]
  have s1 := integrable_finsetSum Finset.univ fun (i : Fin n) _ =>
    integrable_finsetSum Finset.univ fun (k : Fin n) _ => i1 i k
  have s2 := integrable_finsetSum Finset.univ fun (i : Fin n) _ => i2 i
  have s3 := ((s1.div_const ((n:ℝ) ^ 2 * h)).sub ((s2.const_mul 2).div_const (n * h)))
  simp only [Pi.sub_def] at s3
  rw [risk]
  simp_rw [loss_eq_sum hh hf.sq]
  rw [integral_add (integrable_const _) s3, integral_sub (s1.div_const _)
    ((s2.const_mul 2).div_const _), integral_div, integral_div, integral_const_mul,
    integral_finsetSum _ fun i _ => i2 i,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => i1 i k,
    Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun k _ => i1 i k).trans (e1 i),
    Finset.sum_congr rfl fun i _ => e2 i, bias_eq hh hf.sq]
  simp only [integral_const, probReal_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, smul_eq_mul]
  change _ = _ - Q / h + _ - _
  field_simp
  ring

theorem risk_eq (hf : Density f f') (hh : 0 < h) (hn : 0 < n) :
    risk f n h a = bias f h a + 1 / (n * h) - (∑' j, mass f h a j ^ 2) / (n * h) :=
  risk_eq_weak hf.weak hh hn

/-- The risk identity in terms of the bin averages. -/
theorem risk_eq_weak' (hf : WeakDensity f) (hh : 0 < h) (hn : 0 < n) :
    risk f n h a = bias f h a + 1 / (n * h) - (∫ x, avg f h a x ^ 2) / n := by
  rw [risk_eq_weak hf hh hn, ← integral_avg_sq hh hf.sq]
  field_simp

theorem risk_eq' (hf : Density f f') (hh : 0 < h) (hn : 0 < n) :
    risk f n h a = bias f h a + 1 / (n * h) - (∫ x, avg f h a x ^ 2) / n :=
  risk_eq_weak' hf.weak hh hn

theorem risk_le_weak (hf : WeakDensity f) (hh : 0 < h) (hn : 0 < n) :
    risk f n h a ≤ bias f h a + 1 / (n * h) := by
  rw [risk_eq_weak hf hh hn, sub_le_self_iff]
  exact div_nonneg (tsum_nonneg fun _ => sq_nonneg _) (by positivity)

theorem risk_le (hf : Density f f') (hh : 0 < h) (hn : 0 < n) :
    risk f n h a ≤ bias f h a + 1 / (n * h) :=
  risk_le_weak hf.weak hh hn

theorem risk_nonneg (f : ℝ → ℝ) (n : ℕ) (h a : ℝ) : 0 ≤ risk f n h a :=
  integral_nonneg fun _ => loss_nonneg _ _ _ _

theorem bestRisk_le {𝒢 : Set (ℝ × ℝ)} (f : ℝ → ℝ) (n : ℕ) {G : ℝ × ℝ} (hG : G ∈ 𝒢) :
    bestRisk 𝒢 f n ≤ risk f n G.1 G.2 :=
  ciInf_le ⟨0, by rintro _ ⟨G, rfl⟩; exact risk_nonneg _ _ _ _⟩ (⟨G, hG⟩ : 𝒢)

theorem bddBelow_loss (𝒢 : Set (ℝ × ℝ)) (f : ℝ → ℝ) (X : Fin n → ℝ) :
    BddBelow (range fun G : 𝒢 => loss f G.1.1 G.1.2 X) :=
  ⟨0, by rintro _ ⟨G, rfl⟩; exact loss_nonneg _ _ _ _⟩

theorem bestLoss_le {𝒢 : Set (ℝ × ℝ)} (f : ℝ → ℝ) (X : Fin n → ℝ) {G : ℝ × ℝ} (hG : G ∈ 𝒢) :
    bestLoss 𝒢 f X ≤ loss f G.1 G.2 X :=
  ciInf_le (bddBelow_loss 𝒢 f X) (⟨G, hG⟩ : 𝒢)

theorem bestLoss_nonneg (𝒢 : Set (ℝ × ℝ)) (f : ℝ → ℝ) (X : Fin n → ℝ) : 0 ≤ bestLoss 𝒢 f X :=
  Real.iInf_nonneg fun _ => loss_nonneg _ _ _ _

end OracleCount.RegularSecond
