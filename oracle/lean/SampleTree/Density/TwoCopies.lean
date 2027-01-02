import SampleTree.Density.Halves
import NoUniform.Ratio

/-! # Two copies bound the risk, for samples of a density

As `SampleTree.two_copies` for white noise. Let θ_1, ..., θ_N be functions with ∫ θ_i = 0, ∫ θ_i² = E and |θ_i| ≤ 1/2, and
let the mean of exp(2n⟨θ_i, θ_j⟩) over all pairs be at most X. Then from n observations every estimator has risk at least
E - 4 log X / n at some density 1 + θ_i. The estimate φ of θ is tested on a second sample with the statistic
∏ exp(φ(X'_k)/2), divided by a bound for its mean. So the estimate does not have to be a density. -/

open MeasureTheory Set
open scoped ENNReal
open OracleCount.NoUniform (dens dens_integral iid_density)
noncomputable section
namespace SampleTree

variable {n : ℕ} {g h φ θ η : ℝ → ℝ}

/-- The law of n uniform observations. -/
def units (n : ℕ) : Measure (Survey.Sample n) := Measure.pi fun _ => unit

instance : IsProbabilityMeasure (units n) := by unfold units; infer_instance

lemma samples_dens (hm : Measurable g) (h0 : ∀ x, 0 ≤ g x) {C : ℝ} (hC : ∀ x, g x ≤ C) :
    Survey.samples g n = (units n).withDensity fun X => ENNReal.ofReal (dens g X) :=
  iid_density (μ := unit) hm h0 hC

lemma Bd.dens (h : Bd g) : Bd (dens (n := n) g) := Bd.prod _ fun i => h.comp (measurable_pi_apply i)

lemma int_dens (g : ℝ → ℝ) : ∫ X, dens (n := n) g X ∂units n = avg g ^ n := dens_integral

lemma prod_dens (X : Fin n → ℝ) : dens g X * dens h X = dens (fun x => g x * h x) X := Finset.prod_mul_distrib.symm

/-- The mean of a sum over the sample, for the density g. -/
lemma int_dens_sum (hg : Bd g) (h1 : avg g = 1) (hφ : Bd φ) :
    ∫ X, dens (n := n) g X * ∑ k, φ (X k) ∂units n = n * avg (fun x => g x * φ x) := by
  classical
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ => (hg.dens.mul (hφ.comp (measurable_pi_apply k))).integrable _]
  have e (k : Fin n) : ∫ X, dens (n := n) g X * φ (X k) ∂units n = avg fun x => g x * φ x := by
    have h2 : ∀ X : Fin n → ℝ, dens g X * φ (X k) = ∏ j, (if j = k then fun x => g x * φ x else g) (X j) := fun X => by
      have : ∀ j, (if j = k then fun x => g x * φ x else g) (X j) = g (X j) * if j = k then φ (X j) else 1 := fun j => by
        split_ifs <;> simp
      simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]; rfl
    simp only [h2]
    rw [units, integral_fintype_prod_eq_prod, Finset.prod_eq_single k]
    · simp [avg]
    · intro j _ hj; simp only [hj, ite_false]; exact h1
    · simp
  simp [e]

lemma exp_bound {x : ℝ} (h : |x| ≤ 1) : Real.exp x ≤ 1 + x + x^2 := by
  have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h)).2; linarith

/-- The test function: the exponential of φ/2, divided by a bound for its mean. -/
lemma test_le (hφ : Bd φ) (h1 : ∀ x, |φ x| ≤ 1) :
    avg (fun x => Real.exp (φ x / 2 - (avg φ / 2 + avg (fun x => φ x ^ 2) / 4))) ≤ 1 := by
  set m := avg φ / 2 + avg (fun x => φ x ^ 2) / 4 with hm
  have e : ∀ x, Real.exp (φ x / 2 - m) = Real.exp (-m) * Real.exp (1/2 * φ x) := fun x => by
    rw [← Real.exp_add]; congr 1; ring
  simp only [e, avg_smul]
  have h2 : avg (fun x => Real.exp (1/2 * φ x)) ≤ Real.exp m := by
    refine (avg_mono (hφ.smul _).exp (((Bd.const 1).add (hφ.smul (1/2))).add (hφ.sq.smul (1/4))) fun x => ?_).trans ?_
    · refine (exp_bound (by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; linarith [h1 x])).trans_eq (by ring)
    · rw [avg_add ((Bd.const 1).add (hφ.smul (1/2))) (hφ.sq.smul (1/4)), avg_add (.const _) (hφ.smul _), avg_const, avg_smul, avg_smul]
      linarith [Real.add_one_le_exp m]
  calc _ ≤ Real.exp (-m) * Real.exp m := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

variable {ι : Type} [Fintype ι] [Nonempty ι] {θ : ι → ℝ → ℝ} {X E : ℝ}

lemma log_step_exp {S l X N : ℝ} (hS : 0 < S) (hX : 0 < X) (hN : 0 < N) :
    S * l ≤ S * (Real.log X - 2) + N * Real.exp l + S^2 / (N * X) := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < N * Real.exp l / S by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < S / (N * X) by positivity)
  rw [Real.log_div (by positivity) hS.ne', Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
  rw [Real.log_div hS.ne' (by positivity), Real.log_mul hN.ne' hX.ne'] at h2
  have h3 : l ≤ Real.log X - 2 + N * Real.exp l / S + S / (N * X) := by linarith
  calc _ ≤ S * (Real.log X - 2 + N * Real.exp l / S + S / (N * X)) := mul_le_mul_of_nonneg_left h3 hS.le
    _ = _ := by field_simp

/-- The second sample is integrated out. Here φ is the estimate from the first one. -/
lemma second_sample (hθ : ∀ i, Bd (θ i)) (hb : ∀ i x, |θ i x| ≤ 1/2) (h0 : ∀ i, avg (θ i) = 0) (hX : 0 < X)
    {A : ι → ℝ} (hA : ∀ i, 0 < A i) (hφ : Bd φ) (h1 : ∀ x, |φ x| ≤ 1) :
    ∑ i, A i * (n/4 * (2 * avg (fun x => φ x * θ i x) - avg fun x => φ x ^ 2)) ≤
      (Real.log X - 2) * ∑ i, A i + Fintype.card ι +
      (∑ i, ∑ j, A i * A j * (1 + avg fun x => θ i x * θ j x)^n) / (Fintype.card ι * X) := by
  have hN : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp : ∀ i x, 0 < 1 + θ i x := fun i x => by linarith [(abs_le.1 (hb i x)).1]
  have hB : ∀ i, Bd fun x => 1 + θ i x := fun i => (Bd.const 1).add (hθ i)
  have hav : ∀ i, avg (fun x => 1 + θ i x) = 1 := fun i => by rw [avg_add (.const _) (hθ i), avg_const, h0, add_zero]
  set m := avg φ / 2 + avg (fun x => φ x ^ 2) / 4 with hm
  have hψ : Bd fun x => φ x / 2 - m := by
    have := (hφ.smul (1/2)).sub (.const m)
    refine ⟨by have := hφ.1; fun_prop, this.2.imp fun B h x => ?_⟩
    have := h x; beta_reduce at this ⊢; rwa [show 1/2 * φ x = φ x / 2 by ring] at this
  let p : ι → Survey.Sample n → ℝ := fun i => dens fun x => 1 + θ i x
  have bp : ∀ i, Bd (p i) := fun i => (hB i).dens
  let S : Survey.Sample n → ℝ := fun z => ∑ i, A i * p i z
  have hS : ∀ z, 0 < S z := fun z => Finset.sum_pos (fun i _ => mul_pos (hA i) (Finset.prod_pos fun _ _ => hp i _))
    Finset.univ_nonempty
  have bS : Bd S := Bd.sum _ fun i => (bp i).smul _
  let l : Survey.Sample n → ℝ := fun z => ∑ k, (φ (z k) / 2 - m)
  have bl : Bd l := Bd.sum _ fun k => hψ.comp (measurable_pi_apply k)
  have hl : ∀ z, Real.exp (l z) = dens (fun x => Real.exp (φ x / 2 - m)) z := fun z => Real.exp_sum _ _
  have key := integral_mono (μ := units n) ((bS.mul bl).integrable _)
    ((((bS.mul (.const (Real.log X - 2))).add (bl.exp.smul (Fintype.card ι))).add (bS.sq.mul (.const (Fintype.card ι * X)⁻¹))).integrable _)
    fun z => (log_step_exp (hS z) hX hN).trans_eq (by rw [div_eq_mul_inv])
  have e1 : ∫ z, S z ∂units n = ∑ i, A i := by
    simp only [S]
    rw [integral_finsetSum _ fun i _ => ((bp i).smul _).integrable _]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_const_mul, int_dens, hav, one_pow, mul_one]
  have e2 : ∫ z, S z ^ 2 ∂units n = ∑ i, ∑ j, A i * A j * (1 + avg fun x => θ i x * θ j x)^n := by
    have hSS : ∀ z, S z ^ 2 = ∑ i, ∑ j, A i * A j * (p i z * p j z) := fun z => by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [hSS]
    rw [integral_finsetSum _ fun i _ => (Bd.sum _ fun j => ((bp i).mul (bp j)).smul _).integrable _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (((bp i).mul (bp j)).smul _).integrable _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    simp only [p, prod_dens]
    rw [int_dens]
    congr 2
    have : ∀ x, (1 + θ i x) * (1 + θ j x) = (1 + θ i x) + (θ j x + θ i x * θ j x) := fun x => by ring
    simp only [this]
    rw [avg_add (hB i) ((hθ j).add ((hθ i).mul (hθ j))), avg_add (hθ j) ((hθ i).mul (hθ j)), hav, h0, zero_add]
  have e3 : ∫ z, S z * l z ∂units n = ∑ i, A i * (n/4 * (2 * avg (fun x => φ x * θ i x) - avg fun x => φ x ^ 2)) := by
    have : ∀ z, S z * l z = ∑ i, A i * (p i z * l z) := fun z => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [this]
    rw [integral_finsetSum _ fun i _ => (((bp i).mul bl).smul _).integrable _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, int_dens_sum (φ := fun x => φ x / 2 - m) (hB i) (hav i) hψ]
    have : ∀ x, (1 + θ i x) * (φ x / 2 - m) = 1/2 * φ x + (1/2 * (φ x * θ i x) - m * (1 + θ i x)) := fun x => by ring
    simp only [this]
    rw [avg_add (hφ.smul _) (((hφ.mul (hθ i)).smul _).sub ((hB i).smul _)), avg_sub ((hφ.mul (hθ i)).smul _) ((hB i).smul _),
      avg_smul, avg_smul, avg_smul, hav, hm]
    ring
  have e4 : ∫ z, Real.exp (l z) ∂units n ≤ 1 := by
    simp only [hl]; rw [int_dens]
    exact pow_le_one₀ (avg_nonneg fun _ => (Real.exp_pos _).le) (test_le hφ h1)
  rw [e3, integral_add (((bS.mul (.const _)).add (bl.exp.smul _)).integrable _) ((bS.sq.mul (.const _)).integrable _),
    integral_add ((bS.mul (.const _)).integrable _) ((bl.exp.smul _).integrable _), integral_mul_const, integral_mul_const,
    integral_const_mul, e1, e2, ← div_eq_mul_inv] at key
  have := mul_le_mul_of_nonneg_left e4 hN.le
  linarith

/-- The estimate of θ, cut off at ±1. -/
def clip (y : ℝ) : ℝ := max (-1) (min 1 (y - 1))

lemma clip_abs (y : ℝ) : |clip y| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clip_near {y t : ℝ} (ht : |t| ≤ 1/2) : (clip y - t)^2 ≤ (y - (1 + t))^2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  unfold clip
  rcases le_total 1 (y-1) with h | h
  · rw [min_eq_left h, max_eq_right (by norm_num)]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · rw [min_eq_right h]
    rcases le_total (-1) (y-1) with h3 | h3
    · rw [max_eq_right h3]; exact le_of_eq (by ring)
    · rw [max_eq_left h3]; nlinarith

/-- **Two copies bound the risk.** -/
theorem two_samples (hn : 1 ≤ n) (hm : ∀ i, Measurable (θ i)) (hb : ∀ i x, |θ i x| ≤ 1/2) (h0 : ∀ i, avg (θ i) = 0)
    (hE : ∀ i, avg (fun x => θ i x ^ 2) = E) (hX : 0 < X)
    (h : ∑ i, ∑ j, Real.exp (2 * n * avg fun x => θ i x * θ j x) ≤ Fintype.card ι ^ 2 * X)
    {est : Survey.Sample n → ℝ → ℝ} (hest : Measurable (Function.uncurry est)) :
    ∃ i, ENNReal.ofReal (E - 4 / n * Real.log X) ≤ sampleRisk est fun x => 1 + θ i x := by
  have hN : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hθ : ∀ i, Bd (θ i) := fun i => .of_le (hm i) (hb i)
  have hp : ∀ i x, 0 < 1 + θ i x := fun i x => by linarith [(abs_le.1 (hb i x)).1]
  have hB : ∀ i, Bd fun x => 1 + θ i x := fun i => (Bd.const 1).add (hθ i)
  have hav : ∀ i, avg (fun x => 1 + θ i x) = 1 := fun i => by rw [avg_add (.const _) (hθ i), avg_const, h0, add_zero]
  let p : ι → Survey.Sample n → ℝ := fun i => dens fun x => 1 + θ i x
  have bp : ∀ i, Bd (p i) := fun i => (hB i).dens
  have pp : ∀ i X, 0 < p i X := fun i X => Finset.prod_pos fun _ _ => hp i _
  have hsq : ∀ i (φ : ℝ → ℝ), Bd φ → avg (fun x => (φ x - θ i x)^2) =
      E - 4/n * (n/4 * (2 * avg (fun x => φ x * θ i x) - avg fun x => φ x ^ 2)) := fun i φ hφ => by
    have : ∀ x, (φ x - θ i x)^2 = φ x ^ 2 + (θ i x ^ 2 - 2 * (φ x * θ i x)) := fun x => by ring
    simp only [this]
    rw [avg_add hφ.sq ((hθ i).sq.sub ((hφ.mul (hθ i)).smul 2)), avg_sub (hθ i).sq ((hφ.mul (hθ i)).smul 2), avg_smul, hE]
    field_simp; ring
  let q : ι → Survey.Sample n → ℝ := fun i Z => avg fun x => (clip (est Z x) - θ i x)^2
  have q0 : ∀ i Z, 0 ≤ q i Z := fun i Z => avg_nonneg fun x => sq_nonneg _
  have hc : ∀ Z, Bd fun x => clip (est Z x) := fun Z => by
    refine .of_le ?_ fun x => clip_abs _
    have := hest.comp (measurable_prodMk_left (x := Z))
    exact measurable_const.max (measurable_const.min (this.sub_const 1))
  let inner : ι → Survey.Sample n → ℝ≥0∞ := fun i Z => ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((est Z x - (1 + θ i x))^2)
  have hin : ∀ i, Measurable (inner i) := fun i =>
    (((hest.sub (((hm i).comp measurable_snd).const_add 1)).pow_const 2).ennreal_ofReal).lintegral_prod_right'
  have hq : ∀ i Z, ENNReal.ofReal (q i Z) ≤ inner i Z := fun i Z => by
    simp only [q, avg, inner]
    rw [ofReal_integral_eq_lintegral_ofReal ((hc Z).sub (hθ i)).sq.int (ae_of_all _ fun x => sq_nonneg _)]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (clip_near (hb i x))
  have hr : ∀ i, sampleRisk est (fun x => 1 + θ i x) = ∫⁻ Z, ENNReal.ofReal (p i Z) * inner i Z ∂units n := fun i => by
    rw [sampleRisk, samples_dens (hB i).1 (fun x => (hp i x).le) (C := 3/2) fun x => by linarith [(abs_le.1 (hb i x)).2],
      lintegral_withDensity_eq_lintegral_mul _ (bp i).1.ennreal_ofReal (hin i)]
    rfl
  let H : Survey.Sample n → ℝ := fun Z => E * ∑ i, p i Z - 4/n * ((Real.log X - 2) * ∑ i, p i Z + Fintype.card ι +
    (∑ i, ∑ j, p i Z * p j Z * (1 + avg fun x => θ i x * θ j x)^n) * (Fintype.card ι * X)⁻¹)
  have hH : ∀ Z, H Z ≤ ∑ i, p i Z * q i Z := fun Z => by
    have := second_sample (n := n) hθ hb h0 hX (A := fun i => p i Z) (fun i => pp i Z) (hc Z) fun x => clip_abs _
    have e : ∑ i, p i Z * q i Z = E * ∑ i, p i Z - 4/n * ∑ i, p i Z * (n/4 * (2 * avg (fun x => clip (est Z x) * θ i x) -
        avg fun x => clip (est Z x) ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [q]; rw [hsq i _ (hc Z)]; ring
    simp only [H]
    rw [e, ← div_eq_mul_inv]
    have h4 : (0:ℝ) < 4/n := by positivity
    linarith [mul_le_mul_of_nonneg_left this h4.le]
  have b1 : Bd fun Z => ∑ i, p i Z := Bd.sum _ bp
  have b2 : Bd fun Z => ∑ i, ∑ j, p i Z * p j Z * (1 + avg fun x => θ i x * θ j x)^n :=
    Bd.sum _ fun i => Bd.sum _ fun j => ((bp i).mul (bp j)).mul (.const _)
  have b3 : Bd fun Z => (Real.log X - 2) * ∑ i, p i Z + (Fintype.card ι : ℝ) := (b1.smul _).add (.const _)
  have b4 : Bd fun Z => (∑ i, ∑ j, p i Z * p j Z * (1 + avg fun x => θ i x * θ j x)^n) * (Fintype.card ι * X)⁻¹ :=
    b2.mul (.const _)
  have bH : Bd H := (b1.smul _).sub ((b3.add b4).smul _)
  have hint : Fintype.card ι * (E - 4/n * Real.log X) ≤ ∫ Z, H Z ∂units n := by
    have e1 : ∫ Z, ∑ i, p i Z ∂units n = Fintype.card ι := by
      rw [integral_finsetSum _ fun i _ => (bp i).integrable _]; simp [p, int_dens, hav]
    have e2 : ∫ Z, ∑ i, ∑ j, p i Z * p j Z * (1 + avg fun x => θ i x * θ j x)^n ∂units n ≤ Fintype.card ι ^ 2 * X := by
      have e0 : ∫ Z, ∑ i, ∑ j, p i Z * p j Z * (1 + avg fun x => θ i x * θ j x)^n ∂units n =
          ∑ i, ∑ j, (1 + avg fun x => θ i x * θ j x)^n * (1 + avg fun x => θ i x * θ j x)^n := by
        rw [integral_finsetSum _ fun i _ => (Bd.sum _ fun j => ((bp i).mul (bp j)).mul (.const _)).integrable _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => (((bp i).mul (bp j)).mul (.const _)).integrable _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_mul_const]
        simp only [p, prod_dens]
        rw [int_dens]
        congr 2
        have : ∀ x, (1 + θ i x) * (1 + θ j x) = (1 + θ i x) + (θ j x + θ i x * θ j x) := fun x => by ring
        simp only [this]
        rw [avg_add (hB i) ((hθ j).add ((hθ i).mul (hθ j))), avg_add (hθ j) ((hθ i).mul (hθ j)), hav, h0, zero_add]
      rw [e0]
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_).trans h
      · have h1 : 0 ≤ 1 + avg fun x => θ i x * θ j x := by
          have := (avg_mem (A := -1) (B := 1) ((hθ i).mul (hθ j)) (fun x => ?_) fun x => ?_).1
          · linarith
          all_goals
            have h2 := abs_le.1 ((abs_mul (θ i x) (θ j x)).trans_le (mul_le_mul (hb i x) (hb j x) (abs_nonneg _) (by norm_num)))
            linarith [h2.1, h2.2]
        have h2 := pow_le_pow_left₀ h1 ((add_comm _ _).trans_le (Real.add_one_le_exp (avg fun x => θ i x * θ j x))) n
        rw [← Real.exp_natCast_mul] at h2
        refine (mul_le_mul h2 h2 (by positivity) (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add]; congr 1; ring
    have e : ∫ Z, H Z ∂units n = E * Fintype.card ι - 4/n * ((Real.log X - 2) * Fintype.card ι + Fintype.card ι +
        (∫ Z, ∑ i, ∑ j, p i Z * p j Z * (1 + avg fun x => θ i x * θ j x)^n ∂units n) * (Fintype.card ι * X)⁻¹) := by
      simp only [H]
      rw [integral_sub ((b1.smul _).integrable _) (((b3.add b4).smul _).integrable _), integral_const_mul, integral_const_mul,
        integral_add (b3.integrable _) (b4.integrable _), integral_add ((b1.smul _).integrable _) (integrable_const _),
        integral_const_mul, integral_mul_const, e1]
      simp
    have h5 : (∫ Z, ∑ i, ∑ j, p i Z * p j Z * (1 + avg fun x => θ i x * θ j x)^n ∂units n) * (Fintype.card ι * X)⁻¹ ≤
        Fintype.card ι := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    have h4 : (0:ℝ) < 4/n := by positivity
    rw [e]
    linarith [mul_le_mul_of_nonneg_left h5 h4.le]
  by_contra! hcon
  have hlt : ∑ i, sampleRisk est (fun x => 1 + θ i x) < ∑ _i : ι, ENNReal.ofReal (E - 4/n * Real.log X) :=
    ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hcon i
  refine absurd hlt (not_lt.2 ?_)
  simp only [hr]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← lintegral_finsetSum (f := fun i Z => ENNReal.ofReal (p i Z) * inner i Z) _ fun i _ => (bp i).1.ennreal_ofReal.mul (hin i)]
  have bH' : Bd fun Z => max (H Z) 0 := by
    obtain ⟨m, B, hB⟩ := bH
    exact ⟨m.max measurable_const, B, fun Z => by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((le_abs_self _).trans (hB Z)) ((abs_nonneg _).trans (hB Z))⟩
  calc (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (E - 4/n * Real.log X)
      = ENNReal.ofReal (Fintype.card ι * (E - 4/n * Real.log X)) := by
        rw [ENNReal.ofReal_mul hN.le, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (∫ Z, max (H Z) 0 ∂units n) := ENNReal.ofReal_le_ofReal (hint.trans
        (integral_mono (bH.integrable _) (bH'.integrable _) fun Z => le_max_left _ _))
    _ = ∫⁻ Z, ENNReal.ofReal (max (H Z) 0) ∂units n :=
        ofReal_integral_eq_lintegral_ofReal (bH'.integrable _) (.of_forall fun Z => le_max_right _ _)
    _ ≤ ∫⁻ Z, ENNReal.ofReal (∑ i, p i Z * q i Z) ∂units n := lintegral_mono fun Z =>
        ENNReal.ofReal_le_ofReal (max_le (hH Z) (Finset.sum_nonneg fun i _ => mul_nonneg (pp i Z).le (q0 i Z)))
    _ ≤ _ := lintegral_mono fun Z => by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (pp i Z).le (q0 i Z)]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [ENNReal.ofReal_mul (pp i Z).le]
        exact mul_le_mul_right (hq i Z) _

end SampleTree
