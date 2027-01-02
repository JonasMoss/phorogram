import SampleTree.Density.Approx
import SampleTree.Density.Lower
import SampleTree.Upper

/-! # The upper bound for densities

Least squares over the lattice step functions with at most k nodes and values between -3M and 4M. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SampleTree

local notation "pd" => OracleCount.NoUniform.dens

variable {M : ℝ} {n : ℕ} {f u g₀ g₁ : ℝ → ℝ}

/-- The exponent of the exponential bound for one observation. -/
def dev (M : ℝ) (f u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x / (16*M) - (avg (fun x => f x * u x) / (16*M) + avg (fun x => u x ^ 2) / (128*M))

lemma bd_dev (M : ℝ) (f : ℝ → ℝ) (hu : Bd u) : Bd (dev M f u) := by
  have := (hu.smul (1/(16*M))).sub (.const (avg (fun x => f x * u x) / (16*M) + avg (fun x => u x ^ 2) / (128*M)))
  convert this using 2; unfold dev; ring

/-- Bernstein's bound for a function between -7M and 7M. -/
lemma dev_mean (hf : DensityLE M f) (hu : Bd u) (h : ∀ x, |u x| ≤ 7*M) :
    avg (fun x => f x * Real.exp (dev M f u x)) ≤ Real.exp (-avg (fun x => u x ^ 2) / (256*M)) := by
  have hM0 : 0 < M := by linarith [hf.one_le]
  set a := avg fun x => f x * u x
  set b := avg fun x => u x ^ 2
  have e : ∀ x, f x * Real.exp (dev M f u x) = Real.exp (-(a/(16*M) + b/(128*M))) * (f x * Real.exp (u x / (16*M))) := fun x => by
    rw [dev, sub_eq_add_neg, Real.exp_add]; ring
  have hE : Bd fun x => Real.exp (u x / (16*M)) := by
    have := (hu.smul (1/(16*M))).exp
    convert this using 3; ring
  have h1 : avg (fun x => f x * Real.exp (u x / (16*M))) ≤ 1 + (a/(16*M) + b/(256*M)) := by
    refine (avg_mono (hf.bd.mul hE) (hf.bd.add (((hf.bd.mul hu).smul (1/(16*M))).add (hu.sq.smul (1/(256*M))))) fun x => ?_).trans_eq ?_
    · have h2 : |u x / (16*M)| ≤ 1 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 16*M), div_le_one (by positivity)]; linarith [h x]
      have h3 := mul_le_mul_of_nonneg_left (exp_bound h2) (hf.nonneg x)
      have h4 : f x * (u x / (16*M))^2 ≤ 1/(256*M) * u x ^ 2 := by
        calc _ ≤ M * (u x / (16*M))^2 := by gcongr; exact hf.le x
          _ = _ := by field_simp; ring
      calc _ ≤ _ := h3
        _ = f x + (1/(16*M) * (f x * u x) + f x * (u x / (16*M))^2) := by ring
        _ ≤ _ := by gcongr
    · rw [avg_add hf.bd (((hf.bd.mul hu).smul _).add (hu.sq.smul _)), avg_add ((hf.bd.mul hu).smul _) (hu.sq.smul _), avg_smul,
        avg_smul, hf.avg]; ring
  simp only [e]
  rw [avg_smul]
  calc _ ≤ Real.exp (-(a/(16*M) + b/(128*M))) * Real.exp (a/(16*M) + b/(256*M)) := by
        gcongr; exact h1.trans (by rw [add_comm]; exact Real.add_one_le_exp _)
    _ = _ := by rw [← Real.exp_add]; congr 1; field_simp; ring

/-- The least squares criterion. -/
def crit (g : ℝ → ℝ) (X : Survey.Sample n) : ℝ := avg (fun x => g x ^ 2) - 2/n * ∑ k, g (X k)

lemma crit_loss (hn : 1 ≤ n) (hM : 0 < M) (hf : Bd f) (h0 : Bd g₀) (h1 : Bd g₁) {X : Survey.Sample n} {L : ℝ}
    (hc : crit g₁ X ≤ crit g₀ X) (hL : ∑ k, dev M f (fun x => g₁ x - g₀ x) (X k) ≤ L) :
    avg (fun x => (g₁ x - f x)^2) ≤ 3 * avg (fun x => (g₀ x - f x)^2) + 64*M/n * L := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hu : Bd fun x => g₁ x - g₀ x := h1.sub h0
  have sq : ∀ g, Bd g → avg (fun x => (g x - f x)^2) = avg (fun x => g x ^ 2) - 2 * avg (fun x => f x * g x) + avg fun x => f x ^ 2 := fun g hg => by
    have : ∀ x, (g x - f x)^2 = (g x ^ 2 - 2 * (f x * g x)) + f x ^ 2 := fun x => by ring
    simp only [this]
    rw [avg_add (hg.sq.sub ((hf.mul hg).smul _)) hf.sq, avg_sub hg.sq ((hf.mul hg).smul _), avg_smul]
  have e1 : avg (fun x => f x * (g₁ x - g₀ x)) = avg (fun x => f x * g₁ x) - avg fun x => f x * g₀ x := by
    rw [← avg_sub (hf.mul h1) (hf.mul h0)]; congr 1; funext x; ring
  have e2 : avg (fun x => (g₁ x - g₀ x)^2) ≤ 2 * avg (fun x => (g₁ x - f x)^2) + 2 * avg fun x => (g₀ x - f x)^2 := by
    rw [← avg_smul, ← avg_smul, ← avg_add ((h1.sub hf).sq.smul _) ((h0.sub hf).sq.smul _)]
    exact avg_mono hu.sq (((h1.sub hf).sq.smul _).add ((h0.sub hf).sq.smul _)) fun x => by
      nlinarith [sq_nonneg ((g₁ x - f x) + (g₀ x - f x))]
  simp only [dev, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div] at hL
  rw [crit, crit] at hc
  set S₁ := ∑ k, g₁ (X k)
  set S₀ := ∑ k, g₀ (X k)
  set P := avg fun x => f x * (g₁ x - g₀ x)
  set Q := avg fun x => (g₁ x - g₀ x)^2
  have h3 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 32*M/n)
  have h4 : 32*M/n * ((S₁ - S₀)/(16*M) - n * (P/(16*M) + Q/(128*M))) = 2/n * S₁ - 2/n * S₀ - 2 * P - Q/4 := by field_simp; ring
  rw [h4] at h3
  have h5 : 64*M/n * L = 2 * (32*M/n * L) := by ring
  rw [h5]
  linarith [sq g₁ h1, sq g₀ h0]

lemma sampleRisk_eq (hf : DensityLE M f) {est : Survey.Sample n → ℝ → ℝ} (hest : Measurable (Function.uncurry est))
    (hb : ∀ X, Bd (est X)) : sampleRisk est f =
      ∫⁻ X, ENNReal.ofReal (pd f X) * ENNReal.ofReal (avg fun x => (est X x - f x)^2) ∂units n := by
  have hin : Measurable fun X => ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((est X x - f x)^2) :=
    (((hest.sub (hf.meas.comp measurable_snd)).pow_const 2).ennreal_ofReal).lintegral_prod_right'
  rw [sampleRisk, samples_dens hf.meas hf.nonneg hf.le, lintegral_withDensity_eq_lintegral_mul _ hf.bd.dens.1.ennreal_ofReal hin]
  refine lintegral_congr fun X => ?_
  rw [Pi.mul_apply, avg, ofReal_integral_eq_lintegral_ofReal ((hb X).sub hf.bd).sq.int (ae_of_all _ fun x => sq_nonneg _)]
  rfl

/-- The step functions with at most 2k nodes and values between -7M and 7M. -/
def trees (Z N k : ℕ) (η M : ℝ) : Finset (Ter (2*Z) N) := by
  classical exact Finset.univ.filter fun r : Ter (2*Z) N => size N r ≤ 2*k ∧ ∀ x, |val N η r x| ≤ 7*M

/-- The mean of the sum over all trees. -/
lemma mean_trees {Z N : ℕ} {η : ℝ} (hM0 : 0 < M) (hn : 1 ≤ n) (hη2 : η^2 = M/n) (k : ℕ) (hf : DensityLE M f) :
    ∫ X, pd f X * ∑ r ∈ trees Z N k η M, Real.exp (∑ k, dev M f (val N η r) (X k)) ∂units n ≤ 2 * 4096^(2*k) := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have e : ∀ X : Survey.Sample n, pd f X * ∑ r ∈ trees Z N k η M, Real.exp (∑ k, dev M f (val N η r) (X k)) =
      ∑ r ∈ trees Z N k η M, pd (fun x => f x * Real.exp (dev M f (val N η r) x)) X := fun X => by
    simp only [Finset.mul_sum, ← prod_dens]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1; exact Real.exp_sum _ _
  have bE : ∀ r : Ter (2*Z) N, Bd fun x => f x * Real.exp (dev M f (val N η r) x) := fun r => hf.bd.mul (bd_dev M f (bd_val r)).exp
  simp only [e]
  rw [integral_finsetSum _ fun r _ => (bE r).dens.integrable _]
  have h1 : ∀ r ∈ trees Z N k η M, ∫ X, pd (fun x => f x * Real.exp (dev M f (val N η r) x)) X ∂units n ≤
      4096^(2*k) * ((1/4096:ℝ)^size N r * Real.exp (-sqs N r/256)) := fun r hr => by
    obtain ⟨-, s1, s2⟩ := Finset.mem_filter.1 hr
    rw [int_dens]
    refine (pow_le_pow_left₀ (avg_nonneg fun x => mul_nonneg (hf.nonneg x) (Real.exp_pos _).le) (dev_mean hf (bd_val r) s2) n).trans ?_
    rw [← Real.exp_natCast_mul, avg_val_sq, hη2, show (n:ℝ) * (-(M/n * sqs N r)/(256*M)) = -sqs N r/256 by field_simp, ← mul_assoc]
    refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
    rw [one_div_pow, mul_one_div, one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) s1
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, mul_comm (2:ℝ)]
  gcongr
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity).trans (tree_sum _ _)

/-- **The estimator for trees with at most k nodes.** -/
theorem exists_least_squares (hn : 1 ≤ n) (hM : 1 ≤ M) (k : ℕ) : ∃ est : Survey.Sample n → ℝ → ℝ,
    Measurable (Function.uncurry est) ∧ ∀ f, DensityLE M f → ∀ T, IsTree T → T.card ≤ k →
      sampleRisk est f ≤ 3 * (bias f T + ENNReal.ofReal (2*M/n) * T.card) + ENNReal.ofReal (64*M/n * (17*k + 2)) := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hM0 : 0 < M := by linarith
  set m := n * M with hm
  have hm1 : 1 ≤ m := one_le_mul_of_one_le_of_one_le hn1 hM
  obtain ⟨N, N1, N2⟩ := exists_nat_pow_near hm1 (one_lt_two (α := ℝ))
  rw [pow_succ, mul_comm] at N2
  replace N2 := N2.le
  obtain ⟨Z, hZ⟩ := exists_nat_ge (Real.sqrt m + 1)
  set η := M / Real.sqrt m with hη
  have hη2 : η^2 = M/n := by rw [hη, div_pow, Real.sq_sqrt (by positivity), hm]; field_simp
  obtain ⟨-, sl⟩ := slack_mem hm1
  have sl' := mul_le_mul_of_nonneg_left sl hM0.le
  let G : Ter Z N → ℝ → ℝ := fun t x => 1 + val N η t x
  have bG : ∀ t, Bd (G t) := fun t => (Bd.const 1).add (bd_val t)
  let S := Finset.univ.filter fun t : Ter Z N => size N t ≤ k ∧ ∀ x, G t x ∈ Icc (-(3*M)) (4*M)
  have hS : ∀ t, t ∈ S ↔ size N t ≤ k ∧ ∀ x, G t x ∈ Icc (-(3*M)) (4*M) := fun t => by simp [S]
  obtain ⟨U, u1, u2, u3⟩ := exists_largest (S := S) ⟨nil N, (hS _).2 ⟨by simp, fun x => by
    simp only [G, val_nil]; exact ⟨by linarith, by linarith⟩⟩⟩ (g := fun t (X : Survey.Sample n) => -crit (G t) X) fun t => by
      refine (Measurable.sub measurable_const (measurable_const.mul ?_)).neg
      exact (Bd.sum Finset.univ fun i => (bG t).comp (measurable_pi_apply i)).1
  have hest : Measurable (Function.uncurry fun X => G (U X)) := by
    have e : (Function.uncurry fun X => G (U X)) = fun p : Survey.Sample n × ℝ => ∑ t, if U p.1 = t then G t p.2 else 0 := by
      funext p; simp [Function.uncurry]
    rw [e]
    exact Finset.measurable_fun_sum _ fun t _ => Measurable.ite (measurable_fst (u3 t)) ((bG t).1.comp measurable_snd) measurable_const
  refine ⟨fun X => G (U X), hest, fun f hf T hT hk => ?_⟩
  obtain ⟨t₀, a1, a2, a3⟩ := approx hM0 N1 N2 hZ hf.bd hf.nonneg hf.le hT
  rw [hf.avg] at a2 a3
  have ht₀ : t₀ ∈ S := (hS _).2 ⟨a1.trans hk, fun x => ⟨by linarith [(a2 x).1], by linarith [(a2 x).2]⟩⟩
  set B := avg fun x => (G t₀ x - f x)^2 with hB
  have hB' : ENNReal.ofReal B ≤ bias f T + ENNReal.ofReal (2*M/n) * T.card := by
    refine le_of_eq_of_le ?_ (a3.trans_eq ?_)
    · congr 1; rw [hB]; congr 1; funext x; simp only [G]; ring
    · congr 3; rw [hm]; field_simp
  have B0 : 0 ≤ B := avg_nonneg fun _ => sq_nonneg _
  let R := trees Z N k η M
  let W : Ter (2*Z) N → Survey.Sample n → ℝ := fun r X => Real.exp (∑ k, dev M f (val N η r) (X k))
  have bW : ∀ r, Bd (W r) := fun r => Bd.exp (Bd.sum _ fun k => (bd_dev M f (bd_val r)).comp (measurable_pi_apply k))
  let Zs : Survey.Sample n → ℝ := fun X => ∑ r ∈ R, W r X
  have bZ : Bd Zs := Bd.sum _ bW
  set Λ : ℝ := 2 * 4096^(2*k) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hlog : Real.log Λ ≤ 17*k + 1 := by
    have h1 : Λ = 2^(24*k+1) := by
      rw [hΛ, show (4096:ℝ) = 2^12 by norm_num, ← pow_mul, pow_succ]; ring_nf
    rw [h1, Real.log_pow]
    have := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity : (0:ℝ) ≤ ((24*k+1:ℕ):ℝ))
    refine this.trans ?_
    push_cast
    have : (0:ℝ) ≤ k := by positivity
    linarith
  have hlog0 : 0 ≤ Real.log Λ := Real.log_nonneg (by
    have : (1:ℝ) ≤ 4096^(2*k) := one_le_pow₀ (by norm_num)
    linarith)
  -- the loss at each sample
  have hX : ∀ X, avg (fun x => (G (U X) x - f x)^2) ≤ 3 * B + 64*M/n * (Zs X / Λ + Real.log Λ) := fun X => by
    obtain ⟨r, r1, r2⟩ := exists_diff (U X) t₀
    have hU := (hS _).1 (u1 X)
    have h0 := (hS _).1 ht₀
    have hr : r ∈ R := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, fun x => ?_⟩
      rw [r2, show val N η (U X) x - val N η t₀ x = G (U X) x - G t₀ x by simp only [G]; ring]
      exact abs_le.2 ⟨by linarith [(hU.2 x).1, (h0.2 x).2], by linarith [(hU.2 x).2, (h0.2 x).1]⟩
    have hWZ : W r X ≤ Zs X := Finset.single_le_sum (f := fun r => W r X) (fun r _ => (Real.exp_pos _).le) hr
    have hZ0 : 0 < Zs X := (Real.exp_pos _).trans_le hWZ
    have h3 : ∑ k, dev M f (val N η r) (X k) ≤ Real.log (Zs X) := by
      rw [← Real.log_exp (∑ k, dev M f (val N η r) (X k))]; exact Real.log_le_log (Real.exp_pos _) hWZ
    have h4 : Real.log (Zs X) ≤ Zs X / Λ + Real.log Λ := by
      have := Real.log_le_sub_one_of_pos (div_pos hZ0 hΛ0)
      rw [Real.log_div hZ0.ne' hΛ0.ne'] at this; linarith
    have e : val N η r = fun x => G (U X) x - G t₀ x := by funext x; rw [r2]; simp only [G]; ring
    rw [e] at h3
    exact crit_loss hn hM0 hf.bd (bG _) (bG _) (neg_le_neg_iff.1 (u2 X t₀ ht₀)) (h3.trans h4)
  have hmean : ∫ X, pd f X * Zs X ∂units n ≤ Λ := mean_trees hM0 hn hη2 k hf
  have bH : Bd fun X => 3 * B + 64*M/n * (Zs X / Λ + Real.log Λ) := by
    have := (Bd.const (α := Survey.Sample n) (3*B)).add (((bZ.smul (1/Λ)).add (.const (Real.log Λ))).smul (64*M/n))
    convert this using 5; ring
  have d0 : ∀ X : Survey.Sample n, 0 ≤ pd f X := fun X => Finset.prod_nonneg fun _ _ => hf.nonneg _
  have H0 : ∀ X, 0 ≤ 3 * B + 64*M/n * (Zs X / Λ + Real.log Λ) := fun X => (avg_nonneg fun _ => sq_nonneg _).trans (hX X)
  rw [sampleRisk_eq hf hest fun X => bG _]
  calc _ ≤ ∫⁻ X, ENNReal.ofReal (pd f X * (3 * B + 64*M/n * (Zs X / Λ + Real.log Λ))) ∂units n := lintegral_mono fun X => by
        rw [ENNReal.ofReal_mul (d0 X)]; gcongr; exact hX X
    _ = ENNReal.ofReal (∫ X, pd f X * (3 * B + 64*M/n * (Zs X / Λ + Real.log Λ)) ∂units n) :=
        (ofReal_integral_eq_lintegral_ofReal ((hf.bd.dens.mul bH).integrable _) (ae_of_all _ fun X => mul_nonneg (d0 X) (H0 X))).symm
    _ ≤ ENNReal.ofReal (3 * B + 64*M/n * (17*k+2)) := ENNReal.ofReal_le_ofReal (by
        have e : ∀ X : Survey.Sample n, pd f X * (3 * B + 64*M/n * (Zs X / Λ + Real.log Λ)) =
            (3 * B + 64*M/n * Real.log Λ) * pd f X + 64*M/n * (1/Λ) * (pd f X * Zs X) := fun X => by ring
        simp only [e]
        rw [integral_add ((hf.bd.dens.smul _).integrable _) (((hf.bd.dens.mul bZ).smul _).integrable _), integral_const_mul,
          integral_const_mul, int_dens, hf.avg, one_pow, mul_one]
        have h1 : 1/Λ * ∫ X, pd f X * Zs X ∂units n ≤ 1 := by rw [one_div_mul_eq_div, div_le_one hΛ0]; exact hmean
        have h2 : 0 ≤ 64*M/n := by positivity
        have h3 := mul_le_mul_of_nonneg_left h1 h2
        have h4 := mul_le_mul_of_nonneg_left hlog h2
        rw [mul_assoc]; linarith)
    _ ≤ 3 * ENNReal.ofReal B + ENNReal.ofReal (64*M/n * (17*k+2)) := by
        refine ENNReal.ofReal_add_le.trans ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ _ := by gcongr

/-- **The upper bound.** -/
theorem upper_density (hn : 1 ≤ n) {Θ : Set (ℝ → ℝ)} (hM : ∀ f ∈ Θ, DensityLE M f) :
    sampleMinimax n Θ ≤ ENNReal.ofReal (2400 * M) * ⨆ f ∈ Θ, flatCost n f := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rcases Θ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exact (iInf₂_le (fun _ _ => 0) measurable_const).trans (by simp)
  have hM1 := (hM f₀ hf₀).one_le
  set a := ⨆ f ∈ Θ, flatCost n f with ha
  have hle : ∀ f ∈ Θ, flatCost n f ≤ a := fun f hf => le_iSup₂_of_le f hf le_rfl
  have hcost : ∀ f, flatCost n f = ⨅ (T : Finset Node) (_ : IsTree T), bias f T + ENNReal.ofReal (1/n) * T.card := fun f => by
    rw [flatCost, treeCost, Real.sq_sqrt (by positivity)]; rfl
  rcases lt_or_ge a (ENNReal.ofReal (1/n)) with h1 | h1
  · refine (iInf₂_le (fun _ _ => 1) measurable_const).trans (iSup₂_le fun f hf => ?_)
    have hd := hM f hf
    have h : min (bias f ∅) (ENNReal.ofReal (1/n)) ≤ flatCost n f := by
      rw [hcost]
      refine le_iInf₂ fun T _ => ?_
      rcases T.eq_empty_or_nonempty with rfl | hT
      · exact (min_le_left _ _).trans le_self_add
      · exact (min_le_right _ _).trans (le_add_left (le_mul_of_one_le_right' (by exact_mod_cast hT.card_pos)))
    have h2 := (min_le_iff.1 (h.trans (hle f hf))).resolve_right (not_le.2 h1)
    rw [bias_empty hd.bd, hd.avg] at h2
    rw [sampleRisk_eq hd measurable_const fun _ => .const 1, lintegral_mul_const _ hd.bd.dens.1.ennreal_ofReal]
    have h3 : ∫⁻ X, ENNReal.ofReal (pd f X) ∂units n = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hd.bd.dens.integrable _) (ae_of_all _ fun X => Finset.prod_nonneg fun _ _ => hd.nonneg _),
        int_dens, hd.avg, one_pow, ENNReal.ofReal_one]
    have h4 : avg (fun x => (1 - f x)^2) = avg fun x => (f x - 1)^2 := by congr 1; funext x; ring
    rw [h3, one_mul, h4]
    exact h2.trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (by linarith)))
  · rcases eq_or_ne a ∞ with h | h
    · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne']; exact le_top
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ a = ENNReal.ofReal r := ⟨a.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal h).symm⟩
    rw [hr, ENNReal.ofReal_le_ofReal_iff hr0, div_le_iff₀ hn0] at h1
    have hrp : 0 < r := pos_of_mul_pos_left (by linarith) hn0.le
    obtain ⟨est, hest, H⟩ := exists_least_squares (M := M) hn hM1 ⌊2 * r * n⌋₊
    refine (iInf₂_le est hest).trans (iSup₂_le fun f hf => ?_)
    have h2 : flatCost n f < ENNReal.ofReal (2*r) := (hle f hf).trans_lt (by
      rw [hr]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    simp only [hcost, iInf_lt_iff] at h2
    obtain ⟨T, hT, h2⟩ := h2
    have h3 : T.card ≤ ⌊2 * r * n⌋₊ := Nat.le_floor (by
      have : ENNReal.ofReal (1/n) * T.card ≤ ENNReal.ofReal (2*r) := le_add_self.trans h2.le
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by linarith),
        one_div_mul_eq_div, div_le_iff₀ hn0] at this
      exact this)
    refine (H f (hM f hf) T hT h3).trans ?_
    have h4 : bias f T + ENNReal.ofReal (2*M/n) * T.card ≤ ENNReal.ofReal (2*M) * ENNReal.ofReal (2*r) := by
      have h5 : ENNReal.ofReal (2*M/n) = ENNReal.ofReal (2*M) * ENNReal.ofReal (1/n) := by
        rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
      calc _ ≤ ENNReal.ofReal (2*M) * bias f T + ENNReal.ofReal (2*M) * (ENNReal.ofReal (1/n) * T.card) := by
            rw [h5, mul_assoc]; gcongr
            exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (by linarith))
        _ = ENNReal.ofReal (2*M) * (bias f T + ENNReal.ofReal (1/n) * T.card) := by ring
        _ ≤ _ := by gcongr
    have h6 : 64*M/n * (17*(⌊2 * r * n⌋₊:ℝ) + 2) ≤ 2304 * M * r := by
      have h7 := Nat.floor_le (by positivity : 0 ≤ 2 * r * n)
      calc _ ≤ 64*M/n * (36 * r * n) := by gcongr; linarith
        _ = _ := by field_simp; ring
    calc _ ≤ 3 * (ENNReal.ofReal (2*M) * ENNReal.ofReal (2*r)) + ENNReal.ofReal (2304 * M * r) := by gcongr
      _ = ENNReal.ofReal (3 * (2*M*(2*r)) + 2304 * M * r) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 3) (by norm_num),
            ENNReal.ofReal_mul (p := 2*M) (by positivity), ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (2400 * M * r) := ENNReal.ofReal_le_ofReal (by nlinarith [mul_pos (by linarith : 0 < M) hrp])
      _ = _ := by rw [hr, ENNReal.ofReal_mul (by positivity)]

end SampleTree
