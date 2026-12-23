module

public import GridGeneral.BestSplit

/-! # Halving the mesh strictly lowers the cost

`phi_double`: φ(2r) < φ(r) for every r > 0. Hence φ(r) > `sharpC` (`sharpC_lt_phi`): no finite
number of knots per length is as good as infinitely many.

The proof follows `oracle/notes/mesh-excess.md`, section 2. Every bin of the coarse mesh may be cut
once. The mean gain of a cut is at least a constant for bins of moderate length and moderate noise.
Elsewhere it is bounded below by a sum of terms that are additive over the bins, or proportional to
the cost (`gain_bin`). The mean is taken inside the optimum (`integral_opt_le`), so no measurable
choice of a partition is needed. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk

/-! ### The optimum -/

theorem opt_integrable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {C : Ω → ℕ → ℕ → ℝ}
    (hm : ∀ i j, Measurable fun w => C w i j) (hi : ∀ i j, Integrable (fun w => C w i j) ν)
    (m : ℕ) : Integrable (fun w => opt (C w) m) ν := by
  have h1 : Integrable (fun w => ∑ p ∈ Finset.range (m+1) ×ˢ Finset.range (m+1),
      |C w p.1 p.2|) ν := integrable_finsetSum _ fun p _ => (hi p.1 p.2).abs
  refine h1.mono' (opt_measurable hm m).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  simpa only [opt_zero_cost, sub_zero, Real.norm_eq_abs] using opt_lip (C w) (fun _ _ => 0) m

/-- The mean optimum is at most the optimum of the mean costs. -/
theorem integral_opt_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {C : Ω → ℕ → ℕ → ℝ}
    (hm : ∀ i j, Measurable fun w => C w i j) (hi : ∀ i j, Integrable (fun w => C w i j) ν)
    (m : ℕ) : ∫ w, opt (C w) m ∂ν ≤ opt (fun i j => ∫ w, C w i j ∂ν) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp [opt_zero]
    obtain ⟨i, h1, h2⟩ := opt_eq (fun i j => ∫ w, C w i j ∂ν) h0
    rw [h2]
    calc _ ≤ ∫ w, (opt (C w) i + C w i m) ∂ν :=
          integral_mono (opt_integrable hm hi m) ((opt_integrable hm hi i).add (hi i m))
            fun w => opt_le (C w) h1
      _ = ∫ w, opt (C w) i ∂ν + ∫ w, C w i m ∂ν := integral_add (opt_integrable hm hi i) (hi i m)
      _ ≤ _ := by linarith [ih i h1]

/-- A term that is additive over the bins leaves the optimum. -/
theorem opt_additive (c : ℕ → ℕ → ℝ) (F : ℕ → ℝ) (m : ℕ) :
    opt (fun i j => c i j + (F j - F i)) m ≤ opt c m + (F m - F 0) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp [opt_zero]
    obtain ⟨i, h1, h2⟩ := opt_eq c h0
    have h3 := opt_le (fun i j => c i j + (F j - F i)) h1
    linarith [ih i h1]

/-! ### The gain of one cut -/

/-- Mean gain of a cut at distance c. -/
def gain (η c : ℝ) : ℝ := ∫ z, max 0 (η - (z - c)^2) ∂gaussianReal 0 1

theorem gain_abs {η : ℝ} (hη : 0 ≤ η) (z c : ℝ) : ‖max 0 (η - (z - c)^2)‖ ≤ η := by
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le hη (by linarith [sq_nonneg (z-c)])

theorem gain_nonneg (η c : ℝ) : 0 ≤ gain η c := integral_nonneg fun _ => le_max_left _ _

theorem gain_cont {η : ℝ} (hη : 0 ≤ η) : Continuous (gain η) := by
  refine continuous_of_dominated (bound := fun _ => η) (fun c => ?_)
    (fun c => ae_of_all _ fun z => gain_abs hη z c) (integrable_const _)
    (ae_of_all _ fun z => by fun_prop)
  exact Continuous.aestronglyMeasurable (by fun_prop)

theorem gain_pos {η : ℝ} (hη : 0 < η) (c : ℝ) : 0 < gain η c := by
  have hc : Continuous fun z : ℝ => max 0 (η - (z - c)^2) := by fun_prop
  have hi : Integrable (fun z : ℝ => max 0 (η - (z - c)^2)) (gaussianReal 0 1) :=
    (integrable_const η).mono' hc.aestronglyMeasurable (ae_of_all _ fun z => gain_abs hη.le z c)
  have h0 : 0 ≤ fun z : ℝ => max 0 (η - (z - c)^2) := fun _ => le_max_left _ _
  rw [gain, integral_pos_iff_support_of_nonneg h0 hi]
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 : volume (Function.support fun z : ℝ => max 0 (η - (z - c)^2)) = 0 :=
    gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  refine (hc.isOpen_support.measure_pos volume ⟨c, ?_⟩).ne' h1
  rw [Function.mem_support, sub_self, zero_pow two_ne_zero, sub_zero, max_eq_right hη.le]
  exact hη.ne'

/-- A bound that needs no condition on c. -/
theorem gain_ge {η T : ℝ} (hη : 0 < η) (hT : 0 < T) :
    ∃ κ > 0, ∀ c, κ * (1 - c^2/T) ≤ gain η c := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -√T) (b := √T)).exists_isMinOn
    ⟨0, by simp⟩ (gain_cont hη.le).continuousOn
  refine ⟨gain η x, gain_pos hη x, fun c => ?_⟩
  by_cases hc : c^2 ≤ T
  · have h1 : gain η x ≤ gain η c := hx (abs_le.1 (Real.abs_le_sqrt hc))
    have h2 : 0 ≤ c^2/T := by positivity
    have := mul_nonneg (gain_nonneg η x) h2
    linarith
  · refine le_trans ?_ (gain_nonneg η c)
    refine mul_nonpos_of_nonneg_of_nonpos (gain_nonneg η x) ?_
    rw [sub_nonpos, one_le_div hT]; exact (not_le.1 hc).le

/-- The gain of a bin, bounded by its cost and by additive terms. -/
theorem gain_bin {δ A T κ : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hT : 0 < T) (hκ : 0 < κ)
    (h : ∀ c, κ * (1 - c^2/T) ≤ gain (δ^3/16) c) (g : ℕ → ℝ) {i j : ℕ} (hij : i < j) :
    κ * (3/(2*A) * ((j:ℝ) - i) - (6/(A*δ)^3 + 2/T) * modelCost 1 1 δ g i j
      - 2/T * ∑ l ∈ Finset.Ico i j, g l ^ 2) ≤ gain (δ^3/16) (center g i j) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ.le) (h _)
  have hn : (1:ℝ) ≤ (j:ℝ) - i := by
    have : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith
  unfold modelCost center
  set S := ∑ l ∈ Finset.Ico i j, g l
  have hg : g i ^ 2 ≤ ∑ l ∈ Finset.Ico i j, g l ^ 2 :=
    Finset.single_le_sum (f := fun l => g l ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.left_mem_Ico.2 hij)
  set Q := ∑ l ∈ Finset.Ico i j, g l ^ 2
  set n : ℝ := (j:ℝ) - i
  have hn0 : 0 < n := by linarith
  -- the length
  have h1 : 3/(2*A) * n - 6/(A*δ)^3 * ((n*δ)^3/12) ≤ 1 := by
    have e : 1 - (3/(2*A) * n - 6/(A*δ)^3 * ((n*δ)^3/12)) =
        (n - A)^2 * (n + 2*A) / (2*A^3) := by field_simp; ring
    have : 0 ≤ (n - A)^2 * (n + 2*A) / (2*A^3) := by positivity
    linarith
  -- the noise
  have h2 : (S/n)^2 ≤ S^2/n := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hn0 (by nlinarith)
  have h3 : (g i - S/n)^2 ≤ 2*Q + 2*(S^2/n) := by nlinarith [sq_nonneg (g i + S/n)]
  have h4 : (g i - S/n)^2/T ≤ 2/T*Q + 2/T*(S^2/n) := by
    refine (div_le_div_of_nonneg_right h3 hT.le).trans_eq ?_
    ring
  have h5 : 0 ≤ 6/(A*δ)^3 * (S^2/n) := by positivity
  have h6 : 0 ≤ 2/T * ((n*δ)^3/12) := by positivity
  simp only [one_pow, one_mul]
  linarith

/-! ### One path -/

/-- Costs of the bins if each may be cut once. -/
def cutCost (δ : ℝ) (g z : ℕ → ℝ) (i j : ℕ) : ℝ :=
  modelCost 1 1 δ g i j - max 0 (δ^3/16 - (z i - center g i j)^2)

theorem opt_cut {δ : ℝ} (hδ : 0 < δ) (g z : ℕ → ℝ) (m : ℕ) :
    opt (modelCost 1 1 (δ/2) (fine (g, z))) (2*m) ≤ opt (cutCost δ g z) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp [opt_zero]
    obtain ⟨i, h1, h2⟩ := opt_eq (cutCost δ g z) h0
    have h3 := opt_le (modelCost 1 1 (δ/2) (fine (g, z))) (show 2*i < 2*m by omega)
    have h4 := opt_le (modelCost 1 1 (δ/2) (fine (g, z))) (show 2*i < 2*i+1 by omega)
    have h5 := opt_le (modelCost 1 1 (δ/2) (fine (g, z))) (show 2*i+1 < 2*m by omega)
    have h6 := split_cost hδ g z h1
    have h7 := ih i h1
    rw [h2, cutCost]
    rcases max_cases 0 (δ^3/16 - (z i - center g i m)^2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · have h8 := fine_cost δ g z h1
      linarith
    · linarith

theorem cutCost_meas (δ : ℝ) (g : ℕ → ℝ) (i j : ℕ) : Measurable fun z => cutCost δ g z i j := by
  unfold cutCost; fun_prop

theorem cut_integrable {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) (i j : ℕ) :
    Integrable (fun z : ℕ → ℝ => max 0 (δ^3/16 - (z i - center g i j)^2)) gaussLaw :=
  (integrable_const (δ^3/16)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun z => gain_abs (by positivity) (z i) _)

theorem cutCost_int {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) (i j : ℕ) :
    Integrable (fun z => cutCost δ g z i j) gaussLaw :=
  (integrable_const _).sub (cut_integrable hδ g i j)

theorem cutCost_mean {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) (i j : ℕ) :
    ∫ z, cutCost δ g z i j ∂gaussLaw = modelCost 1 1 δ g i j - gain (δ^3/16) (center g i j) := by
  have h1 : ∫ z : ℕ → ℝ, max 0 (δ^3/16 - (z i - center g i j)^2) ∂gaussLaw =
      gain (δ^3/16) (center g i j) := by
    have h2 : gaussLaw.map (fun z : ℕ → ℝ => z i) = gaussianReal 0 1 :=
      Measure.infinitePi_map_eval _ i
    rw [gain, ← h2, integral_map (measurable_pi_apply i).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  unfold cutCost
  rw [integral_sub (integrable_const _) (cut_integrable hδ g i j), h1, integral_const,
    probReal_univ, one_smul]

/-- Mean over z for a fixed coarse path g. -/
theorem path_bound {δ A T κ : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hT : 0 < T) (hκ : 0 < κ)
    (h : ∀ c, κ * (1 - c^2/T) ≤ gain (δ^3/16) c) (g : ℕ → ℝ) (m : ℕ) :
    ∫ z, opt (cutCost δ g z) m ∂gaussLaw ≤
      (1 + κ*(6/(A*δ)^3 + 2/T)) * opt (modelCost 1 1 δ g) m +
        (κ*(2/T) * ∑ l ∈ Finset.range m, g l ^ 2 - κ*(3/(2*A)) * m) := by
  refine (integral_opt_le (cutCost_meas δ g) (cutCost_int hδ g) m).trans ?_
  let F (k : ℕ) : ℝ := κ*(2/T) * ∑ l ∈ Finset.range k, g l ^ 2 - κ*(3/(2*A)) * k
  have hq : 0 ≤ 1 + κ*(6/(A*δ)^3 + 2/T) := by positivity
  have h1 : opt (fun i j => ∫ z, cutCost δ g z i j ∂gaussLaw) m ≤
      opt (fun i j => (1 + κ*(6/(A*δ)^3 + 2/T)) * modelCost 1 1 δ g i j + (F j - F i)) m := by
    refine opt_mono fun i j hij _ => ?_
    have h2 := gain_bin hδ hA hT hκ h g hij
    have h3 : ∑ l ∈ Finset.Ico i j, g l ^ 2 =
        ∑ l ∈ Finset.range j, g l ^ 2 - ∑ l ∈ Finset.range i, g l ^ 2 :=
      Finset.sum_Ico_eq_sub _ hij.le
    rw [h3] at h2
    rw [cutCost_mean hδ]
    simp only [F]
    linarith
  refine h1.trans ((opt_additive _ F m).trans_eq ?_)
  rw [opt_smul _ hq]
  simp [F]

/-! ### The mean -/

theorem halved {δ A T κ : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hT : 0 < T) (hκ : 0 < κ)
    (h : ∀ c, κ * (1 - c^2/T) ≤ gain (δ^3/16) c) (m : ℕ) :
    modelRisk 1 1 (δ/2) (2*m) ≤ (1 + κ*(6/(A*δ)^3 + 2/T)) * modelRisk 1 1 δ m +
      (κ*(2/T) * m - κ*(3/(2*A)) * m) := by
  have hsq (l : ℕ) : Integrable (fun g : ℕ → ℝ => g l ^ 2) gaussLaw ∧
      ∫ g : ℕ → ℝ, g l ^ 2 ∂gaussLaw = 1 := by
    have h1 := gaussLaw_sum_sq_integrable {l}
    have h2 := gaussLaw_sum_sq {l}
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one] at h1 h2
    exact ⟨h1, h2⟩
  have hS : Integrable (fun g : ℕ → ℝ => ∑ l ∈ Finset.range m, g l ^ 2) gaussLaw :=
    integrable_finsetSum _ fun l _ => (hsq l).1
  have hSm : ∫ g : ℕ → ℝ, ∑ l ∈ Finset.range m, g l ^ 2 ∂gaussLaw = m := by
    rw [integral_finsetSum _ fun l _ => (hsq l).1]
    simp [(hsq _).2]
  have hO := modelOpt_integrable 1 1 δ m
  let H (p : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ := opt (modelCost 1 1 (δ/2) (fine p)) (2*m)
  have hOf : Integrable (fun g => opt (modelCost 1 1 (δ/2) g) (2*m)) gaussLaw :=
    modelOpt_integrable 1 1 (δ/2) (2*m)
  have hH : Integrable H (gaussLaw.prod gaussLaw) := by
    have h1 := hOf
    rw [← gaussLaw_fine] at h1
    exact h1.comp_measurable fine_measurable
  have e : modelRisk 1 1 (δ/2) (2*m) = ∫ g, ∫ z, H (g, z) ∂gaussLaw ∂gaussLaw := by
    rw [← integral_prod H hH, modelRisk]
    nth_rw 1 [← gaussLaw_fine]
    refine integral_map fine_measurable.aemeasurable ?_
    rw [gaussLaw_fine]; exact hOf.aestronglyMeasurable
  have hR := (hO.const_mul (1 + κ*(6/(A*δ)^3 + 2/T))).add
    ((hS.const_mul (κ*(2/T))).sub (integrable_const (κ*(3/(2*A)) * m)))
  rw [e]
  refine (integral_mono_ae hH.integral_prod_left hR ?_).trans_eq ?_
  · filter_upwards [hH.prod_right_ae] with g hg
    exact (integral_mono hg (opt_integrable (cutCost_meas δ g) (cutCost_int hδ g) m)
      fun z => opt_cut hδ g z m).trans (path_bound hδ hA hT hκ h g m)
  · rw [integral_add' (hO.const_mul _) ((hS.const_mul _).sub (integrable_const _)),
      integral_sub' (hS.const_mul _) (integrable_const _), integral_const_mul, integral_const_mul,
      hSm, integral_const, probReal_univ, one_smul, modelRisk]

/-- **Halving the mesh strictly lowers the cost.** -/
theorem phi_double {r : ℝ} (hr : 0 < r) : phi (2*r) < phi r := by
  obtain ⟨δ, hδr⟩ : ∃ δ, δ = 1/r := ⟨_, rfl⟩
  have hδ : 0 < δ := hδr ▸ one_div_pos.2 hr
  obtain ⟨K, hK⟩ : ∃ K, K = phi r := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ phi_nonneg hr
  obtain ⟨A, hA'⟩ : ∃ A, A = (8*K+1)/δ := ⟨_, rfl⟩
  have hA : 0 < A := hA' ▸ by positivity
  obtain ⟨T, hT'⟩ : ∃ T, T = 4*A*(K*δ+1) := ⟨_, rfl⟩
  have hT : 0 < T := hT' ▸ by positivity
  obtain ⟨κ, hκ, h⟩ := gain_ge (η := δ^3/16) (by positivity) hT
  obtain ⟨q, hq⟩ : ∃ q, q = 6/(A*δ)^3 + 2/T := ⟨_, rfl⟩
  -- the limit of the bound
  have h1 : phi (2*r) ≤ (1 + κ*q) * K + (κ*(2/T) - κ*(3/(2*A)))/δ := by
    have h2 := ((gridC_tendsto 1 zero_le_one hδ).const_mul (1 + κ*q)).add_const
      ((κ*(2/T) - κ*(3/(2*A)))/δ)
    have h3 : gridC 1 1 δ = K := by rw [hK, phi, hδr]
    rw [h3] at h2
    refine ge_of_tendsto h2 ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have h4 := halved hδ hA hT hκ h m
    rw [← hq] at h4
    have e : 1/(2*r) = δ/2 := by rw [hδr]; field_simp
    rw [phi, e]
    refine (gridC_le 1 zero_le_one (half_pos hδ).le (Nat.mul_pos two_pos hm)).trans ?_
    have e2 : ((2*m:ℕ):ℝ) * (δ/2) = m*δ := by push_cast; ring
    rw [e2, div_le_iff₀ (by positivity)]
    refine h4.trans_eq ?_
    field_simp
  -- the choice of A and T
  have h5 : q*K*δ + 2/T < 3/(2*A) := by
    have h6 : 6/(A*δ)^3 * K * δ ≤ 3/(4*A) := by
      have e : A*δ = 8*K+1 := by rw [hA', div_mul_cancel₀ _ hδ.ne']
      have e2 : 6/(A*δ)^3 * K * δ = 6*K/(A*δ)^2 / A := by field_simp
      have e3 : 3/(4*A) = 3/4/A := by field_simp
      rw [e2, e3, e]
      refine div_le_div_of_nonneg_right ?_ hA.le
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h7 : 2/T * (K*δ+1) = 1/(2*A) := by
      have : 0 < K*δ+1 := by positivity
      rw [hT']; field_simp; norm_num
    have h8 : 3/(4*A) + 1/(2*A) < 3/(2*A) := by
      have e : 3/(2*A) - (3/(4*A) + 1/(2*A)) = 1/(4*A) := by field_simp; norm_num
      have : 0 < 1/(4*A) := by positivity
      linarith
    rw [hq]
    linarith
  have h9 : (1 + κ*q) * K + (κ*(2/T) - κ*(3/(2*A)))/δ =
      K + κ/δ * (q*K*δ + 2/T - 3/(2*A)) := by field_simp; ring
  have h10 : κ/δ * (q*K*δ + 2/T - 3/(2*A)) < 0 :=
    mul_neg_of_pos_of_neg (div_pos hκ hδ) (by linarith)
  rw [← hK]; linarith

/-- **No finite number of knots per length is optimal.** -/
theorem sharpC_lt_phi {r : ℝ} (hr : 0 < r) : sharpC < phi r :=
  (sharpC_le_phi (mul_pos two_pos hr)).trans_lt (phi_double hr)

theorem sharpC_lt_gridC {d : ℝ} (hd : 0 < d) : sharpC < gridC 1 1 d := by
  have h := sharpC_lt_phi (one_div_pos.2 hd)
  rwa [phi, one_div_one_div] at h

end OracleCount.GridGeneral
