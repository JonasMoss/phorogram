module

public import JumpRisk.Weights.Prior
public import JumpRisk.Weights.Target

/-! # The models near a good tree

`near` is the set of models with the shape of a given tree T, whose numbers t are within a small
multiple of the noise level of those of the lines `piece`. `near_mass`: its prior probability is at
least exp(-cost). `near_err`: on this set the squared error is at most twice that of the lines, plus
a multiple of (number of pieces)/N, and the densities stay away from zero. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.Weights
set_option linter.unusedSectionVars false

/-- The numbers t close to t₀. -/
def window (η τ t₀ : ℝ) : Set ℝ := {t | |t - t₀| ≤ η * τ ∧ |t| < 1}

theorem window_meas (η τ t₀ : ℝ) : MeasurableSet (window η τ t₀) :=
  (measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub_const _))
    measurable_const).inter (measurableSet_lt continuous_abs.measurable measurable_const)

/-- **The probability of a window.** -/
theorem window_mass {η τ t₀ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (ht : |t₀| ≤ 1) : η / 2 / (2 + |t₀| / τ) ^ 3 ≤ (tLaw τ).real (window η τ t₀) := by
  set y := |t₀| / τ with hy
  have hy0 : 0 ≤ y := by positivity
  have hητ : η * τ ≤ τ := mul_le_of_le_one_left hτ.le hη1
  have hητ0 : 0 < η * τ := by positivity
  -- half of the window, on the side of zero
  obtain ⟨b, hb⟩ : ∃ b, ∀ t ∈ Ioo b (b + η*τ), t ∈ window η τ t₀ ∧ |t| ≤ |t₀| + τ := by
    have h1 := abs_le.1 ht
    rcases le_total 0 t₀ with p | p
    · refine ⟨t₀ - η*τ, fun t h => ⟨⟨abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩,
        abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩⟩, abs_le.2 ⟨?_, ?_⟩⟩⟩ <;>
        rw [abs_of_nonneg p] <;> linarith [h.1, h.2]
    · refine ⟨t₀, fun t h => ⟨⟨abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩,
        abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩⟩, abs_le.2 ⟨?_, ?_⟩⟩⟩ <;>
        rw [abs_of_nonpos p] <;> linarith [h.1, h.2]
  have hlow : ∀ t ∈ Ioo b (b + η*τ), 1 / (τ * (2 + y) ^ 3) ≤ bump τ t := fun t h => by
    have h2 := (hb t h).2
    have h3 : 0 < 1 + |t| / τ := by positivity
    have h4 : 0 ≤ Real.log (1 + |t| / τ) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have h5 := Real.log_le_sub_one_of_pos h3
    have h6 : |t| / τ ≤ y + 1 := by
      rw [div_le_iff₀ hτ, add_mul, hy, div_mul_cancel₀ _ hτ.ne', one_mul]; exact h2
    have h7 : τ + |t| ≤ τ * (2 + y) := by
      have : |t| = τ * (|t| / τ) := by field_simp
      nlinarith
    rw [bump]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (τ + |t|) * (1 + Real.log (1 + |t| / τ)) ^ 2 ≤ τ * (2 + y) * (2 + y) ^ 2 :=
          mul_le_mul h7 (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity)
            (by positivity)
      _ = _ := by ring
  have hraw : ENNReal.ofReal (η / (2 + y) ^ 3) ≤ raw τ (window η τ t₀) := by
    have hsub : Ioo b (b + η*τ) ⊆ window η τ t₀ := fun t h => (hb t h).1
    refine le_trans ?_ (measure_mono hsub)
    have hI : Ioo b (b + η*τ) ⊆ Icc (-1) 1 := fun t h => by
      have := abs_lt.1 (hsub h).2; exact ⟨this.1.le, this.2.le⟩
    rw [raw, withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 hI]
    calc ENNReal.ofReal (η / (2 + y) ^ 3) =
          ∫⁻ _ in Ioo b (b + η*τ), ENNReal.ofReal (1 / (τ * (2 + y) ^ 3)) := by
            rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp; ring
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun t h => ENNReal.ofReal_le_ofReal (hlow t h)
  have := tLaw_prob hτ
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), tLaw,
    smul_apply, smul_eq_mul, div_right_comm, ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
  exact mul_le_mul (ENNReal.inv_le_inv.2 (raw_bounds hτ).2) hraw zero_le zero_le

/-- **The models near a tree.** -/
def near (N η : ℝ) (h : ℝ → ℝ) : (d : ℕ) → Tree → ℝ → ℝ → Set (Conf d)
  | 0, _, _, _ => ∅
  | _+1, .leaf, a, w => ({Kind.line} ×ˢ window η (noise N w) (tLeaf h a w)) ×ˢ univ
  | d+1, .node l r, a, w => ({Kind.split} ×ˢ window η (noise N w) (tNode h a w)) ×ˢ
      (near N η h d l a (w/2) ×ˢ near N η h d r (a + w/2) (w/2))

/-- A bound for minus the logarithm of the prior probability of `near`. -/
def cost (N K : ℝ) (h : ℝ → ℝ) : Tree → ℝ → ℝ → ℝ
  | .leaf, a, w => K + 3 * Real.log (1 + |tLeaf h a w| / noise N w)
  | .node l r, a, w => K + 3 * Real.log (1 + |tNode h a w| / noise N w) +
      (cost N K h l a (w/2) + cost N K h r (a + w/2) (w/2))

variable {h U : ℝ → ℝ} {c M a w η N : ℝ}

theorem near_meas : ∀ (d : ℕ) (T : Tree) (a w : ℝ), MeasurableSet (near N η h d T a w)
  | 0, _, _, _ => MeasurableSet.empty
  | _+1, .leaf, _, _ => ((measurableSet_singleton _).prod (window_meas _ _ _)).prod .univ
  | d+1, .node l r, a, w => ((measurableSet_singleton _).prod (window_meas _ _ _)).prod
      ((near_meas d l a (w/2)).prod (near_meas d r (a + w/2) (w/2)))

theorem kind_ge (k : Kind) : 1/4 ≤ kindLaw.real {k} := by
  have h1 : (4:ℝ≥0∞)⁻¹ ≤ kindLaw {k} := by
    cases k
    · simp [kindLaw, add_apply, smul_apply]
      norm_num
    · simp [kindLaw, add_apply, smul_apply]
    · simp [kindLaw, add_apply, smul_apply]
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
  rw [measureReal_def]
  refine le_trans (le_of_eq ?_) h2
  simp

theorem noise_le (hN : 0 ≤ N) (hw : 0 ≤ w) : noise N w ≤ 1 := by
  rw [noise, div_le_one (by positivity)]
  exact Real.one_le_sqrt.2 (le_add_of_nonneg_left (by positivity))

/-- One node. -/
theorem node_mass (k : Kind) {τ t₀ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (ht : |t₀| ≤ 1) : Real.exp (-(Real.log (64 / η) + 3 * Real.log (1 + |t₀| / τ))) ≤
      (kindLaw.prod (tLaw τ)).real ({k} ×ˢ window η τ t₀) := by
  have := tLaw_prob hτ
  rw [measureReal_prod_prod]
  have hy : 0 ≤ |t₀| / τ := by positivity
  set y := |t₀| / τ
  have e : Real.exp (-(Real.log (64 / η) + 3 * Real.log (1 + y))) = η / 64 / (1 + y) ^ 3 := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity),
      show 3 * Real.log (1 + y) = ((3:ℕ):ℝ) * Real.log (1 + y) by norm_num, Real.exp_neg,
      Real.exp_natCast_mul, Real.exp_log (by positivity)]
    field_simp
  rw [e]
  refine le_trans ?_ (mul_le_mul (kind_ge k) (window_mass hη hη1 hτ hτ1 ht) (by positivity)
    measureReal_nonneg)
  have h1 : (2 + y) ^ 3 ≤ (2 * (1 + y)) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  calc η / 64 / (1 + y) ^ 3 = 1/4 * (η / 2 / (2 * (1 + y)) ^ 3) := by field_simp; norm_num
    _ ≤ _ := by gcongr

theorem Shape.le (s : Shape h U c M) : c ≤ M :=
  (s.low 1 (by simp)).trans (s.up 1 (by simp))

theorem Shape.node_share (s : Shape h U c M) (ha : 0 ≤ a) (hw : 0 < w) (h1 : a + w ≤ 1) :
    c / M ≤ 1 + tNode h a w ∧ c / M ≤ 1 - tNode h a w := by
  have hm := s.mean_mem ha hw h1
  have hm0 := s.mean_pos ha hw h1
  have m1 := s.mean_mem ha (half_pos hw) (by linarith)
  have m2 := s.mean_mem (by linarith : 0 ≤ a + w/2) (half_pos hw) (by linarith)
  obtain ⟨e1, e2⟩ := s.tNode_share ha hw h1
  have hc := s.c0
  have hM : 0 < M := hc.trans_le s.le
  constructor
  · rw [div_le_iff₀ hM]
    have h2 : 0 ≤ 1 + tNode h a w := by
      by_contra h3; nlinarith [mul_neg_of_pos_of_neg hm0 (not_le.1 h3)]
    nlinarith [mul_le_mul_of_nonneg_right hm.2 h2]
  · rw [div_le_iff₀ hM]
    have h2 : 0 ≤ 1 - tNode h a w := by
      by_contra h3; nlinarith [mul_neg_of_pos_of_neg hm0 (not_le.1 h3)]
    nlinarith [mul_le_mul_of_nonneg_right hm.2 h2]

/-- **The prior probability of the models near a tree.** -/
theorem near_mass (s : Shape h U c M) (hN : 0 ≤ N) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ (d : ℕ) (T : Tree) (a w : ℝ), 0 ≤ a → 0 < w → a + w ≤ 1 → Fits d T →
    Real.exp (-cost N (Real.log (64 / η)) h T a w) ≤ (prior N d w).real (near N η h d T a w)
  | d+1, .leaf, a, w, ha, hw, h1, _ => by
      have p1 := tLaw_prob (noise_pos hN hw.le)
      have p2 := prior_prob hN d (half_pos hw).le
      have e : (prior N (d+1) w).real (near N η h (d+1) .leaf a w) =
          (kindLaw.prod (tLaw (noise N w))).real
            ({Kind.line} ×ˢ window η (noise N w) (tLeaf h a w)) *
          ((prior N d (w/2)).prod (prior N d (w/2))).real univ := measureReal_prod_prod _ _
      rw [e, probReal_univ, mul_one]
      exact node_mass _ hη hη1 (noise_pos hN hw.le) (noise_le hN hw.le)
        ((tLeaf_abs h a w).trans (by norm_num))
  | d+1, .node l r, a, w, ha, hw, h1, hf => by
      have p1 := tLaw_prob (noise_pos hN hw.le)
      have p2 := prior_prob hN d (half_pos hw).le
      have e : (prior N (d+1) w).real (near N η h (d+1) (.node l r) a w) =
          (kindLaw.prod (tLaw (noise N w))).real
            ({Kind.split} ×ˢ window η (noise N w) (tNode h a w)) *
          ((prior N d (w/2)).prod (prior N d (w/2))).real
            (near N η h d l a (w/2) ×ˢ near N η h d r (a + w/2) (w/2)) := measureReal_prod_prod _ _
      have hs := s.node_share ha hw h1
      have hcM : 0 < c / M := div_pos s.c0 (s.c0.trans_le s.le)
      have e2 := measureReal_prod_prod (μ := prior N d (w/2)) (ν := prior N d (w/2))
        (near N η h d l a (w/2)) (near N η h d r (a + w/2) (w/2))
      have e3 : ∀ x y z : ℝ, Real.exp (-(x + (y + z))) =
          Real.exp (-x) * (Real.exp (-y) * Real.exp (-z)) := fun x y z => by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [e, e2, cost, e3]
      exact mul_le_mul (node_mass _ hη hη1 (noise_pos hN hw.le) (noise_le hN hw.le)
          (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩))
        (mul_le_mul (near_mass s hN hη hη1 d l a (w/2) ha (half_pos hw) (by linarith) hf.1)
          (near_mass s hN hη hη1 d r (a + w/2) (w/2) (by linarith) (half_pos hw) (by linarith) hf.2)
          (Real.exp_pos _).le measureReal_nonneg)
        (by positivity) measureReal_nonneg

end OracleCount.JumpRisk.Weights
