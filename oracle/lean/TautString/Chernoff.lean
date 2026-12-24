module

public import TautString.Sides
public import TautString.Moment
public import Mathlib.Analysis.PSeries

/-! # The constant and Chernoff's distribution

Let W be a two-sided Brownian motion and V(t) = W(t) - t².

* `argmax_unique`: almost surely V has exactly one maximum point.
* `argmax_law`: every choice Z of a maximum point has P(Z > u) = `upProb u`.
* `chernoff_constant`: `tautG` = 4^{2/3} Var Z.

Mathlib defines Brownian motion but does not construct it here, so the two Brownian motions are
hypotheses. The constant `tautG` itself does not depend on them. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open SharpRisk MeshExcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : ℝ → Ω → ℝ} {F : ℝ → ℝ} {Z : Ω → ℝ} {K : ℕ} {u : ℝ}

/-! ### Existence and uniqueness of the maximum point -/

/-- A continuous function that does not reach new heights on [N, 2N] and [-2N, -N] for large N has
a maximum. -/
theorem max_exists (hF : Continuous F) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (h : ∀ N ≥ N₀, ¬ RightUp F N N 0 ∧ ¬ LeftUp F (-N) N 0) : ∃ z, ∀ t, F t ≤ F z := by
  obtain ⟨z, -, hz⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (-(N₀:ℝ)) N₀)
    ⟨0, by simp⟩ hF.continuousOn
  have key : ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc (-(N:ℝ)) N, F t ≤ F z := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact fun t ht => hz ht
    | succ N hN ih =>
      intro t ht
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN₀.trans_le hN
      push_cast at ht
      obtain ⟨h1, h2⟩ := h N hN
      simp only [RightUp, LeftUp, zero_mul, sub_zero, not_exists, not_and, not_forall, not_lt]
        at h1 h2
      rcases lt_or_ge (N:ℝ) t with h3 | h3
      · obtain ⟨y, hy, h4⟩ := h1 t ⟨h3, by linarith [ht.2]⟩
        exact h4.trans (ih y ⟨by linarith [hy.1], hy.2⟩)
      rcases lt_or_ge t (-(N:ℝ)) with h5 | h5
      · obtain ⟨y, hy, h4⟩ := h2 t ⟨by linarith [ht.1], h5⟩
        exact h4.trans (ih y ⟨hy.1, by linarith [hy.2]⟩)
      · exact ih t ⟨h5, h3⟩
  refine ⟨z, fun t => ?_⟩
  obtain ⟨N, h1, h2⟩ := ((eventually_ge_atTop N₀).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop |t|)).exists
  exact key N h1 t (abs_le.mp h2)

theorem win_decay {N : ℕ} (hN : 0 < N) : winProb N N ≤ 3*(tailC/(N:ℝ)^5) := by
  refine le_of_tendsto (win_tendsto hN _) ?_
  filter_upwards [eventually_gt_atTop 0] with l hl using cross_decay hN le_rfl le_rfl hl

/-- The maximum of V is not far out. -/
theorem sides_far (hV : Peak V P) : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
    ¬ RightUp (V · ω) N N 0 ∧ ¬ LeftUp (V · ω) (-N) N 0 := by
  have hs : Summable fun N : ℕ => 3*(tailC/((N+1:ℕ):ℝ)^5) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 5))
    simpa only [div_eq_mul_inv] using (h.mul_left tailC).mul_left 3
  have b1 (N : ℕ) : P {ω | RightUp (V · ω) (N+1:ℕ) (N+1:ℕ) 0} ≤
      ENNReal.ofReal (3*(tailC/((N+1:ℕ):ℝ)^5)) := by
    rw [← ofReal_measureReal]
    have h4 : {ω | RightUp (V · ω) (N+1:ℕ) (N+1:ℕ) 0} ⊆ {ω | ¬ LeftUp (V · ω) (N+1:ℕ) (N+1:ℕ) 0} :=
      fun ω h1 h2 => right_or_left ⟨h1, h2⟩
    exact ENNReal.ofReal_le_ofReal ((measureReal_mono h4).trans
      ((side_prob hV N.succ_pos _).2.trans (win_decay N.succ_pos)))
  have b2 (N : ℕ) : P {ω | LeftUp (V · ω) (-(N+1:ℕ)) (N+1:ℕ) 0} ≤
      ENNReal.ofReal (3*(tailC/((N+1:ℕ):ℝ)^5)) := by
    rw [← ofReal_measureReal]
    have h3 := win_neg N.succ_pos ((N+1:ℕ):ℝ)
    have h4 : {ω | LeftUp (V · ω) (-(N+1:ℕ)) (N+1:ℕ) 0} ⊆
      {ω | ¬ RightUp (V · ω) (-(N+1:ℕ)) (N+1:ℕ) 0} := fun ω h1 h2 => right_or_left ⟨h2, h1⟩
    refine ENNReal.ofReal_le_ofReal ((measureReal_mono h4).trans
      ((side_prob hV N.succ_pos _).1.trans ?_))
    have h5 := win_decay N.succ_pos
    simp only [Nat.succ_eq_add_one] at h3 h5 ⊢
    linarith
  have c1 := ae_eventually_notMem (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
    (tsum_le_tsum b1))
  have c2 := ae_eventually_notMem (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
    (tsum_le_tsum b2))
  filter_upwards [c1, c2] with ω h1 h2
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  exact h1.and h2

/-- A maximum point of F is on the side that wins. -/
theorem max_side {z : ℝ} (hz : ∀ t, F t ≤ F z) :
    (RightUp F u K 0 → z ∉ Icc (u-K) u) ∧ (LeftUp F u K 0 → z ∉ Icc u (u+K)) := by
  simp only [RightUp, LeftUp, zero_mul, sub_zero]
  exact ⟨fun ⟨t, _, h⟩ h1 => (hz t).not_gt (h z h1), fun ⟨t, _, h⟩ h1 => (hz t).not_gt (h z h1)⟩

/-- **V has exactly one maximum point**, almost surely. -/
theorem peak_unique (hV : Peak V P) : ∀ᵐ ω ∂P, ∃! z, ∀ t, V t ω ≤ V z ω := by
  have h : ∀ᵐ ω ∂P, ∀ (r : ℚ) (K : ℕ),
      RightUp (V · ω) r (K+1:ℕ) 0 ∨ LeftUp (V · ω) r (K+1:ℕ) 0 :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun K => side_ae hV K.succ_pos r
  filter_upwards [hV.cont, sides_far hV, h] with ω h1 h2 h3
  obtain ⟨N₀, h4⟩ := eventually_atTop.mp h2
  obtain ⟨z, hz⟩ := max_exists h1 (N₀ := N₀+1) N₀.succ_pos fun N hN => h4 N (by omega)
  have key {a b : ℝ} (hab : a < b) (ha : ∀ t, V t ω ≤ V a ω) (hb : ∀ t, V t ω ≤ V b ω) : False := by
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hab
    obtain ⟨K, hK⟩ := exists_nat_ge (b - a)
    have hK' : b - a ≤ (K+1:ℕ) := by push_cast; linarith
    rcases h3 r K with h5 | h5
    · exact (max_side (F := (V · ω)) ha).1 h5 ⟨by linarith, hr1.le⟩
    · exact (max_side (F := (V · ω)) hb).2 h5 ⟨hr2.le, by linarith⟩
  refine ⟨z, hz, fun y hy => ?_⟩
  rcases lt_trichotomy y z with h5 | h5 | h5
  · exact (key h5 hy hz).elim
  · exact h5
  · exact (key h5 hz hy).elim

/-! ### The law of the maximum point -/

/-- **The law of the maximum point.** -/
theorem peak_law (hV : Peak V P) (hZ : ∀ᵐ ω ∂P, ∀ t, V t ω ≤ V (Z ω) ω) :
    AEMeasurable Z P ∧ ∀ u, P.real {ω | u < Z ω} = upProb u ∧
      P.real {ω | Z ω < u} = 1 - upProb u := by
  have far (u z : ℝ) : ∀ᶠ K : ℕ in atTop, |z - u| ≤ K :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have a1 (u : ℝ) : P.real {ω | u < Z ω} ≤ upProb u := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine ENNReal.toReal_le_of_le_ofReal (by linarith [(upProb_mem u).1])
      ((measure_mono_ae ?_).trans (measure_eventually_le
        (B := fun K : ℕ => {ω | ¬ LeftUp (V · ω) u K 0}) ?_))
    · filter_upwards [hZ] with ω h1 h2
      filter_upwards [far u (Z ω)] with K h3 h4
      exact (max_side (F := (V · ω)) h1).2 h4 ⟨le_of_lt h2, by linarith [(abs_le.mp h3).2]⟩
    · filter_upwards [eventually_gt_atTop 0, Metric.tendsto_nhds.mp (up_tendsto u) ε hε] with K hK h1
      rw [Real.dist_eq, abs_lt] at h1
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal ((side_prob hV hK u).2.trans (by linarith [h1.2]))
  have a2 (u : ℝ) : P.real {ω | Z ω < u} ≤ 1 - upProb u := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine ENNReal.toReal_le_of_le_ofReal (by linarith [(upProb_mem u).2])
      ((measure_mono_ae ?_).trans (measure_eventually_le
        (B := fun K : ℕ => {ω | ¬ RightUp (V · ω) u K 0}) ?_))
    · filter_upwards [hZ] with ω h1 h2
      filter_upwards [far u (Z ω)] with K h3 h4
      exact (max_side (F := (V · ω)) h1).1 h4 ⟨by linarith [(abs_le.mp h3).1], le_of_lt h2⟩
    · filter_upwards [eventually_gt_atTop 0, Metric.tendsto_nhds.mp (up_tendsto u) ε hε] with K hK h1
      rw [Real.dist_eq, abs_lt] at h1
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal ((side_prob hV hK u).1.trans (by linarith [h1.1]))
  have a3 (u : ℝ) : ∀ᵐ ω ∂P, Z ω ≠ u := by
    filter_upwards [hZ, side_ae hV one_pos u] with ω h1 h2 h3
    rcases h2 with h2 | h2
    · exact (max_side (F := (V · ω)) h1).1 h2 (by rw [h3]; simp)
    · exact (max_side (F := (V · ω)) h1).2 h2 (by rw [h3]; simp)
  have a4 (u : ℝ) : P.real {ω | u < Z ω}ᶜ ≤ 1 - upProb u := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (a2 u)
    filter_upwards [a3 u] with ω h1 h2
    exact lt_of_le_of_ne (not_lt.mp h2) h1
  have hn (u : ℝ) : NullMeasurableSet {ω | u < Z ω} P := by
    have h1 := cover_null (P := P) (union_compl_self {ω | u < Z ω}) (by linarith [a1 u, a4 u])
    refine (measurableSet_toMeasurable P {ω | u < Z ω}).nullMeasurableSet.congr ?_
    refine ae_eq_set.mpr ⟨measure_mono_null (fun ω hω => ?_) h1, ?_⟩
    · exact ⟨hω.1, subset_toMeasurable P _ hω.2⟩
    · rw [sdiff_eq_empty.mpr (subset_toMeasurable P _), measure_empty]
  have hm : AEMeasurable Z P := NullMeasurable.aemeasurable
    (@measurable_of_Ioi ℝ (NullMeasurableSpace Ω P) _ _ _ _ _ _ _ Z hn)
  refine ⟨hm, fun u => ?_⟩
  have h1 : P.real {ω | u < Z ω} + P.real {ω | u < Z ω}ᶜ = 1 := by
    rw [measureReal_compl₀ (hn u), probReal_univ]; ring
  have h2 : P.real {ω | u < Z ω}ᶜ ≤ P.real {ω | Z ω < u} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [a3 u] with ω h1 h2
    exact lt_of_le_of_ne (not_lt.mp h2) h1
  constructor
  · exact le_antisymm (a1 u) (by linarith [a4 u])
  · exact le_antisymm (a2 u) (by linarith [a1 u])

/-- **The variance of the maximum point.** -/
theorem peak_variance (hV : Peak V P) (hZ : ∀ᵐ ω ∂P, ∀ t, V t ω ≤ V (Z ω) ω) :
    MemLp Z 2 P ∧ ∫ ω, Z ω ∂P = 0 ∧ Var[Z; P] = ∫ u in Ioi (0:ℝ), 4*u*upProb u := by
  obtain ⟨hm, hlaw⟩ := peak_law hV hZ
  have h0 : 0 ≤ ∫ u in Ioi (0:ℝ), 4*u*upProb u := setIntegral_nonneg measurableSet_Ioi
    fun u hu => mul_nonneg (by linarith [mem_Ioi.mp hu]) (upProb_mem u).1
  have h1 : ∫⁻ ω, ENNReal.ofReal (Z ω^2) ∂P =
      ENNReal.ofReal (∫ u in Ioi (0:ℝ), 4*u*upProb u) := by
    rw [sq_layer hm, ← up_moment]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu : 0 < u := hu
    have e : {ω | u < |Z ω|} = {ω | u < Z ω} ∪ {ω | Z ω < -u} := by
      ext ω; simp only [mem_ofPred_eq, mem_union, lt_abs, lt_neg]
    rw [e, measureReal_union₀ (nullMeasurableSet_lt hm aemeasurable_const), (hlaw u).1,
      (hlaw (-u)).2, upProb_neg]
    · congr 2; ring
    · refine Disjoint.aedisjoint (disjoint_left.mpr fun ω h5 h6 => ?_)
      have h5 : u < Z ω := h5
      have h6 : Z ω < -u := h6
      linarith
  have h2 : Integrable (fun ω => Z ω^2) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mp (h1 ▸ ENNReal.ofReal_ne_top)
  have hm' : AEMeasurable (fun ω => -Z ω) P := hm.neg
  have h3 : P.map Z = P.map fun ω => -Z ω := by
    refine Measure.ext_of_Iic _ _ fun u => ?_
    rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hm' measurableSet_Iic]
    have compl {A : Set Ω} (hA : NullMeasurableSet A P) : P Aᶜ = ENNReal.ofReal (1 - P.real A) := by
      rw [← probReal_compl_eq_one_sub₀ hA, ofReal_measureReal]
    have e1 : Z ⁻¹' Iic u = {ω | u < Z ω}ᶜ := by ext ω; simp
    have e2 : (fun ω => -Z ω) ⁻¹' Iic u = {ω | Z ω < -u}ᶜ := by ext ω; simp [neg_le]
    rw [e1, e2, compl (nullMeasurableSet_lt aemeasurable_const hm),
      compl (nullMeasurableSet_lt hm aemeasurable_const), (hlaw u).1, (hlaw (-u)).2, upProb_neg]
    congr 1; ring
  have h4 : ∫ ω, Z ω ∂P = 0 := by
    have a := integral_map hm (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    have b := integral_map hm' (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    have c : ∫ ω, Z ω ∂P = ∫ ω, -Z ω ∂P := a.symm.trans ((congrArg (fun μ => ∫ x, x ∂μ) h3).trans b)
    rw [integral_neg] at c
    linarith
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr h2, h4, ?_⟩
  rw [variance_of_integral_eq_zero hm h4, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => sq_nonneg _) h2.aestronglyMeasurable, h1, ENNReal.toReal_ofReal h0]

/-! ### Brownian motion -/

section
variable {W₁ W₂ : ℝ≥0 → Ω → ℝ} (h₁ : IsBrownianReal W₁ P) (h₂ : IsBrownianReal W₂ P)
  (hi : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) P)
include h₁ h₂ hi

/-- **W(t) - t² has exactly one maximum point**, almost surely. -/
theorem argmax_unique :
    ∀ᵐ ω ∂P, ∃! z, ∀ t, twoSided W₁ W₂ t ω - t^2 ≤ twoSided W₁ W₂ z ω - z^2 :=
  peak_unique (twoSided_peak h₁ h₂ hi)

/-- The function `upProb` is the tail of the law of the maximum point. -/
theorem argmax_law
    (hZ : ∀ᵐ ω ∂P, ∀ t, twoSided W₁ W₂ t ω - t^2 ≤ twoSided W₁ W₂ (Z ω) ω - (Z ω)^2) :
    AEMeasurable Z P ∧ ∀ u, P.real {ω | u < Z ω} = upProb u ∧
      P.real {ω | Z ω < u} = 1 - upProb u :=
  peak_law (twoSided_peak h₁ h₂ hi) hZ

/-- **The constant is 4^{2/3} Var argmax(W(t) - t²).** -/
theorem chernoff_constant
    (hZ : ∀ᵐ ω ∂P, ∀ t, twoSided W₁ W₂ t ω - t^2 ≤ twoSided W₁ W₂ (Z ω) ω - (Z ω)^2) :
    MemLp Z 2 P ∧ tautG = 4^(2/3:ℝ) * Var[Z; P] := by
  obtain ⟨h1, -, h2⟩ := peak_variance (twoSided_peak h₁ h₂ hi) hZ
  exact ⟨h1, by rw [h2, tautG]⟩

end

end OracleCount.TautString
