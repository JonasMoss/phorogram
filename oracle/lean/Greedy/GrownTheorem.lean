import Greedy.GrownLower

/-!
# Theorem 2, part 2, and the first row of Theorem 3

oracle/entries/fitted-trees.md. For a positive, nonconstant C^1 density, CART with a floor of size h
has expected loss of order h^2 if h is at least of order n^(-1/3). `floor_order` is for cuts at
midpoints, with a least width and a least count. `real_order` is for cuts at every real number.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {f : ℝ → ℝ}

/-- A positive density on [0,1] with a continuous derivative, one-sided at the ends. -/
structure SmoothDensity (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 f (Icc 0 1)
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x
  mass : ∫ x in (0:ℝ)..1, f x = 1

theorem SmoothDensity.h1 (h : SmoothDensity f) : H1Density f := by
  obtain ⟨K, hK⟩ := h.smooth.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  refine ⟨?_, ?_, fun x hx => (h.pos x hx).le, h.mass⟩
  · rw [← uIcc_of_le zero_le_one] at hK
    exact hK.absolutelyContinuousOnInterval
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine Measure.integrableOn_of_bounded (M := (K:ℝ)^2) (by simp)
      ((measurable_deriv f).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) hK
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2

theorem SmoothDensity.lower (h : SmoothDensity f) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ Icc (0:ℝ) 1, κ ≤ f x := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    h.smooth.continuousOn
  exact ⟨f x, h.pos x hx, fun y hy => hmin hy⟩

/-- A nonconstant C^1 function has a slope bounded away from zero on some interval. -/
theorem exists_slopeOn (h : ContDiffOn ℝ 1 f (Icc 0 1)) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0) :
    ∃ u v κ, SlopeOn f u v κ := by
  have hd : DifferentiableOn ℝ f (Icc 0 1) := h.differentiableOn one_ne_zero
  have hc : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    h.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hda : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (derivWithin f (Icc 0 1) x) x := fun x hx =>
    (hd x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Ioo (0:ℝ) 1, derivWithin f (Icc 0 1) z ≠ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨x, hx, hfx⟩ := hne
    have hx0 : 0 < x := hx.1.lt_of_ne fun h => hfx (by rw [← h])
    obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_slope f (derivWithin f (Icc 0 1)) hx0
      (h.continuousOn.mono (Icc_subset_Icc le_rfl hx.2))
      fun y hy => hda y ⟨hy.1, hy.2.trans_le hx.2⟩
    rw [hn y ⟨hy.1, hy.2.trans_le hx.2⟩, eq_comm, div_eq_zero_iff] at e
    rcases e with e | e
    · exact hfx (by linarith)
    · linarith
  set d := derivWithin f (Icc 0 1)
  have hcz : ContinuousAt d z := (hc z (Ioo_subset_Icc_self hz)).continuousAt (Icc_mem_nhds hz.1 hz.2)
  have hd0 : 0 < |d z| := abs_pos.mpr hz0
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hcz (|d z|/2) (by positivity)
  let m := min (ρ/2) (min (z/2) ((1-z)/2))
  have hm : 0 < m := by
    have := hz.1; have := hz.2
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have m1 : m ≤ ρ/2 := min_le_left _ _
  have m2 : m ≤ z/2 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : m ≤ (1-z)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have near : ∀ x ∈ Icc (z-m) (z+m), |d x - d z| < |d z|/2 := fun x hx => by
    have := hball (x := x) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    rwa [Real.dist_eq] at this
  have mvt : ∀ x y, z-m ≤ x → x < y → y ≤ z+m → ∃ w ∈ Icc (z-m) (z+m), f y - f x = d w*(y-x) := by
    intro x y hx hxy hy
    obtain ⟨w, hw, e⟩ := exists_hasDerivAt_eq_slope f d hxy
      (h.continuousOn.mono (Icc_subset_Icc (by linarith [hz.1]) (by linarith [hz.2])))
      fun w hw => hda w ⟨by linarith [hz.1, hw.1], by linarith [hz.2, hw.2]⟩
    refine ⟨w, ⟨by linarith [hw.1], by linarith [hw.2]⟩, ?_⟩
    rw [e, div_mul_cancel₀ _ (sub_pos.mpr hxy).ne']
  refine ⟨z-m, z+m, |d z|/2, by linarith [hz.1], by linarith, by linarith [hz.2], by positivity, ?_⟩
  rcases lt_or_gt_of_ne hz0 with hneg | hpos
  · right
    intro x y hx hxy hy
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨w, hw, e⟩ := mvt x y hx hlt hy
    have h1 := abs_lt.mp (near w hw)
    rw [abs_of_neg hneg] at h1 ⊢
    nlinarith [h1.2, sub_pos.mpr hlt]
  · left
    intro x y hx hxy hy
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨w, hw, e⟩ := mvt x y hx hlt hy
    have h1 := abs_lt.mp (near w hw)
    rw [abs_of_pos hpos] at h1 ⊢
    nlinarith [h1.1, sub_pos.mpr hlt]

/-- Upper and lower bounds of order R for the expected loss of all trees with property Q at once. -/
def RiskOrder (f : ℝ → ℝ) (n : ℕ) (K₁ K₂ R : ℝ)
    (Q : ∀ X : List ℝ, Cut X → Tree X → Cut X → Prop) : Prop :=
  RiskGe f n (K₁ * R) Q ∧ RiskLe f n (K₂ * R) Q

/-- **Theorem 2, part 2.** Let f be a positive, nonconstant C^1 density on [0,1]. Allow cuts at
midpoints of consecutive observations that leave width at least w and at least k observations on both
sides, and put h = max(w, k/n). If h stays above c n^(-1/3), the full CART tree, its best pruning and
its price pruning at any fixed lam all have expected loss of order h^2, for both scores and however
ties are broken. -/
theorem floor_order (hf : SmoothDensity f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0) {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 ≤ lam) : ∃ (K₁ K₂ : ℝ) (N : ℕ), 0 < K₁ ∧ 0 ≤ K₂ ∧ ∀ n : ℕ, N ≤ n →
      ∀ (w : ℝ) (k : ℕ), c * (n:ℝ)^(-(1/3):ℝ) ≤ max w (k/n) → max w (k/n) ≤ 1 →
        RiskOrder f n K₁ K₂ (max w (k/n) ^ 2) fun _ => CartFit f lam (floorRule w k) := by
  obtain ⟨κ, hκ0, hκ⟩ := hf.lower
  obtain ⟨u, v, σ, hs⟩ := exists_slopeOn hf.smooth hne
  obtain ⟨K₂, N₂, hK₂, H₂⟩ := floor_rate hf.h1 hκ0 hκ hc hlam
  have hE : 0 ≤ ∫ x in (0:ℝ)..1, ((Ioc (0:ℝ) 1).indicator (deriv f)) x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set S := 2 + ∫ x in (0:ℝ)..1, ((Ioc (0:ℝ) 1).indicator (deriv f)) x ^ 2
  have hS : 0 < S := by positivity
  obtain ⟨K₁, N₁, hK₁, H₁⟩ := rule_lower hf.h1 hs hc (show 0 < 1/(2*S) by positivity)
    (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨K₁, K₂, max 1 (max N₁ N₂), hK₁, hK₂, fun n hn w k hch h1 => ⟨?_, ?_⟩⟩
  · simp only [max_le_iff] at hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn.1
    have ht0 : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
    have hh : 0 < max w ((k:ℝ)/n) := lt_of_lt_of_le (by positivity) hch
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_iff₀ ht0] at hch
    obtain ⟨B, b1, b2, b3⟩ := H₁ n hn.2.1 _ hch (fun _ => floorRule w k) (fun _ _ _ _ h => h.1) (by
      intro X l r G hX hR hG hg
      refine ((bins_in_unit (fun _ _ _ h => h.1) hR hG).and (hG.leaves
        (S := fun l r => w ≤ r.x - l.x ∧ l.k + k ≤ r.k)
        (fun l c r h _ => ⟨⟨h.2.2.1.1, h.2.2.2.1⟩, h.2.2.1.2, h.2.2.2.2⟩) ⟨?_, ?_⟩)).mono
        fun l r h => ?_
      · rw [hR.left, hR.right, sub_zero]; exact (le_max_left _ _).trans h1
      · have := (le_max_right _ _).trans h1
        rw [div_le_one hn0] at this
        rw [hR.none, hR.all, hX, zero_add]; exact_mod_cast this
      · obtain ⟨⟨h2, h3, h4⟩, h5, h6⟩ := h
        rcases max_choice w ((k:ℝ)/n) with e | e
        · rw [e] at hh ⊢
          refine le_trans (mul_le_of_le_one_left hh.le ?_) h5
          rw [div_le_one (by positivity)]; linarith
        · refine width_of_mass hf.h1.dens hh le_rfl hg h2 h3.le h4 ?_
          rw [e, mass, hX]
          refine div_le_div_of_nonneg_right ?_ hn0.le
          have : (l.k:ℝ) + k ≤ r.k := by exact_mod_cast h6
          linarith)
    exact ⟨B, b1, b2, b3.mono fun Y h l r T hR hT => h l r T hR hT.legal⟩
  · simp only [max_le_iff] at hn
    exact H₂ n hn.2.2 w k hch h1

/-- **Theorem 2, part 1, "if".** A floor between c n^(-1/3) and C n^(-1/3) gives the rate n^(-2/3).
Here f need not be smooth, and it may be constant. -/
theorem floor_usual_rate (hf : H1Density f) (hpos : ∃ κ > 0, ∀ x ∈ Icc (0:ℝ) 1, κ ≤ f x)
    {c C lam : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam) : ∃ (K : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      ∀ (w : ℝ) (k : ℕ), c * (n:ℝ)^(-(1/3):ℝ) ≤ max w (k/n) →
        max w (k/n) ≤ C * (n:ℝ)^(-(1/3):ℝ) →
        RiskLe f n (K * (n:ℝ)^(-(2/3):ℝ)) fun _ => CartFit f lam (floorRule w k) := by
  obtain ⟨κ, hκ0, hκ⟩ := hpos
  obtain ⟨K, N, hK, H⟩ := floor_rate hf hκ0 hκ hc hlam
  have hlarge : ∀ᶠ n : ℕ in atTop, max 1 C ≤ (n:ℝ)^(1/3:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N', hN'⟩ := eventually_atTop.mp hlarge
  refine ⟨K*C^2, max N N', fun n hn w k h1 h2 => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨t1, t2⟩ := max_le_iff.mp (hN' n hn.2)
  have ht0 : 0 < (n:ℝ)^(1/3:ℝ) := by linarith
  have h3 : C * (n:ℝ)^(-(1/3):ℝ) ≤ 1 := by
    rw [Real.rpow_neg n.cast_nonneg, ← div_eq_mul_inv, div_le_one ht0]; exact t2
  refine (H n hn.1 w k h1 (h2.trans h3)).mono ?_ fun _ _ _ _ h => h
  have h0 : 0 ≤ max w ((k:ℝ)/n) := le_max_of_le_right (by positivity)
  have e : ((n:ℝ)^(-(1/3):ℝ))^2 = (n:ℝ)^(-(2/3):ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  calc _ ≤ K * (C * (n:ℝ)^(-(1/3):ℝ))^2 := by gcongr
    _ = _ := by rw [mul_pow, e, mul_assoc]

/-- **First row of Theorem 3, upper bound.** Any density in H^1[0,1], cuts at every real number, and
least width w between c n^(-1/3) and 1. -/
theorem real_rate (hf : H1Density f) {c lam : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam) :
    ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ n : ℕ, N ≤ n → ∀ w : ℝ, c * (n:ℝ)^(-(1/3):ℝ) ≤ w → w ≤ 1 →
      RiskLe f n (K * w^2) fun _ => CartFit f lam (realRule w) := by
  obtain ⟨K, N, hK, H⟩ := rule_rate hf (C := 2) hc zero_lt_one zero_lt_one hlam
  refine ⟨K, max 1 N, hK, fun n hn w hch h1 => ?_⟩
  simp only [max_le_iff] at hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn.1
  have ht0 : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  have hw : 0 < w := lt_of_lt_of_le (by positivity) hch
  rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_iff₀ ht0] at hch
  have hsize : ∀ (X : List ℝ) (l r : Cut X) (G : Tree X), Root l r →
      Legal (realRule w) l G r → Leaves (fun l r => w ≤ r.x - l.x) l G r := by
    intro X l r G hR hG
    refine hG.leaves (S := fun l r => w ≤ r.x - l.x) (fun l c r h _ => h.2) ?_
    rw [hR.left, hR.right, sub_zero]; exact h1
  refine (H n hn.2 w hch h1 (fun _ => realRule w) (fun _ _ _ _ h => h.1) ?_ ?_).cart
  · exact fun X l r G _ hR hG => (hsize X l r G hR hG).mono fun _ _ h => .inl h
  · intro X l r G _ hR hG hfull _
    refine ((hsize X l r G hR hG).and hfull).mono fun l r h => ⟨by linarith [h.1], ?_⟩
    by_contra hwide
    exact h.2 (cutAt X ((l.x+r.x)/2)) ⟨⟨by change _ < (l.x+r.x)/2; linarith,
      by change (l.x+r.x)/2 < _; linarith⟩, by change _ ≤ (l.x+r.x)/2 - _; linarith,
      by change _ ≤ _ - (l.x+r.x)/2; linarith⟩

/-- **First row of Theorem 3.** For a nonconstant C^1 density the order is w^2. -/
theorem real_order (hf : SmoothDensity f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0) {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 ≤ lam) : ∃ (K₁ K₂ : ℝ) (N : ℕ), 0 < K₁ ∧ 0 ≤ K₂ ∧ ∀ n : ℕ, N ≤ n →
      ∀ w : ℝ, c * (n:ℝ)^(-(1/3):ℝ) ≤ w → w ≤ 1 →
        RiskOrder f n K₁ K₂ (w^2) fun _ => CartFit f lam (realRule w) := by
  obtain ⟨u, v, σ, hs⟩ := exists_slopeOn hf.smooth hne
  obtain ⟨K₂, N₂, hK₂, H₂⟩ := real_rate hf.h1 hc hlam
  obtain ⟨K₁, N₁, hK₁, H₁⟩ := rule_lower hf.h1 hs hc zero_lt_one zero_lt_one
  refine ⟨K₁, K₂, max 1 (max N₁ N₂), hK₁, hK₂, fun n hn w hch h1 => ⟨?_, ?_⟩⟩
  · simp only [max_le_iff] at hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn.1
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hch
    obtain ⟨B, b1, b2, b3⟩ := H₁ n hn.2.1 _ hch (fun _ => realRule w) (fun _ _ _ _ h => h.1) (by
      intro X l r G _ hR hG _
      refine hG.leaves (S := fun l r => 1*w ≤ r.x - l.x) (fun l c r h _ => ?_) ?_
      · rw [one_mul]; exact h.2
      · rw [hR.left, hR.right, sub_zero, one_mul]; exact h1)
    exact ⟨B, b1, b2, b3.mono fun Y h l r T hR hT => h l r T hR hT.legal⟩
  · simp only [max_le_iff] at hn
    exact H₂ n hn.2.2 w hch h1

end GrownTree
