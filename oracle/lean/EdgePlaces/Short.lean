module

public import GridGeneral.BestMain
public import ScoreWeight.Main
public import EdgePlaces.Power
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! # Equal numbers of edges per natural length are never best

Let r = l ρ/θ be the number of allowed edges per natural length. `equal_not_best`: if r is the same
wherever f' ≠ 0, then some density of edges has a smaller limit than ρ, for every density f that is
not uniform and every l > 0.

With u = r^(-3) the cost of a bin of k cells is u k³/12 plus noise that does not depend on u. So the
least cost per cell is concave in u (`cellCost_concave`), and φ(r) = r `cellCost` (r^(-3)) lies below
a smooth curve that touches it at any given r (`phi_touch`). Then r can minimize t φ + identity for
one t only (`best_once`). But f takes two values where f' ≠ 0 (`two_values`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EdgePlaces
open GeneralPilot SharpRisk GridGeneral ScoreWeight
variable {f ρ : ℝ → ℝ} {l r t t' : ℝ}

/-! ### Concavity in the cube of the cell length -/

/-- `opt` is concave in the costs. -/
theorem opt_mix {c c' d : ℕ → ℕ → ℝ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ i j, p * c i j + q * c' i j = d i j) (m : ℕ) : p * opt c m + q * opt c' m ≤ opt d m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [opt_zero]
    · obtain ⟨i, hi, he⟩ := opt_eq d hm
      rw [he, ← h i m]
      have h1 := mul_le_mul_of_nonneg_left (opt_le c hi) hp
      have h2 := mul_le_mul_of_nonneg_left (opt_le c' hi) hq
      linarith [ih i hi]

/-- Least mean cost per cell if the cells have length u^(1/3). -/
def cellCost (u : ℝ) : ℝ := ⨅ m : {m : ℕ // 0 < m}, modelRisk 1 1 (u^(1/3:ℝ)) m.1 / m.1

theorem cube_root {u : ℝ} (hu : 0 ≤ u) : (u^(1/3:ℝ))^3 = u := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num

theorem modelRisk_mix {u v p q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) (m : ℕ) : p * modelRisk 1 1 (u^(1/3:ℝ)) m + q * modelRisk 1 1 (v^(1/3:ℝ)) m ≤
      modelRisk 1 1 ((p*u+q*v)^(1/3:ℝ)) m := by
  have h1 := (modelOpt_integrable 1 1 (u^(1/3:ℝ)) m).const_mul p
  have h2 := (modelOpt_integrable 1 1 (v^(1/3:ℝ)) m).const_mul q
  unfold modelRisk
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
  refine integral_mono (h1.add h2) (modelOpt_integrable _ _ _ m) fun g => opt_mix hp hq ?_ m
  intro i j
  unfold modelCost
  rw [mul_pow, mul_pow, mul_pow, cube_root hu, cube_root hv, cube_root (by positivity)]
  linear_combination ((1:ℝ) * (∑ l ∈ Finset.Ico i j, g l)^2 / ((j:ℝ) - i)) * hpq

theorem cellCost_bdd {u : ℝ} (hu : 0 ≤ u) : BddBelow (range fun m : {m : ℕ // 0 < m} =>
    modelRisk 1 1 (u^(1/3:ℝ)) m.1 / m.1) :=
  ⟨0, forall_mem_range.2 fun m => div_nonneg (modelRisk_nonneg 1 zero_le_one (by positivity) _)
    (Nat.cast_nonneg _)⟩

instance : Nonempty {m : ℕ // 0 < m} := ⟨⟨1, one_pos⟩⟩

theorem cellCost_concave : ConcaveOn ℝ (Ici 0) cellCost := by
  refine ⟨convex_Ici 0, fun u hu v hv p q hp hq hpq => le_ciInf fun m => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (ciInf_le (cellCost_bdd hu) m) hp
  have h2 := mul_le_mul_of_nonneg_left (ciInf_le (cellCost_bdd hv) m) hq
  have h3 := div_le_div_of_nonneg_right (modelRisk_mix hu hv hp hq hpq m.1)
    (Nat.cast_nonneg (α := ℝ) m.1)
  simp only [smul_eq_mul]
  rw [add_div, mul_div_assoc, mul_div_assoc] at h3
  exact (add_le_add h1 h2).trans h3

theorem phi_cell (hr : 0 < r) : phi r = r * cellCost ((1/r)^3) := by
  have h1 : ((1/r)^3)^(1/3:ℝ) = 1/r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  unfold phi gridC cellCost
  rw [h1, Real.mul_iInf_of_nonneg hr.le]
  refine iInf_congr fun m => ?_
  have : (0:ℝ) < m.1 := by exact_mod_cast m.2
  field_simp

/-- A line above a concave function. -/
theorem touch_line {g : ℝ → ℝ} (h : ConcaveOn ℝ (Ici 0) g) {u : ℝ} (hu : 0 < u) :
    ∃ m : ℝ, ∀ v, 0 < v → g v ≤ g u + m*(v-u) := by
  have hc : ConvexOn ℝ (Ici 0) (-g) := h.neg
  have hi : u ∈ interior (Ici (0:ℝ)) := by rwa [interior_Ici]
  refine ⟨-derivWithin (-g) (Ioi u) u, fun v hv => ?_⟩
  rcases lt_trichotomy v u with h1 | rfl | h1
  · have h2 := (hc.slope_le_leftDeriv_of_mem_interior (mem_Ici.2 hv.le) hi h1).trans
      (hc.leftDeriv_le_rightDeriv_of_mem_interior hi)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h1)] at h2
    simp only [Pi.neg_apply] at h2
    linarith
  · simp
  · have h2 := hc.rightDeriv_le_slope_of_mem_interior hi (mem_Ici.2 hv.le) h1
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h1)] at h2
    simp only [Pi.neg_apply] at h2
    linarith

/-- φ lies below a curve with a derivative that touches it at r. -/
theorem phi_touch (hr : 0 < r) : ∃ (T : ℝ → ℝ) (d : ℝ), HasDerivAt T d r ∧ T r = phi r ∧
    ∀ s, 0 < s → phi s ≤ T s := by
  obtain ⟨m, hm⟩ := touch_line cellCost_concave (show 0 < (1/r)^3 by positivity)
  have hd : DifferentiableAt ℝ (fun s : ℝ => s * (cellCost ((1/r)^3) + m*((1/s)^3 - (1/r)^3))) r := by
    fun_prop (disch := exact hr.ne')
  refine ⟨_, _, hd.hasDerivAt, ?_, fun s hs => ?_⟩
  · simp only [sub_self, mul_zero, add_zero]; exact (phi_cell hr).symm
  · rw [phi_cell hs]
    exact mul_le_mul_of_nonneg_left (hm _ (by positivity)) hs.le

/-- **φ has no corner where the slope jumps up**, so r is the best number for one t only. -/
theorem best_once (ht : 0 < t) (ht' : 0 < t') (h : IsBest t r) (h' : IsBest t' r) : t = t' := by
  obtain ⟨T, d, hd, h1, h2⟩ := phi_touch h.1
  have key (t : ℝ) (ht : 0 < t) (h : IsBest t r) : t*d + 1 = 0 := by
    have h3 : IsLocalMin (fun s => t * T s + s) r := by
      filter_upwards [Ioi_mem_nhds h.1] with s hs
      rw [h1]
      exact (h.2 s hs).trans (by linarith [mul_le_mul_of_nonneg_left (h2 s hs) ht.le])
    exact h3.hasDerivAt_eq_zero ((hd.const_mul t).add (hasDerivAt_id' r))
  have h3 := key t ht h
  have h4 := key t' ht' h'
  have hd0 : d ≠ 0 := by rintro rfl; simp at h3
  exact mul_right_cancel₀ hd0 (by linarith)

/-! ### The density f -/

/-- Where f' ≠ 0 the density does not have the same value almost everywhere. -/
theorem two_values (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (c : ℝ) :
    ¬ ∀ᵐ x ∂unitVol, deriv f x ≠ 0 → f x = c := by
  intro h0
  refine not_flat h.dens (fun h1 => hne fun x hx => ?_) ?_
  · rw [← ext_eq (f := f) hx]; exact h1 x hx
  · filter_upwards [h0, level_one h.dens c, GridGeneral.ext_ae f] with x h1 h2 h3
    rw [h3.1, h3.2] at h2
    rw [h3.2]
    by_contra h4
    exact h4 (h2 (h1 h4))

/-- If the same r is best at almost every x with f' ≠ 0, then f is uniform. -/
theorem not_equal_best (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) {μ : ℝ} (hμ : 0 < μ) :
    ¬ ∀ᵐ x ∂unitVol, deriv f x ≠ 0 → IsBest (f x / μ) r := by
  intro h0
  have h1 : ∃ t, 0 < t ∧ IsBest t r := by
    by_contra! h1
    refine two_values h hne 0 ?_
    filter_upwards [h0, h1_ae h] with x h2 h3 h4
    by_contra h5
    exact h1 _ (div_pos (h3.1.lt_of_ne' h5) hμ) (h2 h4)
  obtain ⟨t, ht, h1⟩ := h1
  refine two_values h hne (t*μ) ?_
  filter_upwards [h0, h1_ae h] with x h2 h3 h4
  have h5 : 0 < f x := h3.1.lt_of_ne' fun h5 => h4 (abs_eq_zero.mp (h3.2 h5))
  rw [best_once ht (div_pos h5 hμ) h1 (h2 h4), div_mul_cancel₀ _ hμ.ne']

/-- **Equal numbers of edges per natural length are never best.** Let f in H¹[0,1] be a density that
is not uniform, l > 0, and let ρ have the same number r of edges per natural length wherever f' ≠ 0.
Then some density ρ' of edges that is bounded below has a smaller limit constant than ρ. -/
theorem equal_not_best (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hl : 0 < l)
    (hρ : Alloc ρ) (hr : ∀ᵐ x ∂unitVol, deriv f x ≠ 0 → l * ρ x / theta f x = r) :
    ∃ c > 0, ∃ ρ', Placement ρ' c ∧
      ENNReal.ofReal (placedConst f (deriv f) ρ' l) < placeRisk f (deriv f) ρ l := by
  obtain ⟨μ, hμ, σ, hσ, hA, hfin, hmin, huniq, hglb⟩ :=
    best_placement h hne hl (R := bestR) fun t ht => bestR_spec ht
  have hlt : placeRisk f (deriv f) σ l < placeRisk f (deriv f) ρ l := by
    refine (hmin ρ hρ).lt_of_ne fun h1 => not_equal_best (r := r) h hne hμ ?_
    filter_upwards [huniq ρ hρ h1.symm, hr, h1_ae h] with x h2 h3 h4 h5
    have hf : 0 < f x := h4.1.lt_of_ne' fun h6 => h5 (abs_eq_zero.mp (h4.2 h6))
    have hθ : 0 < theta f x := by
      have := abs_pos.mpr h5
      unfold theta; positivity
    have h6 : l * ρ x / theta f x = bestR (f x / μ) := by
      rw [h2, hσ, mul_div_cancel₀ _ hl.ne']
      exact mul_div_cancel_left₀ _ hθ.ne'
    rw [← h3 h5, h6]
    exact bestR_spec (div_pos hf hμ)
  by_contra! h1
  have h2 : placeRisk f (deriv f) ρ l ≤ placeRisk f (deriv f) σ l := by
    have hρt : placeRisk f (deriv f) ρ l ≠ ⊤ :=
      ((h1 1 one_pos _ uniform_placement).trans_lt ENNReal.ofReal_lt_top).ne
    rw [← ENNReal.toReal_le_toReal hρt hfin]
    refine hglb.2 ?_
    rintro v ⟨c, hc, ρ', hρ', rfl⟩
    exact ENNReal.toReal_le_of_le_ofReal (placed_nonneg h hρ' hc hl) (h1 c hc ρ' hρ')
  exact h2.not_gt hlt

/-- **Kogure's bins are not the best menu**, of any size l. Their edges have the density θ/∫θ. -/
theorem kogure_not_best (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hl : 0 < l)
    (hi : Integrable (theta f) unitVol) :
    Alloc (fun x => theta f x / ∫ y, theta f y ∂unitVol) ∧ ∃ c > 0, ∃ ρ', Placement ρ' c ∧
      ENNReal.ofReal (placedConst f (deriv f) ρ' l) <
        placeRisk f (deriv f) (fun x => theta f x / ∫ y, theta f y ∂unitVol) l := by
  have hpos : ∀ᵐ x ∂unitVol, deriv f x ≠ 0 → 0 < theta f x := by
    filter_upwards [h1_ae h] with x h4 h5
    have hf : 0 < f x := h4.1.lt_of_ne' fun h6 => h5 (abs_eq_zero.mp (h4.2 h6))
    have := abs_pos.mpr h5
    unfold theta; positivity
  have hΘ : 0 < ∫ y, theta f y ∂unitVol := by
    refine (integral_nonneg_of_ae (theta_nonneg h)).lt_of_ne' fun h0 => two_values h hne 0 ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (theta_nonneg h) hi).1 h0, hpos]
      with x h1 h2 h3 using absurd h1 (h2 h3).ne'
  have hA : Alloc (fun x => theta f x / ∫ y, theta f y ∂unitVol) :=
    ⟨hi.div_const _, (theta_nonneg h).mono fun x hx => div_nonneg hx hΘ.le, by
      rw [integral_div, div_self hΘ.ne']⟩
  refine ⟨hA, equal_not_best (r := l / ∫ y, theta f y ∂unitVol) h hne hl hA ?_⟩
  filter_upwards [hpos] with x h1 h2
  have := h1 h2
  field_simp

end OracleCount.EdgePlaces
