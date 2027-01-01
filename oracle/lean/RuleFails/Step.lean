import RuleFails.Rough
import RuleFails.Close

/-! # One more stage of spikes

`step`: a density g near 1 gets spikes of height 8^(-k-1), one in each of K groups of K² cells. The number K is chosen after
g. At the sample size n = K³ L the estimator misses most spikes. So n^(2/3) times its mean loss is at least k, also at every
density f that is close enough to the new one. -/

open Set MeasureTheory Function Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.RuleFails
open LocalMinimax RoughRisk LogNeeded

variable {u v : ℝ → ℝ} {m k : ℕ} {a : ℝ} {S : Finset ℕ}

/-- Almost every point has a neighbourhood on which g is constant. -/
def Steps (g : ℝ → ℝ) : Prop := ∀ᵐ x : ℝ, ∀ᶠ y in 𝓝 x, g y = g x

theorem steps_Ioc (l r : ℝ) : Steps ((Ioc l r).indicator 1) := by
  filter_upwards [Measure.ae_ne volume l, Measure.ae_ne volume r] with x hl hr
  have out {z : ℝ} (h : z < l ∨ r < z) : (Ioc l r).indicator (1 : ℝ → ℝ) z = 0 := indicator_of_notMem (fun h' : z ∈ Ioc l r =>
    h.elim (fun h => absurd h'.1 (not_lt.mpr h.le)) fun h => absurd h'.2 (not_le.mpr h)) _
  rcases lt_or_gt_of_ne hl with h | h
  · filter_upwards [Iio_mem_nhds h] with y hy
    rw [out (.inl h), out (.inl hy)]
  rcases lt_or_gt_of_ne hr with h' | h'
  · filter_upwards [Ioo_mem_nhds h h'] with y hy
    rw [indicator_of_mem (show y ∈ Ioc l r from ⟨hy.1, hy.2.le⟩), indicator_of_mem (show x ∈ Ioc l r from ⟨h, h'.le⟩)]; rfl
  · filter_upwards [Ioi_mem_nhds h'] with y hy
    rw [out (.inr h'), out (.inr hy)]

theorem steps_add (h : Steps u) (h' : Steps v) : Steps fun x => u x + v x := by
  filter_upwards [h, h'] with x h h'
  filter_upwards [h, h'] with y h h'
  rw [h, h']

theorem steps_bump (m k : ℕ) : Steps (bump m k) := by
  filter_upwards [steps_Ioc (k/m) ((k+1/2)/m), steps_Ioc ((k+1/2)/m) ((k+1)/m)] with x h h'
  filter_upwards [h, h'] with y h h'
  rw [bump, bump, h, h']

theorem steps_teeth : Steps (teeth m a S) := by
  have h : ∀ᵐ x : ℝ, ∀ k ∈ S, ∀ᶠ y in 𝓝 x, bump m k y = bump m k x :=
    (ae_ball_iff S.countable_toSet).mpr fun k _ => steps_bump m k
  filter_upwards [h] with x h
  filter_upwards [(Finset.eventually_all S).mpr h] with y h
  rw [teeth, teeth, Finset.sum_congr rfl h]

/-- The spikes are small in the mean. -/
theorem teeth_abs (hm : 0 < m) (ha : 0 ≤ a) (hS : ∀ k ∈ S, k < m) : ∫ x, |teeth m a S x| ∂unif ≤ a * S.card / m := by
  have i2 (k) : Integrable (fun x => bump m k x ^ 2) unif := (integrable_const (1:ℝ)).mono'
    (bump_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]; exact bump_bdd hm x)
  have h (x : ℝ) : |teeth m a S x| ≤ a * ∑ k ∈ S, bump m k x ^ 2 := by
    rw [teeth, abs_mul, abs_of_nonneg ha]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)) ha
    by_cases h : x ∈ box m k
    · rw [bump_sq hm, indicator_of_mem h]; exact bump_bdd hm x
    · rw [bump_out hm h]; simp
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((integrable_finsetSum S fun k _ => i2 k).const_mul a) (ae_of_all _ h)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun k _ => i2 k]
  have e : ∀ k ∈ S, ∫ x, bump m k x ^ 2 ∂unif = 1/m := fun k hk => by
    have hb : MeasurableSet (box m k) := measurableSet_Ioc
    simp only [bump_sq hm]
    change ∫ x in Ioc (0:ℝ) 1, _ = _
    rw [integral_indicator_one hb, measureReal_restrict_apply hb, inter_eq_left.mpr (box_sub hm (hS k hk)), box_vol hm]
  rw [Finset.sum_congr rfl e]; simp; ring

/-- The density after k stages. -/
structure Stage (k : ℕ) (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  near : ∀ x, |g x - 1| ≤ 1/2 - (1/8)^k/2
  mass : ∫ x, g x ∂unif = 1
  gather : NoGather g
  steps : Steps g

theorem Stage.bdd {g : ℝ → ℝ} (h : Stage k g) : Bdd g := ⟨h.meas, 2, fun x => by
  have := abs_le.mp (h.near x)
  have : (0:ℝ) < (1/8)^k := by positivity
  rw [abs_le]; constructor <;> linarith⟩

theorem stage_zero : Stage 0 fun _ => 1 where
  meas := measurable_const
  near := by simp
  mass := by simp
  gather := fun ε hε => ⟨1, one_pos, fun S hS _ => by
    have := rough_near (bdd_const 1) hS (b := 0) (c := 1) (by simp)
    norm_num at this; linarith⟩
  steps := ae_of_all _ fun _ => Eventually.of_forall fun _ => rfl

/-- The numbers L and K. -/
theorem sizes (k : ℕ) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) : ∃ L K : ℕ, 1 ≤ L ∧ 1 ≤ K ∧ k ≤ K ∧
    k ≤ (L:ℝ)^(2/3:ℝ) * a^2/8 ∧ Real.exp (2*a^2*L) ≤ (K:ℝ)^2/4 ∧ a/(K:ℝ)^2 ≤ δ/2 := by
  have h3 := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨L, h1, h2⟩ := (((tendsto_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).comp h3).eventually_ge_atTop (8*k/a^2)).and
    (eventually_ge_atTop 1) |>.exists
  obtain ⟨K, k1, k2, k3, k4⟩ := ((h3.eventually_ge_atTop (4 * Real.exp (2*a^2*L))).and ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop k).and (h3.eventually_ge_atTop (2*a/δ))))).exists
  have hK : (1:ℝ) ≤ K := by exact_mod_cast k2
  have hK2 : (K:ℝ) ≤ K^2 := by nlinarith
  refine ⟨L, K, h2, k2, k3, ?_, by linarith, ?_⟩
  · rw [comp_apply, div_le_iff₀ (by positivity)] at h1; linarith
  · rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at k4; nlinarith

/-- **One stage.** -/
theorem step {est : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hm : ∀ n, Measurable (uncurry (est n)))
    (he : ∀ n X x, 0 ≤ est n X x ∧ est n X x ≤ 2) {g : ℝ → ℝ} (hg : Stage k g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g' : ℝ → ℝ) (δ' : ℝ), Stage (k+1) g' ∧ 0 < δ' ∧ δ' ≤ δ/2 ∧ (∀ x, |g' x - g x| ≤ (1/8)^(k+1)) ∧
      ∫ x, |g' x - g x| ∂unif ≤ δ/2 ∧ (∀ F, Family F → rough (fun x => g' x - g x) F ≤ 9*(1/4)^(k+1)) ∧
      ∃ n : ℕ, k ≤ n ∧ 0 < n ∧ ∀ f, Measurable f → (∀ x, |f x - 1| ≤ 1/2) → ∫ x, |g' x - f x| ∂unif ≤ δ' →
        ENNReal.ofReal k ≤ ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * risk (est n) f := by
  set a : ℝ := (1/8)^(k+1) with had
  have ha : 0 < a := by positivity
  have ha8 : (1/8:ℝ)^k = 8*a := by rw [had, pow_succ]; ring
  have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨L, K, hL, hK, hkK, s1, s2, s3⟩ := sizes k ha hδ
  have hK0 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hKp : (0:ℝ) < K := by linarith
  have hL0 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hG : 0 < K^2 := by positivity
  have hM : 0 < K*K^2 := by positivity
  have em : ((K*K^2:ℕ):ℝ) = (K:ℝ)^3 := by push_cast; ring
  set n := K^3*L with hnd
  have hn0 : 0 < n := by positivity
  have hkn : k ≤ n := hkK.trans ((Nat.le_self_pow (by norm_num) K).trans (Nat.le_mul_of_pos_right _ hL))
  have en : (n:ℝ)^(2/3:ℝ) = (K:ℝ)^2 * (L:ℝ)^(2/3:ℝ) := by
    rw [hnd]; push_cast
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hKp.le, ← Real.rpow_natCast]
    norm_num
  have near (x) : |g x - 1| ≤ 1/2 - 4*a := by have := hg.near x; rw [ha8] at this; linarith
  obtain ⟨θ, hθ⟩ := groups_onTop (K := K) (G := K^2) (n := n) (a := a) hg.meas near (by linarith) hg.mass hK hG ha.le (by
    rw [em]
    calc (1 + 2*a^2/(K:ℝ)^3)^n ≤ (Real.exp (2*a^2/(K:ℝ)^3))^n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          linarith [Real.add_one_le_exp (2*a^2/(K:ℝ)^3)]
      _ = Real.exp (2*a^2*L) := by
          rw [← Real.exp_natCast_mul, hnd]; push_cast; congr 1; field_simp
      _ ≤ _ := by push_cast; exact s2) (hm n)
  push_cast at hθ
  set t := teeth (K*K^2) a (chosen θ) with ht
  have hb (x) : |t x| ≤ a := teeth_near hM ha.le x
  have tb : Bdd t := teeth_bdd hM ha.le
  have ti : Integrable t unif := (integrable_const a).mono' tb.1.aestronglyMeasurable (ae_of_all _ hb)
  have gi : Integrable g unif := by
    obtain ⟨C, hC⟩ := hg.bdd.2
    exact (integrable_const C).mono' hg.meas.aestronglyMeasurable (ae_of_all _ hC)
  have e1 (x) : onTop g a θ x - g x = t x := by rw [onTop]; ring
  have near' (x) : |onTop g a θ x - 1| ≤ 1/2 - a/2 := by
    have h1 := abs_add_le (g x - 1) (t x)
    have : onTop g a θ x - 1 = g x - 1 + t x := by rw [onTop]; ring
    rw [this]; linarith [near x, hb x]
  set ρ : ℝ := a^2/(4*(K:ℝ)^2) with hρ
  have hρ0 : 0 < ρ := by positivity
  set D : ℝ := 4*2^n*(n+1) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨onTop g a θ, min (δ/2) (ρ/2/D), ⟨onTop_meas hg.meas, near', ?_, noGather_add hg.bdd tb hg.gather
    (teeth_noGather hM ha.le ha1), steps_add hg.steps steps_teeth⟩, by positivity, min_le_left _ _, ?_, ?_, ?_,
    n, hkn, hn0, ?_⟩
  · simp only [onTop]
    rw [integral_add gi ti, hg.mass, teeth_mass hM (chosen_lt θ), add_zero]
  · intro x; rw [e1]; exact hb x
  · simp only [e1]
    refine (teeth_abs hM ha.le (chosen_lt θ)).trans ?_
    rw [chosen_card, em]
    refine le_trans (le_of_eq ?_) s3
    field_simp
  · intro F hF
    simp only [e1]
    refine (teeth_rough hM ha.le hF).trans ?_
    rw [chosen_card, em]
    have h1 : (9*a^2/(K:ℝ)^3)^(1/3:ℝ) ≤ 3*(1/4)^(k+1)/K := by
      have h4 : ((1/4:ℝ)^(k+1))^3 = a^2 := by
        rw [had, pow_right_comm, pow_right_comm (1/8:ℝ)]; norm_num
      calc _ ≤ ((3*(1/4:ℝ)^(k+1)/K)^3)^(1/3:ℝ) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            rw [div_pow, mul_pow, h4]
            gcongr; norm_num
        _ = _ := by rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
    calc _ ≤ 3*(K:ℝ)*(3*(1/4:ℝ)^(k+1)/K) := by gcongr
      _ = _ := by field_simp; norm_num
  · intro f hf hf1 hd
    have mem {u : ℝ} (h : |u - 1| ≤ 1/2) : 0 ≤ u ∧ u ≤ 2 := by
      have := abs_le.mp h
      constructor <;> linarith
    have h1 := risk_close hf (onTop_meas hg.meas) (fun x => mem (hf1 x))
      (fun x => mem ((near' x).trans (by linarith))) (hm n) (he n)
    have h2 : 4*2^n*((n+1) * ∫ x, |onTop g a θ x - f x| ∂unif) ≤ ρ/2 := by
      have h3 := hd.trans (min_le_right _ _)
      rw [le_div_iff₀ hD0] at h3
      calc _ = (∫ x, |onTop g a θ x - f x| ∂unif) * D := by rw [hD]; ring
        _ ≤ _ := h3
    have h4 : ENNReal.ofReal (ρ/2) + ENNReal.ofReal (ρ/2) ≤ risk (est n) f + ENNReal.ofReal (ρ/2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact (hθ.trans h1).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h2))
    refine le_trans ?_ (mul_le_mul_right ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h4) _)
    rw [← ENNReal.ofReal_mul (by positivity), en]
    refine ENNReal.ofReal_le_ofReal (s1.trans (le_of_eq ?_))
    rw [hρ]; field_simp; norm_num

end OracleCount.RuleFails
