module
public import RegularSecond.AIC.LogMatrix
public import RegularSecond.Formula.Cov

/-! # The two-thirds limit for likelihood quadratics on different grids
See oracle/notes/regular-ranking.md sections 13.3 and 15.4. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}

variable {a : ℕ → ℝ} {R : ℕ × ℕ × ℕ → ℕ}

private theorem geom_far (ha : Tendsto a atTop atTop) :
    Tendsto (fun p : ℕ × ℕ × ℕ => quadJ 0 lossWeights flatOne p.2.1 p.2.2)
      (farF a) (𝓝 (2/3)) := by
  have hpos := ha.eventually_gt_atTop 0
  have hm := (nearF_m ha).comp (farF_fst a)
  have hk := (nearF_m ha).comp (farF_snd a)
  have r1 := (nearF_ratio hpos).comp (farF_fst a)
  have r2 := (nearF_ratio hpos).comp (farF_snd a)
  have hn := (nearF_n a).comp (farF_fst a)
  have r : Tendsto (fun p : ℕ × ℕ × ℕ => (p.2.2:ℝ) / p.2.1) (farF a) (𝓝 1) := by
    have h := r2.div r1 one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hn.eventually hpos] with p h0
    simp only [Function.comp, Pi.div_apply] at h0 ⊢
    field_simp
  have e : Set.EqOn flatOne (fun _ => (1:ℝ)) (Set.Icc 0 1) :=
    fun _ hx => Set.indicator_of_mem hx _
  have t := quadJ_far Formula.lossWeights_far flatOne_flat
    (continuousOn_const.congr e) hm hk r (farF_free ha)
  have u : (∫ x in (0:ℝ)..1, flatOne x ^ 2) = 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (by
      rw [Set.uIcc_of_le zero_le_one]
      intro x hx
      simp [e hx])]
    simp
  rw [u,one_mul,Formula.farLimit_loss] at t
  exact t

/-- R may depend on both counts and on the sample size. -/
theorem overlap_far (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (hR : ∀ᶠ p in farF a, 0 < R p ∧ p.2.1 ∣ R p ∧ p.2.2 ∣ R p) :
    Tendsto (fun p => overlap f (R p) p.2.1 p.2.2) (farF a) (𝓝 (2/3)) := by
  have g := geom_far ha
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := min 1 (ε/6)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N,u⟩ := overlap_close hf hc hb hd (min_le_left _ _)
  have hm := (nearF_m ha).comp (farF_fst a)
  have hk := (nearF_m ha).comp (farF_snd a)
  filter_upwards [hm.eventually_ge_atTop N,hk.eventually_ge_atTop N,hR,
    g.eventually_lt_const (by norm_num : (2:ℝ)/3 < 1),
    Metric.tendsto_nhds.mp g (ε/2) (by positivity)] with p m k h l q
  rw [Real.dist_eq] at q ⊢
  have b := (u _ m _ k _ h.1 h.2.1 h.2.2).trans (mul_le_of_le_one_right
    (by positivity) l.le)
  simp only [Function.comp_apply] at b
  exact (abs_sub_le _ (quadJ 0 lossWeights flatOne p.2.1 p.2.2) _).trans_lt
    (by linarith [show δ ≤ ε/6 from min_le_right _ _])

def scaledCov (f : ℝ → ℝ) (a : ℕ → ℝ) (n M m k : ℕ) :=
  gCov (mat f n M m) 0 (mat f n M k) 0 / (a n/(2*(n:ℝ)^2))

theorem covariance_far (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (hR : ∀ᶠ p in farF a, 0 < R p ∧ p.2.1 ∣ R p ∧ p.2.2 ∣ R p) :
    Tendsto (fun p => scaledCov f a p.1 (R p) p.2.1 p.2.2) (farF a) (𝓝 (2/3)) := by
  have hn := (nearF_n a).comp (farF_fst a)
  have r := (nearF_ratio (ha.eventually_gt_atTop 0)).comp (farF_snd a)
  have t := r.mul (overlap_far hf hc hb ha hR)
  rw [one_mul] at t
  refine t.congr' ?_
  filter_upwards [hR,hn.eventually_gt_atTop 0] with p h u
  have n : 0 < p.1 := u
  rw [scaledCov,matrix_cov hf (Nat.pos_of_dvd_of_pos h.2.1 h.1)
    (Nat.pos_of_dvd_of_pos h.2.2 h.1) h.1 n]
  simp only [Function.comp_apply]
  field_simp

def correlation (f : ℝ → ℝ) (n M m k : ℕ) :=
  gCov (mat f n M m) 0 (mat f n M k) 0 /
    √(gVar (mat f n M m) 0 * gVar (mat f n M k) 0)

theorem correlation_far (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (hR : ∀ᶠ p in farF a, 0 < R p ∧ p.2.1 ∣ R p ∧ p.2.2 ∣ R p) :
    Tendsto (fun p => correlation f p.1 (R p) p.2.1 p.2.2) (farF a) (𝓝 (2/3)) := by
  have hn := (nearF_n a).comp (farF_fst a)
  have hp := ha.eventually_gt_atTop 0
  have v := ((nearF_ratio hp).comp (farF_fst a)).mul ((nearF_ratio hp).comp (farF_snd a))
  rw [one_mul] at v
  have t := (covariance_far hf hc hb ha hR).div v.sqrt (by simp)
  rw [sqrt_one,div_one] at t
  refine t.congr' ?_
  filter_upwards [hR,hn.eventually_gt_atTop 0,hn.eventually hp] with p h u b
  have n : 0 < p.1 := u
  have a0 : 0 < a p.1 := b
  have m := Nat.pos_of_dvd_of_pos h.2.1 h.1
  have k := Nat.pos_of_dvd_of_pos h.2.2 h.1
  simp only [Function.comp_apply,Pi.div_apply,scaledCov,correlation,matrix_var hf hc hb m h.1 h.2.1,
    matrix_var hf hc hb k h.1 h.2.2]
  rw [div_div]
  congr 1
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp

end OracleCount.RegularSecond.AIC.LogScore
