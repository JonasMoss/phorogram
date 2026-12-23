module

public import SharpRisk.BlockLimit

/-! # The average over the blocks

`average_limit`: the average of the block risks converges to the integral of the model risk
(Lemma 13 of the note). One bin per block gives a dominating function whose integrals converge,
so Pratt's lemma applies without any bound on f'. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

variable {N n T k : ℕ} {f g : ℝ → ℝ} {x : ℝ}

/-! ### Step functions on N equal blocks -/

theorem step_measurable (F : ℕ → ℝ) (N : ℕ) : Measurable fun x : ℝ => F ⌊(N:ℝ) * x⌋₊ :=
  (measurable_from_nat (f := F)).comp (Nat.measurable_floor.comp (measurable_id.const_mul _))

theorem step_integrable (F : ℕ → ℝ) (N : ℕ) :
    Integrable (fun x : ℝ => F ⌊(N:ℝ) * x⌋₊) unitVol := by
  refine Integrable.of_bound (step_measurable F N).aestronglyMeasurable
    (∑ J ∈ Finset.range (N+1), |F J|) ?_
  unfold unitVol
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have h : ⌊(N:ℝ) * x⌋₊ ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_right N.cast_nonneg hx.2)
  exact Finset.single_le_sum (f := fun J => |F J|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

/-- The integral of a step function is the average of its values. -/
theorem step_integral (F : ℕ → ℝ) (hN : 0 < N) :
    ∫ x, F ⌊(N:ℝ) * x⌋₊ ∂unitVol = (∑ J ∈ Finset.range N, F J) / N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  let z (J : ℕ) : ℝ := (J:ℝ)/N
  have hz (J : ℕ) : z J ≤ z (J+1) := by simp only [z]; push_cast; gcongr; linarith
  have hc (J : ℕ) : ∀ᵐ x, x ∈ uIoc (z J) (z (J+1)) → F ⌊(N:ℝ) * x⌋₊ = F J := by
    filter_upwards [Measure.ae_ne volume (z (J+1))] with x hne hx
    rw [uIoc_of_le (hz J)] at hx
    have h2 := hx.2.lt_of_ne hne
    simp only [z] at hx h2
    push_cast at h2
    rw [lt_div_iff₀ hN'] at h2
    have h1 := (div_lt_iff₀ hN').mp hx.1
    congr 1
    rw [Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg J : (0:ℝ) ≤ J)])]
    constructor <;> linarith
  have hi (J : ℕ) : IntervalIntegrable (fun x => F ⌊(N:ℝ) * x⌋₊) volume (z J) (z (J+1)) := by
    refine (intervalIntegrable_const (c := F J)).congr_ae ?_
    exact (ae_restrict_iff' measurableSet_uIoc).mpr ((hc J).mono fun x h hx => (h hx).symm)
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (n := N) fun J _ => hi J
  have h2 (J : ℕ) : ∫ x in z J..z (J+1), F ⌊(N:ℝ) * x⌋₊ = F J / N := by
    rw [intervalIntegral.integral_congr_ae (hc J), intervalIntegral.integral_const, smul_eq_mul]
    simp only [z]; push_cast; ring
  simp only [h2] at h1
  have h3 : z 0 = 0 := by simp [z]
  have h4 : z N = 1 := by simp only [z]; field_simp
  rw [h3, h4, intervalIntegral.integral_of_le zero_le_one] at h1
  rw [unitVol, ← h1, Finset.sum_div]

/-! ### Difference quotients around a point -/

/-- Difference quotients over intervals that contain x tend to the derivative at x. -/
theorem straddle {Φ : ℝ → ℝ} {c : ℝ} (hd : HasDerivAt Φ c x) {l r : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, l n ≤ x ∧ x < r n) (hl : Tendsto l atTop (𝓝 x))
    (hr : Tendsto r atTop (𝓝 x)) :
    Tendsto (fun n => (Φ (r n) - Φ (l n)) / (r n - l n)) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := hasDerivAt_iff_isLittleO.mp hd |>.def (half_pos hε)
  filter_upwards [h, hl.eventually h1, hr.eventually h1] with n h2 h3 h4
  have hw : 0 < r n - l n := by linarith
  simp only [Real.norm_eq_abs, smul_eq_mul] at h3 h4
  rw [abs_of_nonpos (by linarith : l n - x ≤ 0)] at h3
  rw [abs_of_pos (by linarith : 0 < r n - x)] at h4
  rw [Real.dist_eq, div_sub' hw.ne', abs_div, abs_of_pos hw, div_lt_iff₀ hw]
  have h5 : Φ (r n) - Φ (l n) - (r n - l n)*c =
      (Φ (r n) - Φ x - (r n - x)*c) - (Φ (l n) - Φ x - (l n - x)*c) := by ring
  rw [h5]
  refine (abs_sub _ _).trans_lt ?_
  nlinarith

/-! ### The dominating function -/

/-- Mean loss of one bin on the block J, bounded with the energy of the slope. -/
def oneBin (f g : ℝ → ℝ) (N n J : ℕ) : ℝ :=
  n / (N:ℝ)^2 * (∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, g x ^ 2) +
    N * (prim f (((J:ℝ)+1)/N) - prim f ((J:ℝ)/N))

theorem scale_cube_tendsto (hT : 0 < T) :
    Tendsto (fun n : ℕ => (n:ℝ) / (blocks T n:ℝ)^3) atTop (𝓝 ((T:ℝ)^3)) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have h := (blocks_cube_tendsto hT).mul_const ((T:ℝ)^3)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
  field_simp

theorem oneBin_tendsto (hD : Dens f g) (hT : 0 < T) (hx : x ∈ Ico (0:ℝ) 1)
    (hd : HasDerivAt (fun y => ∫ u in (0:ℝ)..y, g u ^ 2) (g x ^ 2) x) :
    Tendsto (fun n : ℕ => oneBin f g (blocks T n) n ⌊(blocks T n:ℝ) * x⌋₊) atTop
      (𝓝 ((T:ℝ)^3 * g x ^ 2 + f x)) := by
  let l (n : ℕ) : ℝ := (⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n
  let r (n : ℕ) : ℝ := ((⌊(blocks T n:ℝ) * x⌋₊:ℝ)+1)/blocks T n
  have hlr (n : ℕ) : l n ≤ r n := by simp only [l, r]; gcongr; linarith
  have hl : Tendsto l atTop (𝓝 x) := block_point_tendsto hT hx.1
    (Eventually.of_forall fun n => ⟨le_rfl, hlr n⟩)
  have hr : Tendsto r atTop (𝓝 x) := block_point_tendsto hT hx.1
    (Eventually.of_forall fun n => ⟨hlr n, le_rfl⟩)
  have hin : ∀ᶠ n in atTop, l n ≤ x ∧ x < r n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨floor_left hx.1 (blocks_pos hT hn), floor_right x (blocks_pos hT hn)⟩
  have h1 := straddle hd hin hl hr
  have h2 := straddle (prim_deriv hD.cont x) hin hl hr
  refine (((scale_cube_tendsto hT).mul h1).add h2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
  have hw : r n - l n = 1/blocks T n := by simp only [l, r]; ring
  rw [hw, intervalIntegral.integral_interval_sub_left (hD.sq _ _) (hD.sq _ _), oneBin]
  simp only [l, r]
  field_simp

/-- The integral of the dominating function telescopes. -/
theorem oneBin_integral (hD : Dens f g) (hN : 0 < N) (n : ℕ) :
    ∫ x, oneBin f g N n ⌊(N:ℝ) * x⌋₊ ∂unitVol =
      n / (N:ℝ)^3 * (∫ x in (0:ℝ)..1, g x ^ 2) + 1 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h4 : (N:ℝ)/N = 1 := div_self hN'.ne'
  have h1 : ∑ J ∈ Finset.range N, ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, g x ^ 2 =
      ∫ x in (0:ℝ)..1, g x ^ 2 := by
    have := intervalIntegral.sum_integral_adjacent_intervals (n := N) (μ := volume)
      (a := fun J : ℕ => (J:ℝ)/N) (f := fun x => g x ^ 2) fun J _ => hD.sq _ _
    simpa [h4] using this
  have h2 : ∑ J ∈ Finset.range N, (prim f (((J:ℝ)+1)/N) - prim f ((J:ℝ)/N)) = 1 := by
    have := Finset.sum_range_sub (fun J : ℕ => prim f ((J:ℝ)/N)) N
    simp only [h4, hD.prim_one, Nat.cast_zero, zero_div, prim_zero, sub_zero] at this
    simpa using this
  rw [step_integral _ hN]
  simp only [oneBin]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
  field_simp

/-! ### The limit -/

/-- The average block risk converges. -/
theorem average_limit {f g : ℝ → ℝ} (hD : Dens f g) {T k : ℕ} (hT : 0 < T) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (blocks T n), ∫ X, blockOpt f X (blocks T n) (T*k) J
      ∂iidLaw (densLaw f) n) / blocks T n) atTop
        (𝓝 (∫ x in (0:ℝ)..1, modelRisk |g x| (f x) (1/k) (T*k))) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  let V (n J : ℕ) : ℝ := ∫ X, blockOpt f X (blocks T n) (T*k) J ∂iidLaw (densLaw f) n
  have hN (n : ℕ) : 0 < blocks T (n+1) := blocks_pos hT n.succ_pos
  have hf : Integrable f unitVol :=
    ((hD.cont.intervalIntegrable 0 1).1 : IntegrableOn f (Ioc 0 1) volume)
  have hg : Integrable (fun x => g x ^ 2) unitVol :=
    ((hD.sq 0 1).1 : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) volume)
  have hG : ∫ x, ((T:ℝ)^3 * g x ^ 2 + f x) ∂unitVol = (T:ℝ)^3 * (∫ x in (0:ℝ)..1, g x ^ 2) + 1 := by
    have h1 := hD.mass
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    rw [integral_add (hg.const_mul _) hf, integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one]
    exact congrArg _ h1
  have h := pratt (μ := unitVol) (φ := fun n x => V (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (G := fun n x => oneBin f g (blocks T (n+1)) (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (φ' := fun x => modelRisk |g x| (f x) (1/k) (T*k)) (G' := fun x => (T:ℝ)^3 * g x ^ 2 + f x)
    (fun n => (step_measurable _ _).aestronglyMeasurable) (fun n => step_integrable _ _)
    ((hg.const_mul _).add hf)
    (fun n => ae_of_all _ fun x => integral_nonneg fun X => blockOpt_nonneg _ _ _ _ _)
    (fun n => (ae_hasDeriv hD).mono fun x hx =>
      integral_blockOpt_le hD n.succ_pos hm (floor_lt hx.1 (hN n)))
    ((block_limit hD hT hk).mono fun x hx => hx.comp (tendsto_add_atTop_nat 1))
    ((ae_hasDeriv hD).mono fun x hx =>
      (oneBin_tendsto hD hT hx.1 hx.2.2).comp (tendsto_add_atTop_nat 1)) (by
      rw [hG]
      simp only [fun n => oneBin_integral hD (hN n) (n+1)]
      exact (((scale_cube_tendsto hT).mul_const _).add_const 1).comp (tendsto_add_atTop_nat 1))
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr fun n => ?_)
  exact step_integral (V (n+1)) (hN n)

end OracleCount.SharpRisk
