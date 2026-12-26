module

public import JumpRisk.Tree.Smooth
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The rate on a unit interval

Suppose that a risk R m is at most 800 (e + (L+s)M/m) for all lines with squared error e on trees
with L pieces, where s is of size log m.

* `rate_zero`: m^{2/3} R m → 0 for one density of bounded variation. Take trees with about
  ρ m^{1/3} pieces, let m → ∞ and then ρ → 0.
* `rate_bound`: m^{2/3} R m is at most a constant times M for all densities with values and
  variation at most M, and for all m from one place on, which depends on a bound of M only. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
variable {M F : ℝ} {f g U : ℝ → ℝ} {R : ℕ → ℝ} {m : ℕ}

/-- The logarithm of the sample size. -/
def size (m : ℕ) : ℕ := Nat.log 2 m + 1

theorem le_two_pow_size (m : ℕ) : (m:ℝ) ≤ 2 ^ size m := by
  exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two m).le

theorem size_small : Tendsto (fun m : ℕ => (size m : ℝ) / (m:ℝ) ^ (1/3:ℝ)) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).add (h1.const_mul (1 / Real.log 2))
  rw [mul_zero, add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun m => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h3 : (Nat.log 2 m : ℝ) ≤ Real.log m / Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb m 2
  simp only [Function.comp_def]
  rw [Real.rpow_neg hm'.le, size, Nat.cast_add, Nat.cast_one,
    show ((m:ℝ) ^ (1/3:ℝ))⁻¹ + 1 / Real.log 2 * (Real.log m / (m:ℝ) ^ (1/3:ℝ)) =
      (Real.log m / Real.log 2 + 1) / (m:ℝ) ^ (1/3:ℝ) by ring]
  gcongr

/-- A risk that is as good as every tree. -/
def TreeRisk (M : ℝ) (g : ℝ → ℝ) (m : ℕ) (R : ℝ) : Prop := ∀ T ∈ Tree.upTo m, ∀ e : ℝ,
  Good g T 0 1 e → R ≤ 800 * (e + M / m * (T.leaves + size m))

/-- The cube root r of m. -/
theorem cube_root (hm : 0 < m) : ∃ r : ℝ, r = (m:ℝ) ^ (1/3:ℝ) ∧ 1 ≤ r ∧ (m:ℝ) = r ^ 3 ∧
    (m:ℝ) ^ (2/3:ℝ) = r ^ 2 := by
  have h0 : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨_, rfl, Real.one_le_rpow (by exact_mod_cast hm) (by norm_num), ?_, ?_⟩ <;>
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le] <;> norm_num

theorem TreeRisk.scaled {R : ℝ} (h : TreeRisk M g m R) {r : ℝ} (hr : 1 ≤ r) (hm : (m:ℝ) = r ^ 3)
    {T : Tree} (hT : (T.leaves : ℝ) ≤ m) {e : ℝ} (hg : Good g T 0 1 e) :
    r ^ 2 * R ≤ 800 * (r ^ 2 * e + M * (T.leaves / r + size m / r)) := by
  have h1 := mul_le_mul_of_nonneg_left (h T (T.mem_upTo m ((Nat.cast_le.mp hT).trans
    m.le_succ)) e hg) (sq_nonneg r)
  refine h1.trans_eq ?_
  rw [hm]
  field_simp

/-- **The limit for one density.** -/
theorem rate_zero (hM : 0 < M) (h0 : ∀ m, 0 ≤ R m) (hR : ∀ᶠ m in atTop, TreeRisk M g m (R m))
    (h : BoundedVariationOn f (Icc 0 1)) (hg : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → g x = f x) :
    Tendsto (fun m : ℕ => (m:ℝ) ^ (2/3:ℝ) * R m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro δ hδ
  obtain ⟨ρ, hρ0, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 1600 * M * ρ ≤ δ / 4 := by
    refine ⟨min (1/2) (δ / (6400 * M)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
    field_simp; norm_num
  have hε : 0 < δ * ρ ^ 2 / 12800 := by positivity
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (approx h hg (lt_min hε one_pos))
  have hr : Tendsto (fun m : ℕ => ρ * (m:ℝ) ^ (1/3:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hρ0
  have hs := size_small.const_mul (800 * M)
  rw [mul_zero] at hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hr.eventually_ge_atTop (2 ^ J₀)).and
    ((eventually_gt_atTop 0).and (hR.and (hs.eventually (ge_mem_nhds
      (by positivity : 0 < δ / 4))))))
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨h1, hm0, hT, h2⟩ := hN m hm.le
  obtain ⟨r, r1, r2, r3, r4⟩ := cube_root hm0
  rw [← r1] at h1 h2
  have hr0 : 0 < r := one_pos.trans_le r2
  obtain ⟨J, j1, j2⟩ := exists_nat_pow_near ((one_le_pow₀ one_le_two).trans h1) one_lt_two
  have hJ : J₀ ≤ J := by
    have := (pow_lt_pow_iff_right₀ one_lt_two).mp (h1.trans_lt j2)
    omega
  obtain ⟨T, t1, t2⟩ := hJ₀ J hJ
  have t3 : (T.leaves : ℝ) ≤ 2 * (ρ * r) := t1.trans (mul_le_mul
    (by linarith [min_le_right (δ * ρ ^ 2 / 12800) 1]) j1 (by positivity) two_pos.le)
  have t4 : (T.leaves : ℝ) ≤ m := by
    rw [r3]
    nlinarith [mul_le_mul_of_nonneg_right hρ1 hr0.le, mul_nonneg hr0.le (sub_nonneg.mpr r2),
      mul_nonneg (mul_nonneg hr0.le hr0.le) (sub_nonneg.mpr r2)]
  have hk : ((1/2:ℝ) ^ J) * (ρ * r) ≤ 2 := by
    have e : (1/2:ℝ) ^ J * 2 ^ J = 1 := by rw [← mul_pow]; norm_num
    have := mul_le_mul_of_nonneg_left j2.le (by positivity : 0 ≤ (1/2:ℝ) ^ J)
    rw [pow_succ] at this
    linarith
  have hk2 : ((1/2:ℝ) ^ J * (ρ * r)) ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (by positivity) hk 2).trans_eq (by norm_num)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (h0 m)), r4]
  refine (hT.scaled r2 r3 t4 (t2.mono (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (by positivity)))).trans_lt ?_
  have b1 : 800 * (r ^ 2 * (δ * ρ ^ 2 / 12800 * ((1/2) ^ J) ^ 2)) ≤ δ / 4 := by
    have := mul_le_mul_of_nonneg_left hk2 (by positivity : 0 ≤ δ / 16)
    linarith
  have b2 : 800 * M * (T.leaves / r) ≤ δ / 4 := by
    refine le_trans ?_ hρ2
    rw [show 1600 * M * ρ = 800 * M * (2 * (ρ * r) / r) by field_simp; norm_num]
    gcongr
  linarith

/-- **A bound for all densities.** -/
theorem rate_bound (hM : 0 < M) (hF : M ≤ F) {R : ℝ} (hR : TreeRisk M g m R) (hm : 0 < m)
    (h1 : 5 + 4 * F ≤ (m:ℝ) ^ (1/3:ℝ)) (h2 : (size m : ℝ) / (m:ℝ) ^ (1/3:ℝ) ≤ 1)
    (h : Ctrl f U) (hU : U 1 - U 0 ≤ M) (hg : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → g x = f x) :
    (m:ℝ) ^ (2/3:ℝ) * R ≤ 800 * (11 + 8 * F) * M := by
  obtain ⟨r, r1, r2, r3, r4⟩ := cube_root hm
  rw [← r1] at h1 h2
  have hr0 : 0 < r := one_pos.trans_le r2
  obtain ⟨J, j1, j2⟩ := exists_nat_pow_near r2 one_lt_two
  obtain ⟨T, t1, t2⟩ := rounds_exists h hg (e₀ := M / m) (by rw [r3]; positivity) J 0 1 le_rfl
    one_pos (zero_add _).le
  have h3 : √(1 / 2 ^ J / (M / m)) ≤ r * ((1 + M) / M) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h4 : 1 / (2:ℝ) ^ J ≤ 2 / r := by
      rw [div_le_div_iff₀ (by positivity) hr0, one_mul, ← pow_succ']; exact j2.le
    calc 1 / 2 ^ J / (M / m) ≤ 2 / r / (M / m) := by gcongr
      _ = r ^ 2 * (2 * M / M ^ 2) := by rw [r3]; field_simp
      _ ≤ r ^ 2 * ((1 + M) ^ 2 / M ^ 2) := by gcongr; nlinarith
      _ = _ := by ring
  have t3 : (T.leaves : ℝ) ≤ (5 + 4 * F) * r := by
    rw [zero_add] at t1
    calc (T.leaves : ℝ) ≤ 2 ^ J + 4 * (U 1 - U 0) * √(1 / 2 ^ J / (M / m)) := t1
      _ ≤ r + 4 * M * (r * ((1 + M) / M)) := by gcongr
      _ = (5 + 4 * M) * r := by field_simp; ring
      _ ≤ _ := by gcongr
  have t4 : (T.leaves : ℝ) ≤ m := by
    refine t3.trans ((mul_le_mul_of_nonneg_right h1 hr0.le).trans ?_)
    rw [r3, pow_succ, sq]
    exact le_mul_of_one_le_right (by positivity) r2
  rw [r4]
  refine (hR.scaled r2 r3 t4 t2).trans ?_
  have e1 : r ^ 2 * (M / m * T.leaves) = M * (T.leaves / r) := by rw [r3]; field_simp
  have h5 : (T.leaves : ℝ) / r ≤ 5 + 4 * F := (div_le_iff₀ hr0).mpr t3
  rw [e1, ← mul_add, mul_assoc 800, mul_comm (11 + 8 * F) M]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hM.le) (by norm_num)
  linarith

end OracleCount.JumpRisk
