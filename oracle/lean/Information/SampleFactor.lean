module

public import Information.BestFixed
public import Count.Histogram

@[expose] public section

/-! # What hindsight is worth in observations

`sample_factor`: a partition fixed before the data needs about 3/(4 C^{3/2}) times as many
observations to do as well as the best partition for the sample. -/

open MeasureTheory Set Filter
open scoped Topology
namespace OracleCount.Information
open GeneralPilot SharpRisk
noncomputable section
variable {f : ℝ → ℝ} {n m : ℕ}

/-- The least N ≥ 1 at which the best partition fixed before the data has, with N observations, at
most the mean loss of the best partition chosen after seeing n observations. -/
def sampleNeeded (f : ℝ → ℝ) (n : ℕ) : ℕ :=
  sInf {N | 0 < N ∧ fixedRisk f N ≤ ∫ X, oracleLoss f X ∂sampleLaw f n}

theorem scaled_zero {u : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * u n) atTop (𝓝 a)) : Tendsto u atTop (𝓝 0) := by
  have h1 := h.div_atTop ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp
    tendsto_natCast_atTop_atTop)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := by positivity
  simp only [Function.comp]
  field_simp

theorem scaled_pos {u : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * u n) atTop (𝓝 a)) : ∀ᶠ n in atTop, 0 < u n := by
  filter_upwards [h.eventually (lt_mem_nhds ha)] with n hn
  exact pos_of_mul_pos_right hn (by positivity)

private theorem swap {p q u v : ℝ} (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v)
    (h : u ≤ v) : ((p^(2/3:ℝ) * u) / (q^(2/3:ℝ) * v))^(3/2:ℝ) ≤ p/q := by
  have h1 : (p^(2/3:ℝ) * u) / (q^(2/3:ℝ) * v) ≤ (p/q)^(2/3:ℝ) := by
    rw [Real.div_rpow hp.le hq.le, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < p^(2/3:ℝ) * q^(2/3:ℝ) := by positivity
    nlinarith
  refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans_eq ?_
  rw [← Real.rpow_mul (by positivity)]; norm_num

private theorem swap' {p q u v : ℝ} (hp : 0 < p) (hq : 0 < q) (hv : 0 < v)
    (h : v ≤ u) : p/q ≤ ((p^(2/3:ℝ) * u) / (q^(2/3:ℝ) * v))^(3/2:ℝ) := by
  have h1 : (p/q)^(2/3:ℝ) ≤ (p^(2/3:ℝ) * u) / (q^(2/3:ℝ) * v) := by
    rw [Real.div_rpow hp.le hq.le, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < p^(2/3:ℝ) * q^(2/3:ℝ) := by positivity
    nlinarith
  refine Eq.trans_le ?_ (Real.rpow_le_rpow (by positivity) h1 (by norm_num))
  rw [← Real.rpow_mul (by positivity)]; norm_num

/-- Inversion of two risks of order n^{-2/3}. -/
theorem invert {u v : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * u n) atTop (𝓝 a))
    (hv : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * v n) atTop (𝓝 b))
    (hanti : ∀ n m, 0 < n → n ≤ m → u m ≤ u n) :
    (∀ᶠ n in atTop, IsLeast {N | 0 < N ∧ u N ≤ v n} (sInf {N | 0 < N ∧ u N ≤ v n})) ∧
    Tendsto (fun n : ℕ => (sInf {N | 0 < N ∧ u N ≤ v n} : ℕ) / (n:ℝ)) atTop
      (𝓝 ((a/b)^(3/2:ℝ))) := by
  set N : ℕ → ℕ := fun n => sInf {N | 0 < N ∧ u N ≤ v n} with hN
  have hu0 := scaled_zero hu
  have hv0 := scaled_zero hv
  have hup (k : ℕ) (hk : 0 < k) : 0 < u k := by
    obtain ⟨m, h1, h2⟩ := ((scaled_pos ha hu).and (eventually_ge_atTop k)).exists
    exact h1.trans_le (hanti k m hk h2)
  have hleast : ∀ᶠ n in atTop, IsLeast {N | 0 < N ∧ u N ≤ v n} (N n) := by
    filter_upwards [scaled_pos hb hv] with n hn
    obtain ⟨m, h1, h2⟩ := ((hu0.eventually (gt_mem_nhds hn)).and (eventually_gt_atTop 0)).exists
    exact ⟨Nat.sInf_mem (s := {N | 0 < N ∧ u N ≤ v n}) ⟨m, h2, h1.le⟩, fun k hk => Nat.sInf_le hk⟩
  have hNt : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [hleast, hv0.eventually (gt_mem_nhds (hup (K+1) K.succ_pos))] with n h1 h2
    by_contra! h3
    exact ((h1.1.2.trans_lt h2).trans_le (hanti _ _ h1.1.1 (by omega))).false
  have hN1 : Tendsto (fun n => N n - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hNt
  have hr {w : ℕ → ℕ} (hw : Tendsto w atTop atTop) :
      Tendsto (fun n : ℕ => (((w n:ℕ):ℝ)^(2/3:ℝ) * u (w n) / ((n:ℝ)^(2/3:ℝ) * v n))^(3/2:ℝ))
        atTop (𝓝 ((a/b)^(3/2:ℝ))) :=
    ((hu.comp hw).div hv hb.ne').rpow_const (Or.inr (by norm_num))
  refine ⟨hleast, ?_⟩
  have h1 : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 := (hr hN1).add h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hr hNt) h2 ?_ ?_ <;>
    filter_upwards [hleast, scaled_pos hb hv, eventually_gt_atTop 0,
      hNt.eventually_ge_atTop 2] with n h3 h4 hn h5
  · have hn' : (0:ℝ) < n := by exact_mod_cast hn
    exact swap (by exact_mod_cast h3.1.1) hn' (hup _ h3.1.1) h4 h3.1.2
  · have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h6 : 0 < N n - 1 := by omega
    have h7 : v n ≤ u (N n - 1) := by
      by_contra! h7
      have := h3.2 (show N n - 1 ∈ _ from ⟨h6, h7.le⟩)
      omega
    have h6' : (0:ℝ) < (N n - 1 : ℕ) := by exact_mod_cast h6
    have h8 := swap' h6' hn' h4 h7
    have h9 : ((N n:ℕ):ℝ)/n = ((N n - 1 : ℕ):ℝ)/n + 1/n := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    change ((N n:ℕ):ℝ)/n ≤ _
    rw [h9]
    linarith

theorem factor_eq {C J : ℝ} (hC : 0 < C) (hJ : 0 < J) :
    (classicalK * J / (C * J))^(3/2:ℝ) = 3 / (4 * C^(3/2:ℝ)) := by
  have h6 : ((6:ℝ)^(1/3:ℝ))^3 = 6 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]; norm_num
  have hK : 0 < classicalK := by unfold classicalK; positivity
  have h1 : (classicalK^(3/2:ℝ))^2 = (3/4)^2 := by
    rw [← Real.rpow_mul_natCast hK.le, show (3/2:ℝ)*(2:ℕ) = (3:ℕ) by norm_num, Real.rpow_natCast,
      classicalK, div_pow, mul_pow, h6]
    norm_num
  have h2 : classicalK^(3/2:ℝ) = 3/4 :=
    (sq_eq_sq₀ (by positivity) (by norm_num)).1 h1
  rw [mul_div_mul_right _ _ hJ.ne', Real.div_rpow hK.le hC.le, h2]
  field_simp

/-- **Hindsight in observations.** Let f ∈ H¹[0,1] be a density that is not uniform. For large n
there is a least N ≥ 1 at which the best partition fixed before the data does as well with N
observations as the best partition for the sample does with n. It satisfies
N/n → 3/(4 C^{3/2}), the same for all f, and the limit is greater than one. -/
theorem sample_factor (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    (∀ᶠ n in atTop, IsLeast {N | 0 < N ∧ fixedRisk f N ≤ ∫ X, oracleLoss f X ∂sampleLaw f n}
      (sampleNeeded f n)) ∧
    Tendsto (fun n : ℕ => (sampleNeeded f n : ℝ) / n) atTop (𝓝 (3 / (4 * sharpC^(3/2:ℝ)))) ∧
    1 < 3 / (4 * sharpC^(3/2:ℝ)) := by
  have hJ := J_pos hf hne
  have hK : 0 < classicalK := by unfold classicalK; positivity
  obtain ⟨h1, h2⟩ := invert (mul_pos hK hJ) (mul_pos sharpC_pos hJ) (fixed_tendsto hf)
    (oracle_tendsto hf) fun n m hn hnm => fixedRisk_anti hf hn hnm
  rw [factor_eq sharpC_pos hJ] at h2
  refine ⟨h1, h2, ?_⟩
  rw [← factor_eq sharpC_pos one_pos, mul_one, mul_one]
  exact Real.one_lt_rpow ((one_lt_div sharpC_pos).2 constant_gap) (by norm_num)

/-- The ratio of the two limits is the same for all densities. -/
theorem fixed_ratio (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    Tendsto (fun n : ℕ => (∫ X, oracleLoss f X ∂sampleLaw f n) / fixedRisk f n) atTop
      (𝓝 (sharpC / classicalK)) := by
  have hJ := J_pos hf hne
  have hK : 0 < classicalK := by unfold classicalK; positivity
  have h := (oracle_tendsto hf).div (fixed_tendsto hf) (mul_pos hK hJ).ne'
  change Tendsto _ _ (𝓝 (sharpC * _ / (classicalK * _))) at h
  rw [mul_div_mul_right _ _ hJ.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_mul_left _ _ (by positivity)

/-- The hypotheses hold for f(x) = 1/2 + x. -/
theorem sample_factor_linear : Tendsto (fun n : ℕ => (sampleNeeded density n : ℝ) / n) atTop
    (𝓝 (3 / (4 * sharpC^(3/2:ℝ)))) :=
  (sample_factor density_h1 ⟨0, by simp, by norm_num [density]⟩).2.1

end
end OracleCount.Information
