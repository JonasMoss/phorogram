module

public import PhiFinite.LossOdd
public import PhiFinite.LossBend
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-! # The mean loss of a normal walk

(4.1) and (4.2) of `oracle/notes/phi-law-finite.md` for the walk with drift and for the walk with a
fixed end, for both starts. The sum at the time k of a bridge is normal with mean kx/n and variance
k - k²/n (`line_law`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- The law of a combination of the sums at two times. -/
theorem line_law {k n : ℕ} (hk : k ≤ n) (c : ℝ) :
    gaussLaw.map (fun g => psum g k - c*psum g n) =
      gaussianReal 0 (k - 2*c*k + c^2*n).toNNReal := by
  let A := Finset.range k
  let B := Finset.range n
  let Y (g : ℕ → ℝ) : ℝ := setSum A g - c*setSum B g
  have hG : IsGaussianProcess (fun (_ : ℕ) => Y) gaussLaw :=
    setSum_process.of_isGaussianProcess fun _ => ⟨{A, B},
      ContinuousLinearMap.proj (R := ℝ) ⟨A, by simp⟩ -
        c • ContinuousLinearMap.proj (R := ℝ) ⟨B, by simp⟩, fun ω => rfl⟩
  have m1 := setSum_memLp A
  have m2 : MemLp (c • setSum B) 2 gaussLaw := (setSum_memLp B).const_smul _
  have hY : MemLp Y 2 gaussLaw := m1.sub m2
  have h0 : ∫ g, Y g ∂gaussLaw = 0 := by
    simp only [Y]
    rw [integral_sub (m1.integrable one_le_two)
      (((setSum_memLp B).integrable one_le_two).const_mul c), integral_const_mul, setSum_mean,
      setSum_mean]
    ring
  have hAB : A ∩ B = A := Finset.inter_eq_left.mpr (Finset.range_mono hk)
  have hv : cov[Y, Y; gaussLaw] = k - 2*c*k + c^2*n := by
    have e : Y = setSum A - c • setSum B := rfl
    rw [e, covariance_sub_left m1 m2 (m1.sub m2), covariance_sub_right m1 m1 m2,
      covariance_sub_right m2 m1 m2, covariance_smul_left, covariance_smul_left,
      covariance_smul_right, covariance_smul_right, setSum_cov, setSum_cov, setSum_cov, setSum_cov,
      Finset.inter_comm B A, hAB, Finset.inter_self, Finset.inter_self]
    simp only [A, B, Finset.card_range]
    ring
  have h := (hG.hasGaussianLaw_eval 0).map_eq_gaussianReal
  rw [h0, ← covariance_self hY.aemeasurable, hv] at h
  exact h

/-- The mean of the positive part of a normal variable, divided by k. -/
theorem pos_term {X : (ℕ → ℝ) → ℝ} {w : ℝ≥0} (hX : Measurable X)
    (h : gaussLaw.map X = gaussianReal 0 w) (m : ℝ) {k : ℕ} (hk : 0 < k) :
    (∫ g, max 0 (m*k + X g) ∂gaussLaw) / k = posMean m (√(w:ℝ)/k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h2 : (gaussianReal 0 1).map (fun y => √(w:ℝ)*y) = gaussianReal 0 w := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp
  have h3 : ∫ g, max 0 (m*k + X g) ∂gaussLaw = ∫ x, max 0 (m*k + x) ∂gaussianReal 0 w := by
    rw [← h, integral_map hX.aemeasurable (by fun_prop)]
  rw [h3, ← h2, integral_map (by fun_prop) (by fun_prop), posMean, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have h4 : m*k + √(w:ℝ)*y = k*(m + √(w:ℝ)/k*y) := by field_simp
  rw [h4, ← mul_zero (k:ℝ), ← mul_max_of_nonneg _ _ hk'.le, mul_zero,
    mul_div_cancel_left₀ _ hk'.ne']

/-- The mean size of a sum. -/
theorem abs_mean (j : ℕ) : ∫ g, |psum g j| ∂gaussLaw ≤ √j := by
  have h1 : MemLp (fun g => psum g j) 2 gaussLaw := setSum_memLp (Finset.range j)
  have h2 : (∫ g, |psum g j| ∂gaussLaw)^2 ≤ j := by
    have h3 := gaussLaw_sum_sq (Finset.range j)
    rw [Finset.card_range] at h3
    rw [← h3]
    have h4 := variance_nonneg (fun g => |psum g j|) gaussLaw
    have h5 : MemLp (fun g => |psum g j|) 2 gaussLaw := h1.abs
    rw [variance_eq_sub h5] at h4
    simp only [Pi.pow_apply, sq_abs] at h4
    exact sub_nonneg.mp h4
  exact Real.le_sqrt_of_sq_le h2

theorem psum_integrable (j : ℕ) : Integrable (fun g => psum g j) gaussLaw :=
  (setSum_memLp (Finset.range j)).integrable one_le_two

/-! ### The walk with drift -/

theorem free_measurable (μ : ℝ) : Measurable fun (g : ℕ → ℝ) l => μ + g l := by fun_prop

/-- The law of the steps of a normal walk with drift. -/
theorem free_exch (μ : ℝ) (n : ℕ) : Exch n (gaussLaw.map fun g l => μ + g l) := by
  have hm := free_measurable μ
  refine ⟨fun σ h1 _ => ?_, fun l _ => ?_⟩
  · have m1 : Measurable fun (s : ℕ → ℝ) l => s (σ l) := by fun_prop
    rw [Measure.map_map m1 hm]
    conv_rhs => rw [← SharpCount.Mesh.gaussLaw_comp h1, Measure.map_map hm m1]
    rfl
  · rw [integrable_map_measure (measurable_pi_apply l).aestronglyMeasurable hm.aemeasurable]
    refine (integrable_const μ).add (((psum_integrable (l+1)).sub (psum_integrable l)).congr
      (ae_of_all _ fun g => ?_))
    simp [psum_succ]

theorem psum_drift (μ : ℝ) (g : ℕ → ℝ) (k : ℕ) : psum (fun l => μ + g l) k = drift μ g k :=
  (drift_eq μ g k).symm

/-- (4.1) for the drift. -/
theorem loss_sum_drift (n : ℕ) (μ : ℝ) : ∫ g, loss 0 0 (fun l => μ + g l) n ∂gaussLaw =
    ∑ k ∈ Finset.range n, (-1:ℝ)^k / (k+1) * ∫ g, max 0 (drift μ g (k+1)) ∂gaussLaw := by
  have hm := (free_measurable μ).aemeasurable (μ := gaussLaw)
  have h := (free_exch μ n).mean_loss
  rw [integral_map hm (loss_meas 0 0 n).aestronglyMeasurable] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_map hm
    (measurable_const.max (MeshExcess.psum_measurable _)).aestronglyMeasurable]
  simp only [psum_drift]
  push_cast; ring

/-- Both starts: from the alternating sum of the deviations to the mean loss. -/
theorem loss_both {T : (ℕ → ℝ) → ℕ → ℝ} (hT : Measurable T) {n : ℕ} (hn : 1 ≤ n)
    (hE : Exch n (gaussLaw.map T)) {A B : ℝ} (hA : ∀ j ≤ n, ∫ g, |psum (T g) j| ∂gaussLaw ≤ A)
    (hB : |∫ g, loss 0 0 (T g) n ∂gaussLaw - gammaTwo| ≤ B) {r : ℕ} (hr : r < 2) {m : ℝ}
    (hm : m ≤ 0) : |∫ g, loss r m (T g) n ∂gaussLaw - gammaTwo| ≤ B + 15*A/n := by
  have hA0 : 0 ≤ A := (integral_nonneg fun s => abs_nonneg _).trans (hA 0 n.zero_le)
  have hT' := hT.aemeasurable (μ := gaussLaw)
  have : IsProbabilityMeasure (gaussLaw.map T) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hT' .univ, preimage_univ, measure_univ]⟩
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · simp only [loss_floor hm]
    exact hB.trans (le_add_of_nonneg_right (by positivity))
  · have h := hE.loss_odd hn hm (A := A) fun j hj => by
      rw [integral_map hT' (abs_psum_measurable j).aestronglyMeasurable]
      exact hA j hj
    rw [integral_map hT' (loss_meas 1 m n).aestronglyMeasurable,
      integral_map hT' (loss_meas 0 0 n).aestronglyMeasurable] at h
    calc _ = |(∫ g, loss 0 0 (T g) n ∂gaussLaw - gammaTwo) +
          (∫ g, loss 1 m (T g) n ∂gaussLaw - ∫ g, loss 0 0 (T g) n ∂gaussLaw)| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hB h)

theorem root_le {n : ℕ} (hn : 1 ≤ n) : halfMean/√((n:ℝ)+1) ≤ 1/√n :=
  div_le_div₀ zero_le_one halfMean_le (Real.sqrt_pos.mpr (by exact_mod_cast hn))
    (Real.sqrt_le_sqrt (by linarith))

/-- (4.2) for the walk with drift. -/
theorem loss_mean_drift : ∃ K : ℝ, 0 < K ∧ ∀ (n r : ℕ) (μ m : ℝ), 1 ≤ n → r < 2 → m ≤ 0 →
    |∫ g, loss r m (fun l => μ + g l) n ∂gaussLaw - gammaTwo| ≤ K * (|μ| + 1 / √n) := by
  refine ⟨17, by norm_num, fun n r μ m hn hr hm => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsq : √(n:ℝ)*√n = n := Real.mul_self_sqrt hn'.le
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
  have h1 (k : ℕ) : (-1:ℝ)^k / (k+1) * ∫ g, max 0 (drift μ g (k+1)) ∂gaussLaw =
      (-1)^k * posMean μ (1/√((k:ℝ)+1)) := by
    have h2 := line_law (le_refl (k+1)) 0
    have h3 := pos_term ((MeshExcess.psum_measurable _).sub
      ((MeshExcess.psum_measurable _).const_mul 0)) h2 μ k.succ_pos
    have h4 : (0:ℝ) ≤ ((k+1 : ℕ):ℝ) - 2*0*((k+1 : ℕ):ℝ) + 0^2*((k+1 : ℕ):ℝ) := by
      simp only [mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      positivity
    rw [Real.coe_toNNReal _ h4] at h3
    simp only [zero_mul, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at h3
    have h5 : √((k+1 : ℕ):ℝ)/((k+1 : ℕ):ℝ) = 1/√((k:ℝ)+1) := by
      rw [Real.sqrt_div_self']; push_cast; rfl
    rw [h5] at h3
    rw [← h3]
    simp only [drift, Pi.sub_apply, sub_zero]
    push_cast; ring
  have hB : |∫ g, loss 0 0 (fun l => μ + g l) n ∂gaussLaw - gammaTwo| ≤ 2*|μ| + 1/√n := by
    rw [loss_sum_drift, Finset.sum_congr rfl fun k _ => h1 k]
    have h2 := alt_posMean μ root_antitone (fun k => by positivity) n
    have h3 := (gammaTwo_error n).trans (root_le hn)
    have := abs_add_le _ _ |>.trans (add_le_add h2 h3)
    rwa [sub_add_sub_cancel] at this
  have hA (j : ℕ) (hj : j ≤ n) : ∫ g, |psum (fun l => μ + g l) j| ∂gaussLaw ≤ |μ| * n + √n := by
    simp only [psum_drift, drift]
    refine (integral_mono_of_nonneg (ae_of_all _ fun g => abs_nonneg _)
      ((integrable_const (|μ| * n)).add (psum_integrable j).abs) (ae_of_all _ fun g => ?_)).trans ?_
    · refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (abs_nonneg μ)
    · refine (integral_add (integrable_const _) (psum_integrable j).abs).trans_le ?_
      simp only [integral_const, probReal_univ, one_smul]
      exact add_le_add le_rfl ((abs_mean j).trans (Real.sqrt_le_sqrt (by exact_mod_cast hj)))
  refine (loss_both (free_measurable μ) hn (free_exch μ n) hA hB hr hm).trans ?_
  have h2 : 15*(|μ| * n + √n)/n = 15*|μ| + 15*(1/√n) := by
    field_simp; linear_combination hsq
  have h3 : 0 ≤ 1/√(n:ℝ) := by positivity
  rw [h2]; linarith

/-! ### The walk with a fixed end -/

theorem psum_perm {σ : ℕ → ℕ} (h1 : Function.Injective σ) {n : ℕ} (h2 : ∀ l, n ≤ l → σ l = l)
    (g : ℕ → ℝ) : psum (fun l => g (σ l)) n = psum g n := by
  have h3 : (Finset.range n).image σ = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_)
      (by rw [Finset.card_image_of_injective _ h1])
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
    by_contra h4
    have h5 := h2 (σ l) (by simpa using h4)
    have := h1 h5
    have := Finset.mem_range.mp hl
    simp only [Finset.mem_range, not_lt] at h4
    omega
  rw [MeshExcess.psum, MeshExcess.psum]
  conv_rhs => rw [← h3, Finset.sum_image fun i _ j _ h => h1 h]

/-- The law of the steps of a bridge. -/
theorem bridge_exch (x : ℝ) (n : ℕ) : Exch n (gaussLaw.map (bridge n x)) := by
  have hm := bridge_measurable n x
  refine ⟨fun σ h1 h2 => ?_, fun l _ => ?_⟩
  · have m1 : Measurable fun (s : ℕ → ℝ) l => s (σ l) := by fun_prop
    rw [Measure.map_map m1 hm]
    conv_rhs => rw [← SharpCount.Mesh.gaussLaw_comp h1, Measure.map_map hm m1]
    congr 1
    funext g l
    simp only [Function.comp, bridge, psum_perm h1 h2]
  · rw [integrable_map_measure (measurable_pi_apply l).aestronglyMeasurable hm.aemeasurable]
    have h1 : Integrable (fun g : ℕ → ℝ => g l) gaussLaw :=
      ((psum_integrable (l+1)).sub (psum_integrable l)).congr
        (ae_of_all _ fun g => by simp [psum_succ])
    exact h1.add (((integrable_const x).sub (psum_integrable n)).div_const _)

/-- (4.1) for the fixed end. -/
theorem loss_sum (n : ℕ) (x : ℝ) : ∫ g, loss 0 0 (bridge n x g) n ∂gaussLaw =
    ∑ k ∈ Finset.range n, (-1:ℝ)^k / (k+1) *
      ∫ g, max 0 (psum (bridge n x g) (k+1)) ∂gaussLaw := by
  have hm := (bridge_measurable n x).aemeasurable (μ := gaussLaw)
  have h := (bridge_exch x n).mean_loss
  rw [integral_map hm (loss_meas 0 0 n).aestronglyMeasurable] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_map hm
    (measurable_const.max (MeshExcess.psum_measurable _)).aestronglyMeasurable]
  push_cast; ring

/-- The mean size of the sums of a bridge. -/
theorem bridge_abs {n : ℕ} (hn : 1 ≤ n) (x : ℝ) {j : ℕ} (hj : j ≤ n) :
    ∫ g, |psum (bridge n x g) j| ∂gaussLaw ≤ |x| + 2*√n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
  refine (integral_mono_of_nonneg (ae_of_all _ fun g => abs_nonneg _)
    ((integrable_const |x|).add ((psum_integrable j).abs.add (psum_integrable n).abs))
    (ae_of_all _ fun g => ?_)).trans ?_
  · dsimp only [Pi.add_apply]
    have h1 : |(j:ℝ)*((x - psum g n)/n)| ≤ |x| + |psum g n| := by
      rw [show (j:ℝ)*((x - psum g n)/n) = j/n*(x - psum g n) by ring, abs_mul,
        abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hn').mpr hj')).trans (abs_sub _ _)
    rw [bridge_psum]
    linarith [abs_add_le (psum g j) ((j:ℝ)*((x - psum g n)/n))]
  · refine (integral_add (integrable_const _)
      ((psum_integrable j).abs.add (psum_integrable n).abs)).trans_le ?_
    simp only [integral_const, probReal_univ, one_smul]
    refine add_le_add le_rfl
      ((integral_add (psum_integrable j).abs (psum_integrable n).abs).trans_le ?_)
    rw [two_mul]
    exact add_le_add ((abs_mean j).trans (Real.sqrt_le_sqrt hj')) (abs_mean n)

/-- The deviations of the bridge and of the free walk differ by a small monotone sequence. -/
theorem alt_bridge {n : ℕ} (hn : 1 ≤ n) :
    |∑ k ∈ Finset.range n, (-1)^k * √(1/((k:ℝ)+1) - 1/n) -
      ∑ k ∈ Finset.range n, (-1)^k * (1/√((k:ℝ)+1))| ≤ 2*(1/√n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  -- the difference at a = 1/(k+1)
  let D (a : ℝ) : ℝ := √a - √(a-1/n)
  have hD {a a' : ℝ} (h1 : 1/(n:ℝ) ≤ a') (h2 : a' ≤ a) : D a ≤ D a' := by
    have hb : 0 < 1/(n:ℝ) := by positivity
    have e (a : ℝ) (ha : 1/(n:ℝ) ≤ a) : D a*(√a + √(a-1/n)) = 1/n := by
      have q1 := Real.mul_self_sqrt (hb.le.trans ha)
      have q2 := Real.mul_self_sqrt (sub_nonneg.mpr ha)
      simp only [D]; linear_combination q1 - q2
    have p1 : 0 < √a' + √(a'-1/n) :=
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (hb.trans_le h1)) (Real.sqrt_nonneg _)
    have p2 : √a' + √(a'-1/n) ≤ √a + √(a-1/n) :=
      add_le_add (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt (by linarith))
    have p3 : 0 ≤ D a := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    refine le_of_mul_le_mul_right ?_ p1
    exact (mul_le_mul_of_nonneg_left p2 p3).trans_eq ((e a (h1.trans h2)).trans (e a' h1).symm)
  let q (k : ℕ) : ℝ := 1/(((min k (n-1) : ℕ):ℝ)+1)
  have hq (k : ℕ) : 1/(n:ℝ) ≤ q k := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast (by omega : min k (n-1) + 1 ≤ n)
  have h1 := alt_bdd (b := fun k => D (q k)) (B := 1/√n) (.inl fun i j hij => by
      refine hD (hq j) (one_div_le_one_div_of_le (by positivity) ?_)
      have : ((min i (n-1) : ℕ):ℝ) ≤ ((min j (n-1) : ℕ):ℝ) := by
        exact_mod_cast min_le_min_right _ hij
      linarith) (fun k => by
      have p3 : 0 ≤ D (q k) := sub_nonneg.mpr (Real.sqrt_le_sqrt (by
        have : 0 < 1/(n:ℝ) := by positivity
        linarith))
      rw [abs_of_nonneg p3]
      refine (hD le_rfl (hq k)).trans_eq ?_
      simp only [D]
      rw [sub_self, Real.sqrt_zero, sub_zero, Real.sqrt_div zero_le_one, Real.sqrt_one]) n
  have h2 : ∑ k ∈ Finset.range n, (-1)^k * √(1/((k:ℝ)+1) - 1/n) -
      ∑ k ∈ Finset.range n, (-1)^k * (1/√((k:ℝ)+1)) = -∑ k ∈ Finset.range n, (-1)^k * D (q k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h3 : min k (n-1) = k := by have := Finset.mem_range.mp hk; omega
    simp only [D, q, h3]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
  rwa [h2, abs_neg]

/-- **(4.2)**, for every x and both starts. For r = 0 the floor m ≤ 0 has no effect. -/
theorem loss_mean : ∃ K : ℝ, 0 < K ∧ ∀ (n r : ℕ) (x m : ℝ), 1 ≤ n → r < 2 → m ≤ 0 →
    |∫ g, loss r m (bridge n x g) n ∂gaussLaw - gammaTwo| ≤ K * gapErr n x := by
  refine ⟨33, by norm_num, fun n r x m hn hr hm => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsq : √(n:ℝ)*√n = n := Real.mul_self_sqrt hn'.le
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
  have h1 (k : ℕ) (hk : k < n) :
      (-1:ℝ)^k / (k+1) * ∫ g, max 0 (psum (bridge n x g) (k+1)) ∂gaussLaw =
      (-1)^k * posMean (x/n) √(1/((k:ℝ)+1) - 1/n) := by
    have hk1 : ((k+1 : ℕ):ℝ) ≤ n := by exact_mod_cast hk
    have hk0 : (0:ℝ) < ((k+1 : ℕ):ℝ) := by positivity
    have h2 := line_law (show k+1 ≤ n from hk) (((k+1 : ℕ):ℝ)/n)
    have h3 := pos_term ((MeshExcess.psum_measurable _).sub
      ((MeshExcess.psum_measurable _).const_mul _)) h2 (x/n) k.succ_pos
    have h6 : ((k+1 : ℕ):ℝ) - 2*(((k+1 : ℕ):ℝ)/n)*((k+1 : ℕ):ℝ) + (((k+1 : ℕ):ℝ)/n)^2*n =
        ((k+1 : ℕ):ℝ)^2*(1/((k:ℝ)+1) - 1/n) := by
      push_cast at hk0 ⊢; field_simp; ring
    have h7 : 0 ≤ 1/((k:ℝ)+1) - 1/n := by
      push_cast at hk1 hk0
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hk0 hk1)
    rw [h6, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) h7), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hk0.le, mul_div_cancel_left₀ _ hk0.ne'] at h3
    rw [← h3]
    have h8 (g : ℕ → ℝ) : psum (bridge n x g) (k+1) =
        x/n*((k+1 : ℕ):ℝ) + (psum g (k+1) - ((k+1 : ℕ):ℝ)/n*psum g n) := by
      rw [bridge_psum]; ring
    simp only [h8, Pi.sub_apply]
    push_cast; ring
  have hB : |∫ g, loss 0 0 (bridge n x g) n ∂gaussLaw - gammaTwo| ≤
      2*(|x|/n) + 2*(1/√n) + 1/√n := by
    rw [loss_sum, Finset.sum_congr rfl fun k hk => h1 k (Finset.mem_range.mp hk)]
    have h2 := alt_posMean (x/n) (v := fun k => √(1/((k:ℝ)+1) - 1/n)) (fun i j hij => by
      refine Real.sqrt_le_sqrt (sub_le_sub_right (one_div_le_one_div_of_le (by positivity) ?_) _)
      have : (i:ℝ) ≤ j := by exact_mod_cast hij
      linarith) (fun k => Real.sqrt_nonneg _) n
    have h3 := (gammaTwo_error n).trans (root_le hn)
    have h4 := alt_bridge hn
    have h5 : |halfMean * ∑ k ∈ Finset.range n, (-1)^k * √(1/((k:ℝ)+1) - 1/n) -
        halfMean * ∑ k ∈ Finset.range n, (-1)^k * (1/√((k:ℝ)+1))| ≤ 2*(1/√n) := by
      rw [← mul_sub, abs_mul, abs_of_pos halfMean_pos]
      exact (mul_le_of_le_one_left (abs_nonneg _) halfMean_le).trans h4
    rw [abs_div, Nat.abs_cast] at h2
    have h6 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h2 h5)) h3)
    rwa [sub_add_sub_cancel, sub_add_sub_cancel] at h6
  refine (loss_both (bridge_measurable n x) hn (bridge_exch x n)
    (fun j hj => bridge_abs hn x hj) hB hr hm).trans ?_
  have e : gapErr n x = 1/√n + |x|/n := by
    rw [gapErr, max_eq_left hn]
    field_simp
    linear_combination (-|x|) * hsq
  have h2 : 15*(|x| + 2*√n)/n = 15*(|x|/n) + 30*(1/√n) := by
    field_simp; linear_combination 30*hsq
  rw [e, h2]
  have h3 : 0 ≤ |x|/n := by positivity
  linarith

end OracleCount.PhiFinite
