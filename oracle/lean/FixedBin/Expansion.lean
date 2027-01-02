module

public import FixedBin.Geometry
public import FixedBin.Scale
public import FixedBin.Empirical
public import Penalised.EmpiricalKMT
import Mathlib.Tactic

/-! Deterministic comparisons for oracle/note/fixed-bin/README.md,
“Proof order and local tools”. The exact quadratic score leaves only one mass-error
square. The height lower bound follows from conservation of total mass. -/

open Set Real Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

def noise (W : ℝ≥0 → ℝ) (s : ℝ) := slope s * Penalised.bridgeAt W (F s)

def J {n : ℕ} (X : Fin n → ℝ) (t : ℝ) := √(n:ℝ) * (empirical X t - 65/64)

private theorem slope_eq {s : ℝ} (hs : s ∈ cuts) :
    slope s / 2 = F s / s - (1-F s)/(1-s) := by
  have hs₀ : 0 < s := by linarith [hs.1]
  have hs₁ : 0 < 1-s := by linarith [hs.2]
  unfold slope F V
  field_simp
  ring

private theorem height_upper {p q t s : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
    (ht : 1/10 ≤ t) (hs : 1/10 ≤ s) :
    |p/t - q/s| ≤ 10*|p-q| + 100*|t-s| := by
  have ht₀ : 0 < t := by linarith
  have hs₀ : 0 < s := by linarith
  have h : p/t - q/s = (p-q)/t + q*(s-t)/(t*s) := by field_simp; ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos ht₀, div_le_iff₀ ht₀]
    linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (p-q))]
  · rw [abs_div, abs_mul, abs_of_nonneg hq.1, abs_of_pos (mul_pos ht₀ hs₀),
      abs_sub_comm s t, div_le_iff₀ (mul_pos ht₀ hs₀)]
    have hts : 1/100 ≤ t*s := by nlinarith [mul_le_mul ht hs (by norm_num) ht₀.le]
    linarith [mul_le_mul_of_nonneg_right hq.2 (abs_nonneg (t-s)),
      mul_le_mul_of_nonneg_right hts (abs_nonneg (t-s))]

theorem heights_bounds {n : ℕ} (X : Fin n → ℝ) {s t : ℝ} (hs : s ∈ cuts) (ht : t ∈ cuts) :
    |t-s| / 8 ≤ ‖fittedHeights X t - heights (F s) s‖ ∧
    ‖fittedHeights X t - heights (F s) s‖ ≤ 200 * (|t-s| + |leftCDF X t - F t|) := by
  have ht₀ : 0 < t := by linarith [ht.1]
  have ht₁ : 0 < 1-t := by linarith [ht.2]
  let p := leftCDF X t
  let l := p/t - F s/s
  let r := (1-p)/(1-t) - (1-F s)/(1-s)
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, fittedHeights, heights]
  constructor
  · have hm : (s-t) * (slope s/2) = t*l + (1-t)*r := by
      have hs₀ : 0 < s := by linarith [hs.1]
      have hs₁ : 0 < 1-s := by linarith [hs.2]
      rw [slope_eq hs]
      unfold l r
      field_simp
      ring
    have hb : 1/8 ≤ |slope s/2| := by linarith [neg_le_abs (slope s/2), (slope_bounds hs).2]
    calc
      _ = |s-t| * (1/8) := by rw [abs_sub_comm]; ring
      _ ≤ |s-t| * |slope s/2| := by gcongr
      _ = |t*l + (1-t)*r| := by rw [← abs_mul, hm]
      _ ≤ |t*l| + |(1-t)*r| := abs_add_le _ _
      _ = t*|l| + (1-t)*|r| := by rw [abs_mul, abs_mul, abs_of_pos ht₀, abs_of_pos ht₁]
      _ ≤ t*max |l| |r| + (1-t)*max |l| |r| := by
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₀.le)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht₁.le)
      _ = max |l| |r| := by ring
  · have he := (abs_sub_le p (F t) (F s)).trans
      (add_le_add (le_refl _) (F_sub_bounds (cuts_unit hs) (cuts_unit ht)).2)
    have h : 10*|p-F s| + 100*|t-s| ≤ 200*(|t-s| + |p-F t|) := by
      linarith [abs_nonneg (t-s), abs_nonneg (p-F t)]
    refine max_le ((height_upper (F_mem hs) ht.1 hs.1).trans h) ?_
    have hq : 1-F s ∈ Icc (0:ℝ) 1 := by
      constructor <;> linarith [(F_mem hs).1, (F_mem hs).2]
    have hr := height_upper (p := 1-p) (s := 1-s) (t := 1-t) hq
      (by linarith [ht.2]) (by linarith [hs.2])
    rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, abs_sub_comm (F s) p, abs_sub_comm s t] at hr
    exact hr.trans h

private theorem score_identity (p : ℝ) {t : ℝ} (ht : t ∈ cuts) :
    score p t - M t = slope t * (p-F t) + (p-F t)^2/(t*(1-t)) := by
  have h₀ : 0 < t := by linarith [ht.1]
  have h₁ : 0 < 1-t := by linarith [ht.2]
  have hd := slope_eq ht
  rw [show slope t = 2 * (F t/t - (1-F t)/(1-t)) by linarith]
  unfold M score
  field_simp
  ring

private theorem bridge_bound {W : ℝ≥0 → ℝ} {K : ℝ}
    (hW : ∀ t : ℝ≥0, (t:ℝ) ≤ 1 → |W t| ≤ K) {s : ℝ} (hs : s ∈ cuts) :
    |Penalised.bridgeAt W (F s)| ≤ 2*K := by
  obtain ⟨h₀, h₁⟩ := F_mem hs
  have hu := hW (F s).toNNReal (by rwa [Real.coe_toNNReal _ h₀])
  have hw := hW 1 (by simp)
  unfold Penalised.bridgeAt
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h₀]
  linarith [mul_le_of_le_one_left (abs_nonneg (W 1)) h₁]

private theorem mass_control {N e B U K : ℝ} (hN : 0 < N)
    (hB : |B| ≤ 2*K) (he : |N^2*e - N*B| ≤ U) (hU : U ≤ N) :
    |N*e| ≤ 2*K+1 := by
  have he' : N * |N*e-B| ≤ U := by
    rw [← abs_of_pos hN, ← abs_mul]
    convert he using 1
    congr 1
    rw [abs_of_pos hN]
    ring
  have hsmall : |N*e-B| ≤ 1 := by
    apply le_of_mul_le_mul_left _ hN
    simpa using he'.trans hU
  have h := abs_sub_le (N*e) B 0
  rw [sub_zero, sub_zero] at h
  linarith

/-- On a bounded path the count coupling bounds the mass error at the root-n rate. -/
theorem kmt_mass_bound {n : ℕ} (hn : 1 ≤ n) {X : Fin n → ℝ} {W : ℝ≥0 → ℝ}
    {K U : ℝ} (hW : ∀ t : ℝ≥0, (t:ℝ) ≤ 1 → |W t| ≤ K)
    {t : ℝ} (ht : t ∈ cuts)
    (he : |(n:ℝ)*(leftCDF X t - F t) - √(n:ℝ)*Penalised.bridgeAt W (F t)| ≤ U)
    (hU : U ≤ √(n:ℝ)) :
    |leftCDF X t - F t| ≤ (2*K+1) / √(n:ℝ) := by
  have hN : 0 < √(n:ℝ) := by positivity
  nth_rw 1 [← Real.sq_sqrt (Nat.cast_nonneg n)] at he
  have hb := mass_control hN (bridge_bound hW ht) he hU
  rw [abs_mul, abs_of_pos hN, mul_comm] at hb
  exact (le_div_iff₀ hN).mpr hb

/-- Write N = √n, e for the mass error, B for the bridge and U for the
allowed count error. A single quadratic expansion is uniform in the cut. -/
private theorem score_control {N e B D U K q r a : ℝ}
    (hN : 0 < N) (hU : 0 ≤ U) (hK : 0 < K)
    (hB : |B| ≤ 2*K) (hD : |D| ≤ 2) (hq : 1/100 ≤ q)
    (hr : r ≤ 1) (he : |N^2*e - N*B| ≤ U)
    (h₁ : U + (2*K+1) ≤ r*N) (h₂ : 2*U + 100*(2*K+1)^2 ≤ a*r*N) :
    |e| ≤ r ∧ |D*(N*e-B) + N*(e^2/q)| ≤ a*r := by
  have hb := mass_control hN hB he (by linarith [mul_le_of_le_one_left hN.le hr])
  constructor
  · apply le_of_mul_le_mul_left _ hN
    rw [abs_mul, abs_of_pos hN] at hb
    linarith
  · apply le_of_mul_le_mul_left _ hN
    have heq : N * (D*(N*e-B) + N*(e^2/q)) = D * (N^2*e-N*B) + (N*e)^2/q := by ring
    rw [← abs_of_pos hN, ← abs_mul, abs_of_pos hN, heq]
    refine (abs_add_le _ _).trans ?_
    have hq₀ : 0 < q := by linarith
    have hb' : |(N*e)^2/q| ≤ 100*(2*K+1)^2 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hq₀]
      have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at h
      linarith [mul_le_mul_of_nonneg_left hq (sq_nonneg (2*K+1))]
    rw [abs_mul]
    linarith [mul_le_mul hD he (abs_nonneg _) (by norm_num)]

private theorem absorb {r a C z : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (ha : 0 < a) (hc : C*√r ≤ a) (hz : 0 ≤ z) :
    a*r + C*z ≤ √r * (a + a*(z/r)) := by
  rw [mul_add]
  apply add_le_add
  · have h : √r ≤ 1 := by simpa using Real.sqrt_le_sqrt hr'
    have h' : r ≤ √r := by
      linarith [mul_le_of_le_one_right (Real.sqrt_nonneg r) h, Real.sq_sqrt hr.le]
    rw [mul_comm _ a]
    gcongr
  · have h : C*r ≤ √r*a := by
      linarith [mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg r),
        show C*√r*√r = C*r by rw [mul_assoc, Real.mul_self_sqrt hr.le]]
    rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hr]
    linarith [mul_le_mul_of_nonneg_right h hz]

/-- A bounded Brownian path and the count approximation imply local comparisons
at both centers, with a common sample size threshold for every cut and path. -/
theorem expansion {A K a : ℝ} (hA : 0 < A) (hK : 0 < K) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (W : ℝ≥0 → ℝ),
      (∀ t : ℝ≥0, (t:ℝ) ≤ 1 → |W t| ≤ K) →
      (∀ t ∈ cuts, |(n:ℝ)*(leftCDF X t-F t) - √(n:ℝ)*Penalised.bridgeAt W (F t)|
        ≤ A * log n) →
      ∀ s : ℝ, s = first ∨ s = second → ∀ t ∈ cuts,
      let r := scale n (order s)
      |leftCDF X t - F t| ≤ r ∧
      |J X t - noise W s + √(n:ℝ) * (65/64 - M t) -
        slope t * (W (F t).toNNReal - W (F s).toNNReal)| ≤
        √r * (a + a * (|F t - F s| / r)) := by
  obtain ⟨L, hL, hlip⟩ := slope_lip
  let C := 2*K*L + 2*K
  let good (n m : ℕ) : Prop :=
    let r := scale n m
    r ≤ 1 ∧ A * log n + (2*K+1) ≤ r*√(n:ℝ) ∧
      2*(A * log n) + 100*(2*K+1)^2 ≤ a*r*√(n:ℝ) ∧ C*√r ≤ a
  have eventual (m : ℕ) (hm : 2 ≤ m) : ∀ᶠ n in atTop, good n m := by
    filter_upwards [(scale_zero hm).eventually (gt_mem_nhds zero_lt_one),
      small_log hm A (2*K+1) zero_lt_one, small_log hm (2*A) (100*(2*K+1)^2) ha,
      ((scale_zero hm).sqrt.const_mul C).eventually
        (gt_mem_nhds (show C * √0 < a by simpa using ha))] with n hr h₁ h₂ hc
    exact ⟨hr.le, by simpa using h₁, by rw [← mul_assoc]; exact h₂, hc.le⟩
  filter_upwards [eventually_ge_atTop 1, eventual 2 le_rfl, eventual 4 (by decide)]
    with n hn h₂ h₄ X W hW hk s hs t ht
  have hg : good n (order s) := by unfold order; split <;> assumption
  obtain ⟨hr', hsmall, hsq, hc⟩ := hg
  let r := scale n (order s)
  have hr : 0 < r := scale_pos hn _
  have hN : 0 < √(n:ℝ) := by positivity
  have hD : |slope t| ≤ 2 := abs_le.mpr ⟨(slope_bounds ht).1, by linarith [(slope_bounds ht).2]⟩
  have hq : 1/100 ≤ t*(1-t) := by
    have h₁ : 1/10 ≤ 1-t := by linarith [ht.2]
    linarith [mul_le_mul ht.1 h₁ (by norm_num) (by linarith [ht.1])]
  have he := hk t ht
  nth_rw 1 [← Real.sq_sqrt (Nat.cast_nonneg n)] at he
  obtain ⟨herr, hscore⟩ := score_control hN (mul_nonneg hA.le (Real.log_natCast_nonneg n))
    hK (bridge_bound hW ht) hD hq hr' he hsmall hsq
  refine ⟨herr, ?_⟩
  let z := |F t-F s|
  have hchange : |(slope t-slope s) * Penalised.bridgeAt W (F s) -
      slope t * ((F t-F s) * W 1)| ≤ C*z := by
    have hleft := mul_le_mul (hlip s (center_mem hs) t ht)
      (bridge_bound hW (center_mem hs)) (abs_nonneg _) (by positivity)
    have hright := mul_le_mul hD
      (mul_le_mul_of_nonneg_left (hW 1 (by simp)) (abs_nonneg (F t-F s)))
      (by positivity) (by norm_num)
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul]
    unfold C z
    linarith
  refine le_trans ?_ (absorb hr hr' ha hc (abs_nonneg (F t-F s)))
  refine le_trans ?_ (add_le_add hscore hchange)
  refine le_trans ?_ (abs_add_le _ _)
  apply le_of_eq
  congr 1
  have heq := score_identity (leftCDF X t) ht
  unfold J empirical noise
  rw [show score (leftCDF X t) t = _ from sub_eq_iff_eq_add.mp heq]
  unfold Penalised.bridgeAt
  ring

end OracleCount.FixedBin
