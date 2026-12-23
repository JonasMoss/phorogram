module

public import CountClt.LimitUnits
public import CountClt.LimitTilt
public import SharpRisk.BlockCounts
public import AlmostSure.RegProb
import Mathlib.Tactic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # The counts of the window are Gaussian in the limit

The window [u,v) has k cells of equal length. The centred counts, divided by one common factor,
converge jointly to k independent standard normal variables. This is the central limit theorem for
sums of n functions of one observation, as for `cellVec_tendsto` in the sharp risk. The density f
is replaced by its extension beyond [0,1], which has the same law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot SharpRisk SharpCount SharpCount.Mesh OracleCount.AlmostSure

variable {f g : ℝ → ℝ} {L : ℝ} {u v : ℕ → ℝ} {n k : ℕ}

/-- The knots of the k equal cells of [a,b]. -/
def winNode (a b : ℝ) (k i : ℕ) : ℝ := a + i*((b-a)/k)

theorem winNode_mono {a b : ℝ} (h : a ≤ b) (k : ℕ) : Monotone (winNode a b k) := fun i j hij => by
  have h1 : (i:ℝ) ≤ j := by exact_mod_cast hij
  have h2 : 0 ≤ (b-a)/k := div_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg k)
  unfold winNode; gcongr

theorem winNode_zero (a b : ℝ) (k : ℕ) : winNode a b k 0 = a := by simp [winNode]

theorem winNode_last (a b : ℝ) (hk : 0 < k) : winNode a b k k = b := by
  unfold winNode; field_simp; ring

theorem winNode_step (a b : ℝ) (k i : ℕ) :
    winNode a b k (i+1) - winNode a b k i = (b-a)/k := by unfold winNode; push_cast; ring

theorem winNode_mem {a b : ℝ} (h : a ≤ b) {i : ℕ} (hi : i ≤ k) : winNode a b k i ∈ Icc a b := by
  have hm := winNode_mono h k
  have h1 := hm (Nat.zero_le i)
  have h2 := hm hi
  rw [winNode_zero] at h1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl := Nat.le_zero.mp hi
    rw [winNode_zero]; exact ⟨le_rfl, h⟩
  · rw [winNode_last a b hk] at h2; exact ⟨h1, h2⟩

/-- Probabilities do not see the extension. -/
theorem prim_ext_sub (hf : Continuous f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    prim (ext f) b - prim (ext f) a = ∫ x in a..b, f x := by
  have h1 : Continuous (ext f) := hf.comp (by fun_prop)
  rw [prim_sub h1]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  exact ext_eq ⟨ha.trans hx.1, hx.2.trans hb⟩

/-- The common factor of the counts. -/
def winScale (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (k : ℕ) : ℝ := (√(n*(∫ x in a..b, f x)/k))⁻¹

theorem winNoise_eq (hf : Continuous f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (X : Fin n → ℝ) {i : ℕ} (hi : i < k) : winNoise f g n a b k (draw n X) i =
      SignType.sign (g a) * winScale f n a b k *
        (n*massErr (ext f) X (winNode a b k i) (winNode a b k (i+1))) := by
  have h1 := winNode_mem hab hi.le
  have h2 := winNode_mem hab (Nat.succ_le_of_lt hi)
  have h3 := prim_ext_sub hf (ha.trans h1.1) (winNode_mono hab k (Nat.le_succ i)) (h2.2.trans hb)
  have h4 := cnt_draw n X (winNode a b k i) (winNode a b k (i+1))
  rw [Nat.succ_eq_add_one] at h3
  rw [massErr, mul_sub, ← h4, h3, winNoise, winScale]
  simp only [winNode, Nat.cast_add, Nat.cast_one]
  rw [div_eq_mul_inv]
  ring

/-- The counts of the cells as a vector. -/
def winVec (f g : ℝ → ℝ) (n : ℕ) (a b : ℝ) (k : ℕ) (X : Fin n → ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun l : Fin k => winNoise f g n a b k (draw n X) l

theorem winVec_measurable (f g : ℝ → ℝ) (n : ℕ) (a b : ℝ) (k : ℕ) :
    Measurable (winVec f g n a b k) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun l => ?_)
  exact (((cnt_draw_measurable n _ _).sub_const _).const_mul _).div_const _

theorem winVec_inner (hf : Continuous f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (X : Fin n → ℝ) (t : EuclideanSpace ℝ (Fin k)) : ⟪winVec f g n a b k X, t⟫ =
      ∑ i, SignType.sign (g a) * winScale f n a b k *
        cellLin (ext f) (winNode a b k) (fun l => t l) (X i) := by
  rw [← Finset.mul_sum, cellLin_sum, Finset.mul_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [winVec, RCLike.inner_apply, conj_trivial, winNoise_eq hf ha hab hb X l.isLt]
  ring

/-! ### The variance -/

theorem WinSeq.cell_prob (h : Smooth f g) (hs : WinSeq f g L u v) {l : ℕ} (hl : l < k) :
    Tendsto (fun n => k*cellProb (ext f) (winNode (u n) (v n) k) l/∫ x in (u n)..(v n), f x)
      atTop (𝓝 1) ∧
    Tendsto (fun n => cellProb (ext f) (winNode (u n) (v n) k) l) atTop (𝓝 0) := by
  have hk : (0:ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt hl
  have hw (n) := sub_pos.mpr (hs.lt n)
  have m1 (n) := winNode_mem (hs.lt n).le hl.le
  have m2 (n) := winNode_mem (hs.lt n).le (Nat.succ_le_of_lt hl)
  have hd (n) := winNode_step (u n) (v n) k l
  have e1 (n) : cellProb (ext f) (winNode (u n) (v n) k) l =
      ∫ x in (winNode (u n) (v n) k l)..(winNode (u n) (v n) k (l+1)), f x :=
    prim_ext_sub h.cont ((hs.low n).trans (m1 n).1)
      (winNode_mono (hs.lt n).le k (Nat.le_succ l)) ((m2 n).2.trans (hs.high n))
  have h1 := hs.piece_ratio h (fun n => (m1 n).1)
    (fun n => by have := hd n; have := div_pos (hw n) hk; linarith) (fun n => (m2 n).2)
  have h2 := hs.piece_ratio h (fun _ => le_rfl) hs.lt fun _ => le_rfl
  have hf (n) := h.pos (hs.mem_left n)
  constructor
  · have h3 := h1.div h2 one_ne_zero
    rw [div_one] at h3
    refine h3.congr fun n => ?_
    have := (hf n).ne'; have := (hw n).ne'
    simp only [Pi.div_apply]
    rw [e1, hd, div_div_eq_mul_div, mul_div_assoc]
    field_simp
  · obtain ⟨s, c, C, -, hc, hC, hb⟩ := h.bounds
    have h3 : Tendsto (fun n => f (u n)*((v n - u n)/k)) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n => C*((v n - u n)/k)) (fun n => ?_) (fun n => ?_) ?_
      · exact mul_nonneg (hf n).le (div_nonneg (hw n).le hk.le)
      · exact mul_le_mul_of_nonneg_right (hb _ (hs.mem_left n)).2.1 (div_nonneg (hw n).le hk.le)
      · simpa using ((hs.width h).div_const (k:ℝ)).const_mul C
    have h4 := h1.mul h3
    rw [mul_zero] at h4
    refine h4.congr fun n => ?_
    have := (hf n).ne'; have := (hw n).ne'
    rw [e1, hd]
    field_simp

theorem WinSeq.mass_pos (h : Smooth f g) (hs : WinSeq f g L u v) (n : ℕ) :
    0 < ∫ x in (u n)..(v n), f x :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (h.cont.intervalIntegrable _ _)
    (fun _ hx => h.pos (hs.sub n (Ioo_subset_Icc_self hx))) (hs.lt n)

theorem Smooth.sign_sq (h : Smooth f g) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ((SignType.sign (g x) : ℝ))^2 = 1 := by
  rcases lt_or_gt_of_ne (h.ne hx) with h1 | h1
  · simp [sign_neg h1]
  · simp [sign_pos h1]

theorem WinSeq.var_tendsto (h : Smooth f g) (hs : WinSeq f g L u v) (hk : 0 < k)
    (t : Fin k → ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*∫ x, (SignType.sign (g (u n)) * winScale f n (u n) (v n) k *
      cellLin (ext f) (winNode (u n) (v n) k) t x)^2 ∂densLaw (ext f)) atTop
      (𝓝 (∑ l, t l^2)) := by
  let p (n : ℕ) (l : Fin k) := cellProb (ext f) (winNode (u n) (v n) k) l
  let I (n : ℕ) := ∫ x in (u n)..(v n), f x
  have h1 : Tendsto (fun n => ∑ l, t l^2*(k*p n l/I n) -
      (∑ l, t l*p n l)*∑ l, t l*(k*p n l/I n)) atTop
      (𝓝 (∑ l, t l^2*1 - (∑ l, t l*0)*∑ l, t l*1)) :=
    (tendsto_finsetSum _ fun l _ => (hs.cell_prob h l.isLt).1.const_mul _).sub
      ((tendsto_finsetSum _ fun l _ => (hs.cell_prob h l.isLt).2.const_mul _).mul
        (tendsto_finsetSum _ fun l _ => (hs.cell_prob h l.isLt).1.const_mul _))
  simp only [mul_zero, Finset.sum_const_zero, zero_mul, sub_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hI : 0 < I n := hs.mass_pos h n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  simp only [mul_pow]
  rw [integral_const_mul, cellLin_sq h.dens.1 (winNode_mono (hs.lt n).le k)
    (by rw [winNode_zero]; exact hs.low n) (by rw [winNode_last _ _ hk]; exact hs.high n),
    h.sign_sq (hs.mem_left n), winScale, inv_pow, Real.sq_sqrt (by positivity)]
  change _ = (n:ℝ)*(1*(n*I n/k)⁻¹*(∑ l, t l^2*p n l - (∑ l, t l*p n l)^2))
  have e1 : ∑ l, t l^2*(k*p n l/I n) = k/I n*∑ l, t l^2*p n l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have e2 : ∑ l, t l*(k*p n l/I n) = k/I n*∑ l, t l*p n l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [e1, e2]
  field_simp

/-! ### The limit -/

theorem WinSeq.vec_charFun (h : Smooth f g) (hs : WinSeq f g L u v) (hL : 0 < L) (hk : 0 < k)
    (t : EuclideanSpace ℝ (Fin k)) :
    Tendsto (fun n => charFun ((iidLaw (densLaw f) n).map (winVec f g n (u n) (v n) k)) t) atTop
      (𝓝 (charFun (stdGaussian (EuclideanSpace ℝ (Fin k))) t)) := by
  have hD := h.dens.1
  have := hD.prob
  rw [charFun_stdGaussian, ← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq, ← h.dens.2]
  let s (n : ℕ) : ℝ := SignType.sign (g (u n)) * winScale f n (u n) (v n) k
  have hz0 (n) : 0 ≤ winNode (u n) (v n) k 0 := by rw [winNode_zero]; exact hs.low n
  have hz1 (n) : winNode (u n) (v n) k k ≤ 1 := by rw [winNode_last _ _ hk]; exact hs.high n
  have hm (n) := winNode_mono (hs.lt n).le k
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hs0 (n) : |s n| = winScale f n (u n) (v n) k := by
    have h1 : |(SignType.sign (g (u n)) : ℝ)| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, h.sign_sq (hs.mem_left n), one_pow]
    rw [abs_mul, h1, one_mul, abs_of_nonneg (by unfold winScale; positivity)]
  have hβ : Tendsto (fun n => winScale f n (u n) (v n) k * ∑ l, |t l|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => winScale f n (u n) (v n) k) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        ((hs.mass_top h hL).atTop_div_const hk'))
    simpa using h1.mul_const _
  refine (charFun_row (μ := densLaw (ext f))
    (Y := fun n x => s n * cellLin (ext f) (winNode (u n) (v n) k) (fun l => t l) x)
    (fun n => (cellLin_measurable _ _ _).const_mul _) (fun n x => ?_) hβ (fun n => ?_)
    (hs.var_tendsto h hk fun l => t l)).congr fun n => ?_
  · rw [abs_mul, hs0]
    exact mul_le_mul_of_nonneg_left (cellLin_bound hD (hm n) (hz0 n) (hz1 n) x)
      (by unfold winScale; positivity)
  · rw [integral_const_mul, cellLin_mean hD (hm n) (hz0 n) (hz1 n), mul_zero]
  · rw [charFun_apply, integral_map (winVec_measurable f g n _ _ k).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [winVec_inner h.cont (hs.low n) (hs.lt n).le (hs.high n), s]
    rw [mul_comm]

/-- **The counts of the cells are independent standard normal variables in the limit.** -/
theorem winNoise_tendsto {L : ℝ} (hL : 0 < L) (h : Smooth f g) {u v : ℕ → ℝ}
    (hs : WinSeq f g L u v) {k : ℕ} (hk : 0 < k) {φ : (ℕ → ℝ) → ℝ} (hφ : Continuous φ)
    (hb : ∃ C, ∀ x, |φ x| ≤ C) (hd : ∀ x y, (∀ i < k, x i = y i) → φ x = φ y) :
    Tendsto (fun n : ℕ => ∫ X, φ (winNoise f g n (u n) (v n) k (draw n X)) ∂iidLaw (densLaw f) n)
      atTop (𝓝 (∫ x, φ x ∂gaussLaw)) := by
  have := h.prob
  obtain ⟨C, hC⟩ := hb
  let E := EuclideanSpace ℝ (Fin k)
  let μ (n : ℕ) : ProbabilityMeasure E := ⟨(iidLaw (densLaw f) n).map (winVec f g n (u n) (v n) k),
    inferInstance⟩
  let ν : ProbabilityMeasure E := ⟨stdGaussian E, inferInstance⟩
  have h1 : Tendsto μ atTop (𝓝 ν) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => hs.vec_charFun h hL hk t
  have hc := hφ.comp (fill_continuous k)
  let ψ : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (φ ∘ fill k) hc C fun x => hC _
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h1 ψ
  have hfill (x : ℕ → ℝ) : φ (fill k (WithLp.toLp 2 fun i : Fin k => x i)) = φ x :=
    hd _ _ fun i hi => by simp [fill, hi]
  have h3 : ∫ y, ψ y ∂(ν : Measure E) = ∫ x, φ x ∂gaussLaw := by
    have h0 : Measurable fun g : ℕ → ℝ => (WithLp.toLp 2 fun i : Fin k => g i : E) := by
      fun_prop
    change ∫ y, (φ ∘ fill k) y ∂stdGaussian E = _
    rw [← gaussLaw_vec]
    refine (integral_map h0.aemeasurable hc.aestronglyMeasurable).trans ?_
    exact integral_congr_ae (ae_of_all _ fun x => hfill x)
  rw [h3] at h2
  refine h2.congr fun n => ?_
  change ∫ y, (φ ∘ fill k) y ∂(iidLaw (densLaw f) n).map (winVec f g n (u n) (v n) k) = _
  refine (integral_map (winVec_measurable f g n _ _ k).aemeasurable
    hc.aestronglyMeasurable).trans ?_
  exact integral_congr_ae (ae_of_all _ fun X => hfill _)

end OracleCount.CLT
