import RandomCuts.WeakLimit
import BrownianRange.Smooth
import SharpRisk.Average

/-! # The counts near a point

A window [l,l+w] of [0,1] shrinks to x while the number of observations in it grows. At finitely many
fixed fractions of the window, the normalized count errors converge jointly to √(f x) times a
Brownian path. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
open SharpRisk BrownianRange

variable {f g : ℝ → ℝ} {x L : ℝ} {n : ℕ} {l w : ℕ → ℝ} {S : Finset ℝ}

/-- Windows [l n, l n + w n] of [0,1] around x whose lengths are of the order n^{-1/3}. -/
structure Zoom (l w : ℕ → ℝ) (x L : ℝ) : Prop where
  pos : ∀ n, 0 < w n
  left : ∀ n, 0 ≤ l n
  right : ∀ n, l n + w n ≤ 1
  mem : ∀ n, l n ≤ x ∧ x < l n + w n
  lim : Tendsto w atTop (𝓝 0)
  cube : Tendsto (fun n : ℕ => n * w n^3) atTop (𝓝 L)
  many : Tendsto (fun n : ℕ => n * w n) atTop atTop

theorem Zoom.point (h : Zoom l w x L) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => l n + w n * s) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h.lim
  have h1 := h.mem n
  have h2 := (h.pos n).le
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith [mul_nonneg h2 hs.1, mul_le_mul_of_nonneg_left hs.2 h2]

/-- The mass of the first part of the window. -/
theorem Zoom.mass (h : Zoom l w x L) (hf : Continuous f) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => (prim f (l n + w n*s) - prim f (l n))/w n) atTop (𝓝 (f x * s)) := by
  rcases hs.1.eq_or_lt with h0 | h0
  · simp [← h0]
  have h1 := (mean_tendsto hf (l := l) (r := fun n => l n + w n*s) (x := x)
    (Eventually.of_forall fun n => by have := mul_pos (h.pos n) h0; linarith)
    (by simpa using h.point (left_mem_Icc.mpr zero_le_one)) (h.point hs)).mul_const s
  refine h1.congr fun n => ?_
  have := (h.pos n).ne'
  rw [add_sub_cancel_left]; field_simp

/-- The normalized count error of the first part of the window. -/
def dev (f : ℝ → ℝ) (X : Fin n → ℝ) (l w s : ℝ) : ℝ := (√(n*w))⁻¹ * (n * massErr f X l (l+w*s))

theorem dev_meas (f : ℝ → ℝ) (n : ℕ) (l w s : ℝ) : Measurable fun X : Fin n → ℝ => dev f X l w s :=
  ((measurable_massErr_left f n _ _).const_mul _).const_mul _

/-- The errors at the points of S. -/
def devVec (f : ℝ → ℝ) (S : Finset ℝ) (l w : ℝ) (X : Fin n → ℝ) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun s : S => dev f X l w s

theorem devVec_meas (f : ℝ → ℝ) (S : Finset ℝ) (l w : ℝ) : Measurable (devVec f S l w (n := n)) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun s => dev_meas f n l w s)

/-- One observation in the first part of the window. -/
def hit (l r u : ℝ) : ℝ := (Ico l r).indicator (fun _ => 1) u

theorem hit_meas (l r : ℝ) : Measurable (hit l r) := measurable_const.indicator measurableSet_Ico

theorem hit_mul {l r r' u : ℝ} : hit l r u * hit l r' u = hit l (min r r') u := by
  unfold hit
  by_cases h1 : u ∈ Ico l r <;> by_cases h2 : u ∈ Ico l r' <;> simp_all [mem_Ico]

theorem hit_mean (hD : Dens f g) {l r : ℝ} (h0 : 0 ≤ l) (hlr : l ≤ r) (h1 : r ≤ 1) :
    ∫ u, hit l r u ∂densLaw f = prim f r - prim f l := by
  have hz : Monotone fun i : ℕ => if i = 0 then l else r := by
    intro i j hij
    dsimp only
    split_ifs with a b b
    exacts [le_rfl, hlr, absurd (Nat.le_zero.mp (b ▸ hij)) a, le_rfl]
  have := cellInd_mean hD hz (l := 0) (by simpa using h0) (by simpa using h1)
  simpa [cellInd, cellProb, hit] using this

theorem count_hit (f : ℝ → ℝ) (X : Fin n → ℝ) (l r : ℝ) :
    (n:ℝ) * massErr f X l r = ∑ i, (hit l r (X i) - (prim f r - prim f l)) := by
  have := count_err f X (fun i : ℕ => if i = 0 then l else r) 0
  simpa [cellInd, cellProb, hit] using this

/-- The path at the points of S, times √v. -/
def pathVec (v : ℝ) (S : Finset ℝ) (W : Path) : EuclideanSpace ℝ S := WithLp.toLp 2 fun s : S => √v * W s

theorem pathVec_meas (v : ℝ) (S : Finset ℝ) : Measurable (pathVec v S) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun s => (eval_meas s).const_mul _)

/-- The variance of a combination of values of the path. -/
def quad (S : Finset ℝ) (t : S → ℝ) : ℝ := ∑ i, ∑ j, t i * t j * min (i:ℝ) j

theorem pathVec_charFun {v : ℝ} (hv : 0 ≤ v) (hS : ∀ s ∈ S, 0 ≤ s) (t : EuclideanSpace ℝ S) :
    charFun (wiener.map (pathVec v S)) t = Complex.exp (-((v * quad S fun i => t i : ℝ) : ℂ)/2) := by
  let Y : Path → ℝ := fun W => ∑ i : S, (√v * t i) * W i
  have hY : Lin Y := Lin.sum _ fun i => (Lin.eval (hS i i.2)).mul _
  have e (W : Path) : ⟪pathVec v S W, t⟫ = Y W := by
    simp only [pathVec, Y, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hvar : ∫ W, Y W * Y W ∂wiener = v * quad S fun i => t i := by
    have hi (i j : S) : Integrable (fun W : Path => (√v * t i) * W i * ((√v * t j) * W j)) wiener := by
      have := ((eval_L2 (hS i i.2)).integrable_mul (eval_L2 (hS j j.2))).const_mul ((√v * t i)*(√v * t j))
      refine this.congr (ae_of_all _ fun W => ?_)
      simp only [Pi.mul_apply]; ring
    simp only [Y, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, quad, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e2 (W : Path) : (√v * t i) * W i * ((√v * t j) * W j) = (√v*√v) * (t i * t j) * (W i * W j) := by ring
    simp only [e2]
    rw [integral_const_mul, eval_cov (hS i i.2) (hS j j.2), Real.mul_self_sqrt hv]; ring
  have h0 : 0 ≤ v * quad S fun i => t i := by
    rw [← hvar]; exact integral_nonneg fun W => mul_self_nonneg _
  have h1 := congrArg (fun μ => charFun μ 1) hY.law
  simp only [charFun_gaussianReal, hvar] at h1
  rw [charFun_apply_real, integral_map hY.meas.aemeasurable (by fun_prop)] at h1
  rw [charFun_apply, integral_map (pathVec_meas v S).aemeasurable (by fun_prop)]
  refine (integral_congr_ae (ae_of_all _ fun W => ?_)).trans (h1.trans ?_)
  · simp only [e]; simp
  · rw [Real.coe_toNNReal _ h0]; simp; ring_nf

/-- **The counts near a point converge to a Brownian path** at finitely many places. -/
theorem devVec_tendsto (hD : Dens f g) (h : Zoom l w x L) (hS : ∀ s ∈ S, s ∈ Icc (0:ℝ) 1)
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ S)} {ν : ProbabilityMeasure (EuclideanSpace ℝ S)}
    (hμ : ∀ n, (μ n : Measure (EuclideanSpace ℝ S)) = (iidLaw (densLaw f) n).map (devVec f S (l n) (w n)))
    (hν : (ν : Measure (EuclideanSpace ℝ S)) = wiener.map (pathVec (f x) S)) :
    Tendsto μ atTop (𝓝 ν) := by
  have := hD.prob
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  simp only [hμ, hν]
  rw [pathVec_charFun (hD.nonneg x) fun s hs => (hS s hs).1]
  let p (n : ℕ) (s : ℝ) : ℝ := prim f (l n + w n*s) - prim f (l n)
  have lr (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : l n ≤ l n + w n*s ∧ l n + w n*s ≤ 1 :=
    ⟨le_add_of_nonneg_right (mul_nonneg (h.pos n).le hs.1),
      (add_le_add le_rfl (mul_le_of_le_one_right (h.pos n).le hs.2)).trans (h.right n)⟩
  have hp (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : p n s ∈ Icc (0:ℝ) 1 := by
    have h1 := hD.mono (lr n hs).1
    have h2 := hD.mono (lr n hs).2
    have h3 := hD.mono (h.left n)
    rw [hD.prim_one] at h2
    rw [prim_zero] at h3
    exact ⟨sub_nonneg.mpr h1, by simp only [p]; linarith⟩
  let H (n : ℕ) (u : ℝ) : ℝ := ∑ s : S, t s * (hit (l n) (l n + w n*s) u - p n s)
  have hi (n : ℕ) (s : ℝ) : Integrable (hit (l n) (l n + w n*s)) (densLaw f) :=
    (integrable_const 1).indicator measurableSet_Ico
  have mH (n : ℕ) : Measurable (H n) :=
    Finset.measurable_sum _ fun s _ => ((hit_meas _ _).sub_const _).const_mul _
  have mean0 (n : ℕ) : ∫ u, H n u ∂densLaw f = 0 := by
    have i0 (s : S) : Integrable (fun u => t s * (hit (l n) (l n + w n*s) u - p n s)) (densLaw f) :=
      ((hi n s).sub (integrable_const _)).const_mul _
    simp only [H]
    rw [integral_finsetSum _ fun s _ => i0 s]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [integral_const_mul, integral_sub (hi n s) (integrable_const _),
      hit_mean hD (h.left n) (lr n (hS s s.2)).1 (lr n (hS s s.2)).2]
    simp [p]
  have sq (n : ℕ) : ∫ u, H n u^2 ∂densLaw f = ∑ i : S, ∑ j : S, t i * t j * (p n (min (i:ℝ) j) - p n i * p n j) := by
    have e1 (u : ℝ) : H n u^2 = ∑ i : S, ∑ j : S, t i * t j * (hit (l n) (l n + w n*(min (i:ℝ) j)) u -
        p n i * hit (l n) (l n + w n*j) u - p n j * hit (l n) (l n + w n*i) u + p n i * p n j) := by
      simp only [H]
      rw [pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have e2 : l n + w n*(min (i:ℝ) j) = min (l n + w n*i) (l n + w n*j) := by
        rw [mul_min_of_nonneg _ _ (h.pos n).le, min_add_add_left]
      rw [e2, ← hit_mul]; ring
    have i4 (i j : S) : Integrable (fun u => t i * t j * (hit (l n) (l n + w n*(min (i:ℝ) j)) u -
        p n i * hit (l n) (l n + w n*j) u - p n j * hit (l n) (l n + w n*i) u + p n i * p n j)) (densLaw f) :=
      ((((hi n _).sub ((hi n _).const_mul _)).sub ((hi n _).const_mul _)).add (integrable_const _)).const_mul _
    simp only [e1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i4 i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => i4 i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm : min (i:ℝ) j ∈ Icc (0:ℝ) 1 := by rcases min_choice (i:ℝ) j with e | e <;> rw [e]; exacts [hS i i.2, hS j j.2]
    have i1 : Integrable (fun u => hit (l n) (l n + w n*(min (i:ℝ) j)) u -
        p n i * hit (l n) (l n + w n*j) u) (densLaw f) := (hi n _).sub ((hi n _).const_mul _)
    have i2 : Integrable (fun u => hit (l n) (l n + w n*(min (i:ℝ) j)) u -
        p n i * hit (l n) (l n + w n*j) u - p n j * hit (l n) (l n + w n*i) u) (densLaw f) :=
      i1.sub ((hi n _).const_mul _)
    rw [integral_const_mul, integral_add i2 (integrable_const _), integral_sub i1 ((hi n _).const_mul _),
      integral_sub (hi n _) ((hi n _).const_mul _), integral_const_mul, integral_const_mul,
      hit_mean hD (h.left n) (lr n hm).1 (lr n hm).2,
      hit_mean hD (h.left n) (lr n (hS i i.2)).1 (lr n (hS i i.2)).2,
      hit_mean hD (h.left n) (lr n (hS j j.2)).1 (lr n (hS j j.2)).2]
    simp only [integral_const, probReal_univ, one_smul]
    change t i * t j * (p n _ - p n i * p n j - p n j * p n i + p n i * p n j) = _
    ring
  have hroot : Tendsto (fun n : ℕ => (√((n:ℝ) * w n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h.many)
  have hβ : Tendsto (fun n : ℕ => (√((n:ℝ) * w n))⁻¹ * ∑ s : S, |t s|) atTop (𝓝 0) := by
    simpa using hroot.mul_const _
  have hvar : Tendsto (fun n : ℕ => (n:ℝ) * ∫ u, ((√((n:ℝ) * w n))⁻¹ * H n u)^2 ∂densLaw f) atTop
      (𝓝 (f x * quad S fun i => t i)) := by
    have h1 : Tendsto (fun n => ∑ i : S, ∑ j : S, t i * t j * (p n (min (i:ℝ) j) / w n -
        (p n i / w n) * ((p n j / w n) * w n))) atTop
        (𝓝 (∑ i : S, ∑ j : S, t i * t j * (f x * min (i:ℝ) j - (f x * i) * ((f x * j) * 0)))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      have hm : min (i:ℝ) j ∈ Icc (0:ℝ) 1 := by rcases min_choice (i:ℝ) j with e | e <;> rw [e]; exacts [hS i i.2, hS j j.2]
      exact ((h.mass hD.cont hm).sub ((h.mass hD.cont (hS i i.2)).mul
        ((h.mass hD.cont (hS j j.2)).mul h.lim))).const_mul _
    have e : ∑ i : S, ∑ j : S, t i * t j * (f x * min (i:ℝ) j - (f x * i) * ((f x * j) * 0)) = f x * quad S fun i => t i := by
      rw [quad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hw := h.pos n
    simp only [mul_pow]
    rw [integral_const_mul, sq, inv_pow, Real.sq_sqrt (by positivity), ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  refine (charFun_row (μ := densLaw f) (Y := fun n u => (√((n:ℝ) * w n))⁻¹ * H n u)
    (fun n => (mH n).const_mul _) (fun n u => ?_) hβ (fun n => ?_) hvar).congr fun n => ?_
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√((n:ℝ) * w n))⁻¹)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_))
      (by positivity)
    have h2 := hp n (hS s s.2)
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ?_)
    unfold hit
    by_cases h3 : u ∈ Ico (l n) (l n + w n*s) <;> simp only [h3, indicator_of_mem, indicator_of_notMem, not_false_iff] <;>
      constructor <;> linarith [h2.1, h2.2]
  · rw [integral_const_mul, mean0, mul_zero]
  · rw [charFun_apply, integral_map (devVec_meas f S _ _).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    have e : ∑ i, (√((n:ℝ) * w n))⁻¹ * H n (X i) = ⟪devVec f S (l n) (w n) X, t⟫ := by
      rw [← Finset.mul_sum]
      simp only [H, devVec, dev, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, count_hit]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum]; ring
    simp only [e]
    rw [mul_comm]

end OracleCount.RandomCuts
