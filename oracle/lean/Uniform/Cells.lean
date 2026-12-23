module

public import SharpRisk.Main
import Mathlib.Algebra.Order.Chebyshev

/-! # Cells on which a density cannot be flat

Between a point with value one and a point with value at least 1+η an H¹ density changes. On a grid
of N cells between them, a fixed share of the pairs of neighbouring cells sees a change of the cell
mean of order 1/N. On each such pair no constant is close to the density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Uniform
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ}

/-- The difference of the integrals over two neighbouring cells of width w. -/
def jump (f : ℝ → ℝ) (x w : ℝ) : ℝ := (∫ t in (x+w)..(x+w+w), f t) - ∫ t in x..(x+w), f t

/-- The squared increment of f is at most the length times the energy. -/
theorem incr_sq (hD : Dens f g) {l r x y : ℝ} (hlx : l ≤ x) (hxy : x ≤ y) (hyr : y ≤ r) :
    (f y - f x)^2 ≤ (y-x) * ∫ t in l..r, g t^2 := by
  rcases hxy.eq_or_lt with rfl | h
  · simp
  · rw [hD.ftc]
    refine (integral_cauchy h (hD.int _ _) (hD.sq _ _)).trans ?_
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval hlx hxy hyr
      (Eventually.of_forall fun _ => sq_nonneg _) (hD.sq _ _)) (by linarith)

/-- The jump is bounded by the energy on the two cells. -/
theorem jump_sq (hD : Dens f g) {x w : ℝ} (hw : 0 < w) :
    jump f x w^2 ≤ w^3 * ∫ t in x..(x+w+w), g t^2 := by
  have hc := hD.cont
  have e : jump f x w = ∫ t in x..(x+w), (f (t+w) - f t) := by
    rw [jump, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_comp_add_right]
  have hi : IntervalIntegrable (fun t => (f (t+w) - f t)^2) volume x (x+w) := by
    apply Continuous.intervalIntegrable; fun_prop
  have h1 := integral_cauchy (g := fun t => f (t+w) - f t) (show x < x+w by linarith)
    (by apply Continuous.intervalIntegrable; fun_prop) hi
  have h2 := intervalIntegral.integral_mono_on (show x ≤ x+w by linarith) hi
    (intervalIntegrable_const (c := w * ∫ t in x..(x+w+w), g t^2)) fun t ht => by
      have := incr_sq hD (r := x+w+w) ht.1 (show t ≤ t+w by linarith) (by linarith [ht.2])
      rwa [add_sub_cancel_left] at this
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h2
  rw [e]
  rw [add_sub_cancel_left] at h1
  calc _ ≤ w * (w * (w * ∫ t in x..(x+w+w), g t^2)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hw.le)
    _ = _ := by ring

/-- A large jump keeps f away from all constants. -/
theorem jump_bias (hD : Dens f g) {x w : ℝ} (hw : 0 < w) (c : ℝ) :
    jump f x w^2/(2*w) ≤ ∫ t in x..(x+w+w), (c - f t)^2 := by
  have hc := hD.cont
  have hi (a b : ℝ) : IntervalIntegrable (fun t => (c - f t)^2) volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  have hi' (a b : ℝ) : IntervalIntegrable (fun t => c - f t) volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  have h1 := integral_cauchy (show x < x+w by linarith) (hi' _ _) (hi _ _)
  have h2 := integral_cauchy (show x+w < x+w+w by linarith) (hi' _ _) (hi _ _)
  have e1 (a b : ℝ) : ∫ t in a..b, (c - f t) = (b-a)*c - ∫ t in a..b, f t := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
  rw [e1, add_sub_cancel_left] at h1 h2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi x (x+w)) (hi (x+w) (x+w+w)),
    div_le_iff₀ (by positivity), jump]
  set u := ∫ t in x..(x+w), f t
  set v := ∫ t in (x+w)..(x+w+w), f t
  nlinarith [sq_nonneg ((w*c-u)+(w*c-v))]

/-- **Many cells with a jump.** Here Γ bounds the energy. -/
theorem many_jumps (hD : Dens f g) {a b Γ η : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hη : 0 < η) (hΓ : ∫ x in (0:ℝ)..1, g x^2 ≤ Γ) (hf : η ≤ |f b - f a|) {N : ℕ} (hN : 0 < N)
    (hNw : 16*Γ ≤ η^2*N) :
    η^2*N ≤ 32*Γ*(((Finset.range (N-1)).filter fun i : ℕ =>
      (b-a)/N*η/(4*N) ≤ |jump f (a + i*((b-a)/N)) ((b-a)/N)|).card : ℝ) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  set w := (b-a)/N with hwd
  have hw : 0 < w := div_pos (by linarith) hN'
  have hwN : N*w = b-a := by rw [hwd]; field_simp
  have hw1 : w*N ≤ 1 := by linarith
  let x (i : ℕ) : ℝ := a + i*w
  let μ (i : ℕ) : ℝ := ∫ t in x i..(x i+w), f t
  have hx (i : ℕ) : x (i+1) = x i + w := by simp only [x]; push_cast; ring
  have hj (i : ℕ) : jump f (x i) w = μ (i+1) - μ i := by simp only [jump, μ, hx]
  have hG0 : 0 ≤ ∫ x in (0:ℝ)..1, g x^2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  -- the first and the last cell mean
  have hwΓ : w*Γ ≤ (η/4)^2 := by
    have : w*(16*Γ) ≤ w*(η^2*N) := mul_le_mul_of_nonneg_left hNw hw.le
    nlinarith [mul_le_mul_of_nonneg_left hw1 (sq_nonneg η)]
  have hnear {y c : ℝ} (hy0 : 0 ≤ y) (hy1 : y + w ≤ 1) (hc : c ∈ Icc y (y+w)) :
      |(∫ t in y..(y+w), f t) - w*f c| ≤ w*(η/4) := by
    have e : (∫ t in y..(y+w), f t) - w*f c = ∫ t in y..(y+w), (f t - f c) := by
      rw [intervalIntegral.integral_sub (hD.cont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    rw [e, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η/4) fun t ht => ?_).trans_eq
      (by rw [add_sub_cancel_left, abs_of_pos hw]; ring)
    rw [uIoc_of_le (by linarith)] at ht
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have key {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hl : v - u ≤ w) :
        (f v - f u)^2 ≤ (η/4)^2 := (incr_sq hD hu huv hv).trans
      ((mul_le_mul hl hΓ hG0 hw.le).trans hwΓ)
    rcases le_total c t with h | h
    · exact key (hy0.trans hc.1) h (by linarith [ht.2]) (by linarith [hc.1, ht.2])
    · rw [← neg_sq, neg_sub]
      exact key (by linarith [ht.1]) h (by linarith [hc.2]) (by linarith [ht.1, hc.2])
  have hNc : ((N-1:ℕ):ℝ) = N - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  have hxl : x (N-1) + w = b := by simp only [x]; rw [hNc]; linarith
  have h0 := hnear (y := x 0) (c := a) (by simp [x, ha]) (by
    simp only [x]; push_cast
    have : w ≤ N*w := le_mul_of_one_le_left hw.le (by exact_mod_cast hN)
    linarith) (by simp [x, hw.le])
  have h1 := hnear (y := x (N-1)) (c := b) (by simp only [x]; positivity) (by linarith)
    ⟨by linarith, by linarith⟩
  have hsum : ∑ i ∈ Finset.range (N-1), jump f (x i) w = μ (N-1) - μ 0 := by
    simp only [hj]; exact Finset.sum_range_sub μ (N-1)
  have h2 : w*η/2 ≤ ∑ i ∈ Finset.range (N-1), |jump f (x i) w| := by
    refine le_trans ?_ (Finset.abs_sum_le_sum_abs _ _)
    rw [hsum]
    have h3 := mul_le_mul_of_nonneg_left hf hw.le
    rw [← abs_of_pos hw, ← abs_mul, abs_of_pos hw] at h3
    have e : w*(f b - f a) = (μ (N-1) - μ 0) - (μ (N-1) - w*f b) + (μ 0 - w*f a) := by ring
    rw [e] at h3
    have h4 := abs_add_le ((μ (N-1) - μ 0) - (μ (N-1) - w*f b)) (μ 0 - w*f a)
    have h5 := abs_sub (μ (N-1) - μ 0) (μ (N-1) - w*f b)
    change |μ 0 - w*f a| ≤ _ at h0
    change |μ (N-1) - w*f b| ≤ _ at h1
    linarith
  -- the small jumps contribute at most half of this
  set L := (Finset.range (N-1)).filter fun i : ℕ => w*η/(4*N) ≤ |jump f (x i) w| with hL
  have h3 : ∑ i ∈ (Finset.range (N-1)).filter (fun i : ℕ => ¬ w*η/(4*N) ≤ |jump f (x i) w|),
      |jump f (x i) w| ≤ w*η/4 := by
    refine (Finset.sum_le_card_nsmul _ _ (w*η/(4*N)) fun i hi =>
      (not_le.mp (Finset.mem_filter.mp hi).2).le).trans ?_
    rw [nsmul_eq_mul]
    have : ((((Finset.range (N-1)).filter
        (fun i : ℕ => ¬ w*η/(4*N) ≤ |jump f (x i) w|)).card : ℕ):ℝ) ≤ N := by
      refine Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans ?_)
      rw [Finset.card_range]; omega
    calc _ ≤ (N:ℝ)*(w*η/(4*N)) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by field_simp
  have h4 : w*η/4 ≤ ∑ i ∈ L, |jump f (x i) w| := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.range (N-1))
      (fun i : ℕ => w*η/(4*N) ≤ |jump f (x i) w|) fun i => |jump f (x i) w|
    linarith
  -- the energy bounds the sum of the squares
  let E (i : ℕ) : ℝ := ∫ t in x i..x (i+1), g t^2
  have hE0 (i) : 0 ≤ E i :=
    intervalIntegral.integral_nonneg_of_forall (by rw [hx]; linarith) fun _ => sq_nonneg _
  have hEs : ∑ i ∈ Finset.range N, E i ≤ Γ := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ => hD.sq _ _]
    refine (intervalIntegral.integral_mono_interval (by simp [x, ha]) ?_ ?_
      (Eventually.of_forall fun _ => sq_nonneg _) (hD.sq _ _)).trans hΓ
    · simp only [x]; push_cast; nlinarith
    · simp only [x]; linarith
  have h5 : ∑ i ∈ L, |jump f (x i) w|^2 ≤ w^3*(2*Γ) := by
    calc _ ≤ ∑ i ∈ Finset.range (N-1), |jump f (x i) w|^2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _
      _ ≤ ∑ i ∈ Finset.range (N-1), w^3*(E i + E (i+1)) := Finset.sum_le_sum fun i _ => by
          rw [sq_abs]
          refine (jump_sq hD hw).trans_eq ?_
          simp only [E]
          rw [intervalIntegral.integral_add_adjacent_intervals (hD.sq _ _) (hD.sq _ _), hx, hx]
      _ ≤ _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have e1 := Finset.sum_range_succ E (N-1)
          have e2 := Finset.sum_range_succ' E (N-1)
          rw [Nat.sub_add_cancel hN] at e1 e2
          linarith [hE0 (N-1), hE0 0]
  have h6 := (sq_sum_le_card_mul_sum_sq (s := L) (f := fun i => |jump f (x i) w|))
  have h7 := pow_le_pow_left₀ (by positivity) h4 2
  have h8 : (w*η/4)^2 ≤ L.card*(w^3*(2*Γ)) :=
    h7.trans (h6.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)))
  have hΓ0 : 0 ≤ Γ := hG0.trans hΓ
  have h9 : η^2 ≤ 32*Γ*L.card*w := by
    refine le_of_mul_le_mul_left ?_ (show 0 < w^2/16 by positivity)
    nlinarith
  calc η^2*N ≤ 32*Γ*L.card*w*N := mul_le_mul_of_nonneg_right h9 hN'.le
    _ = 32*Γ*L.card*(w*N) := by ring
    _ ≤ 32*Γ*L.card*1 := mul_le_mul_of_nonneg_left hw1 (by positivity)
    _ = _ := mul_one _

/-- A continuous function that rises from at most one to more than one has a last point with value
one before. -/
theorem last_one {φ : ℝ → ℝ} (hφ : Continuous φ) {u v : ℝ} (huv : u ≤ v) (hu : φ u ≤ 1)
    (hv : 1 < φ v) : ∃ a ∈ Ico u v, φ a = 1 ∧ ∀ y ∈ Icc a v, 1 ≤ φ y := by
  have hc : IsCompact (Icc u v ∩ {y | φ y ≤ 1}) :=
    isCompact_Icc.inter_right (isClosed_le hφ continuous_const)
  obtain ⟨a, ha, hmax⟩ := hc.exists_isGreatest ⟨u, ⟨le_rfl, huv⟩, hu⟩
  have hav : a < v := ha.1.2.lt_of_ne fun h => by
    have h2 : φ a ≤ 1 := ha.2
    rw [h] at h2; linarith
  obtain ⟨y, hy, hy1⟩ := intermediate_value_Icc hav.le hφ.continuousOn ⟨ha.2, hv.le⟩
  have hya : y = a := le_antisymm (hmax ⟨⟨ha.1.1.trans hy.1, hy.2⟩, hy1.le⟩) hy.1
  subst hya
  refine ⟨y, ⟨ha.1.1, hav⟩, hy1, fun t ht => ?_⟩
  by_contra! h
  have := hmax ⟨⟨ha.1.1.trans ht.1, ht.2⟩, h.le⟩
  have e : t = y := le_antisymm this ht.1
  rw [e, hy1] at h; exact h.false

/-- An interval on which the density is at least one and changes by η. -/
theorem exists_rise (hD : Dens f g) {η x : ℝ} (hη : 0 < η) (hx : x ∈ Icc (0:ℝ) 1)
    (hfx : 1 + η ≤ f x) : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ η ≤ |f b - f a| ∧
      ∀ y ∈ Icc a b, 1 ≤ f y := by
  obtain ⟨u, hu, hu1⟩ : ∃ u ∈ Icc (0:ℝ) 1, f u ≤ 1 := by
    by_contra! h
    have h1 := intervalIntegral.intervalIntegral_pos_of_pos_on (f := fun y => f y - 1)
      (by apply Continuous.intervalIntegrable; have := hD.cont; fun_prop)
      (fun y hy => by linarith [h y (Ioo_subset_Icc_self hy)]) zero_lt_one
    rw [intervalIntegral.integral_sub (hD.cont.intervalIntegrable _ _) intervalIntegrable_const,
      hD.mass] at h1
    simp at h1
  rcases le_total u x with h | h
  · obtain ⟨a, ha, ha1, hy⟩ := last_one hD.cont h hu1 (by linarith)
    exact ⟨a, x, hu.1.trans ha.1, ha.2, hx.2, by rw [ha1]; exact le_abs.mpr (.inl (by linarith)),
      hy⟩
  · obtain ⟨a, ha, ha1, hy⟩ := last_one (φ := fun y => f (-y)) (u := -u) (v := -x)
      (by have := hD.cont; fun_prop) (by linarith) (by simpa using hu1) (by simp; linarith)
    refine ⟨x, -a, hx.1, by linarith [ha.2], by linarith [ha.1, hu.2], ?_, fun y h2 => ?_⟩
    · rw [ha1]; exact le_abs.mpr (.inr (by linarith))
    · have := hy (-y) ⟨by linarith [h2.2], by linarith [h2.1]⟩
      simpa using this

end OracleCount.Uniform
