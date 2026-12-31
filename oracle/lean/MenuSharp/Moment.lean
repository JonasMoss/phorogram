module

public import MenuSharp.Miss
import Mathlib.Tactic

/-! # The second moment of the depth of a near place

`depth_moment`: the depth of a place within G cells of the highest point has a second moment that is
bounded for all k, all noise and all longer walks. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

theorem setSum_sq (A : Finset ℕ) :
    ∫⁻ f, ENNReal.ofReal ((setSum A f)^2) ∂gaussLaw = A.card := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (gaussLaw_sum_sq_integrable A)
    (.of_forall fun _ => sq_nonneg _)
  rw [gaussLaw_sum_sq A, ENNReal.ofReal_natCast] at h1
  exact h1.symm

/-- The noise has a second moment at most 4. -/
theorem noise_sq {k : ℕ} (hk : 0 < k) (x : ℕ) :
    ∫⁻ f, ENNReal.ofReal ((noise k f x)^2) ∂gaussLaw ≤ 4 := by
  have hi := Nat.mod_lt x hk
  set i := x%k
  set c := x/k
  have hx : k*c+i = x := Nat.div_add_mod x k
  let A := Finset.Ico (k*c) (k*c+i)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have h1 (f : ℕ → ℝ) : (noise k f x)^2 ≤
      2/k*(setSum A f)^2 + 2/k*(setSum (blk k c) f)^2 := by
    have e : ∑ l ∈ Finset.range i, f (k*c+l) = setSum A f := by
      simp only [setSum, A]; rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have h2 := noise_eq hk f c hi
    rw [hx, e] at h2
    have h3 : ((√(k:ℝ))⁻¹)^2 = 1/k := by rw [inv_pow, Real.sq_sqrt hk0.le, one_div]
    have h4 : 0 ≤ (i:ℝ)/k ∧ (i:ℝ)/k ≤ 1 := ⟨by positivity, (div_le_one hk0).2 (by exact_mod_cast hi.le)⟩
    have h5 : (setSum A f - i/k*setSum (blk k c) f)^2 ≤
        2*(setSum A f)^2 + 2*(setSum (blk k c) f)^2 := by
      have h6 : ((i:ℝ)/k)^2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (setSum A f + i/k*setSum (blk k c) f),
        mul_le_mul_of_nonneg_right h6 (sq_nonneg (setSum (blk k c) f))]
    rw [h2, mul_pow, h3]
    calc _ ≤ 1/(k:ℝ)*(2*(setSum A f)^2 + 2*(setSum (blk k c) f)^2) := by gcongr
      _ = _ := by ring
  have m (A : Finset ℕ) : Measurable fun f => ENNReal.ofReal ((setSum A f)^2) :=
    ((setSum_measurable A).pow_const 2).ennreal_ofReal
  calc _ ≤ ∫⁻ f, ENNReal.ofReal (2/k) * ENNReal.ofReal ((setSum A f)^2) +
        ENNReal.ofReal (2/k) * ENNReal.ofReal ((setSum (blk k c) f)^2) ∂gaussLaw := by
        refine lintegral_mono fun f => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (h1 f)
    _ = ENNReal.ofReal (2/k) * i + ENNReal.ofReal (2/k) * k := by
        rw [lintegral_add_left ((m A).const_mul _), lintegral_const_mul _ (m A),
          lintegral_const_mul _ (m _), setSum_sq, setSum_sq, blk_card]
        simp [A]
    _ ≤ ENNReal.ofReal (2/k) * k + ENNReal.ofReal (2/k) * k := by gcongr
    _ = 4 := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          div_mul_cancel₀ _ hk0.ne', ← two_mul]
        norm_num

/-- The sum of the squares of the first positions. -/
def firstSum (J : ℕ) (p : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range (J+1), (p i)^2

theorem firstSum_nonneg (J : ℕ) (p : ℕ → ℝ) : 0 ≤ firstSum J p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem firstSum_measurable (J : ℕ) : Measurable (firstSum J) := by
  unfold firstSum; fun_prop

theorem lin_sq {k J y : ℕ} (hk : 0 < k) (hy : y ≤ k*J) (p : ℕ → ℝ) :
    (lin k p y)^2 ≤ 2*firstSum (J+1) p := by
  have h1 : y/k ≤ J := Nat.div_le_of_le_mul hy
  obtain ⟨h2, h3⟩ := part_mem hk y
  have h4 (i : ℕ) (hi : i ≤ J+1) : (p i)^2 ≤ firstSum (J+1) p :=
    Finset.single_le_sum (f := fun i => (p i)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.2 (by omega))
  have h5 := h4 (y/k) (by omega)
  have h6 := h4 (y/k+1) (by omega)
  unfold lin
  set a := ((y%k : ℕ):ℝ)/k
  have h7 : ((1-a)*p (y/k))^2 ≤ (p (y/k))^2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have h8 : (a*p (y/k+1))^2 ≤ (p (y/k+1))^2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have h9 : ((1-a)*p (y/k) + a*p (y/k+1))^2 ≤ (p (y/k))^2 + (p (y/k+1))^2 := by
    have h10 : ((1-a)*p (y/k) + a*p (y/k+1))^2 ≤ (1-a)*(p (y/k))^2 + a*(p (y/k+1))^2 := by
      nlinarith [mul_nonneg (mul_nonneg h2 (sub_nonneg.2 h3)) (sq_nonneg (p (y/k) - p (y/k+1)))]
    nlinarith [sq_nonneg (p (y/k)), sq_nonneg (p (y/k+1))]
  linarith

theorem pos_fourth (x : ℕ) : Integrable (fun z => (pos 0 z x)^4) gaussLaw := by
  simpa only [pos, zero_add, MeshExcess.psum] using
    SharpCount.Mesh.sum_fourth_integrable (Finset.range x)

theorem first_finite (K : ℝ) (J : ℕ) : ∫⁻ z, ENNReal.ofReal (K*(1+|pos 0 z J|)) *
    ENNReal.ofReal (firstSum J (pos 0 z)) ∂gaussLaw ≠ ⊤ := by
  have hi : Integrable (fun z => |K| * ∑ i ∈ Finset.range (J+1),
      (2 + (pos 0 z J)^4 + (pos 0 z i)^4)) gaussLaw :=
    (integrable_finsetSum _ fun i _ => ((integrable_const _).add (pos_fourth J)).add
      (pos_fourth i)).const_mul _
  refine ne_top_of_le_ne_top hi.lintegral_lt_top.ne (lintegral_mono fun z => ?_)
  rw [← ENNReal.ofReal_mul' (firstSum_nonneg _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set x := pos 0 z J
  calc K*(1+|x|)*firstSum J (pos 0 z) ≤ |K| * (1 + |x|) * firstSum J (pos 0 z) := by
        have := firstSum_nonneg J (pos 0 z)
        gcongr; exact le_abs_self K
    _ = |K| * ∑ i ∈ Finset.range (J+1), (1+|x|)*(pos 0 z i)^2 := by
        rw [firstSum, mul_assoc, Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (abs_nonneg K)
        set y := pos 0 z i
        have h1 : |x|^2 = x^2 := sq_abs x
        have h2 : (1+|x|)^2 ≤ 2 + 2*x^2 := by nlinarith [sq_nonneg (1-|x|)]
        have h3 : 0 ≤ (1+|x|) := by positivity
        nlinarith [sq_nonneg ((1+|x|) - y^2), sq_nonneg (x^2-1), sq_nonneg (y^2)]

/-- **The second moment of the depth of a near place.** -/
theorem depth_moment (G : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k y x a : ℕ), 0 < k → y ≤ k*G → G+1 ≤ a →
    ∫⁻ f, cmean a (fun p => ENNReal.ofReal (lin k p y - noise k f x)^2) ∂gaussLaw ≤ C := by
  obtain ⟨K, hK, h⟩ := cmean_bound
  let I := ∫⁻ z, ENNReal.ofReal (K*(1+|pos 0 z (G+1)|)) *
    ENNReal.ofReal (firstSum (G+1) (pos 0 z)) ∂gaussLaw
  have hI : I ≠ ⊤ := first_finite K (G+1)
  refine ⟨4*((up (G+1))⁻¹*I) + 2*4, by finiteness [ENNReal.inv_ne_top.2 (up_ne (G+1))], ?_⟩
  intro k y x a hk hy ha
  have hm : Measurable fun p => ENNReal.ofReal (firstSum (G+1) p) :=
    (firstSum_measurable _).ennreal_ofReal
  have h1 (n : ℝ) (p : ℕ → ℝ) : ENNReal.ofReal (lin k p y - n)^2 ≤
      4*ENNReal.ofReal (firstSum (G+1) p) + 2*ENNReal.ofReal (n^2) := by
    have h2 := lin_sq hk hy p
    have h3 := firstSum_nonneg (G+1) p
    rcases le_total (lin k p y - n) 0 with h4 | h4
    · rw [ENNReal.ofReal_of_nonpos h4]; simp
    · rw [← ENNReal.ofReal_pow h4, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [sq_nonneg (lin k p y + n)]
  have h5 : cmean a (fun p => 4*ENNReal.ofReal (firstSum (G+1) p)) ≤ 4*((up (G+1))⁻¹*I) := by
    refine (h (G+1) a ha _ (hm.const_mul _) (fun p q h' => ?_)).trans_eq ?_
    · have : firstSum (G+1) p = firstSum (G+1) q := Finset.sum_congr rfl fun i hi => by
        rw [h' i (by have := Finset.mem_range.1 hi; omega)]
      rw [this]
    · have hx := pos_at_meas 0 (G+1)
      have hf : Measurable fun z => ENNReal.ofReal (firstSum (G+1) (pos 0 z)) :=
        hm.comp (pos_meas 0)
      have hg : Measurable fun z => ENNReal.ofReal (K*(1+|pos 0 z (G+1)|)) := by
        have h6 : Measurable fun z => |pos 0 z (G+1)| := continuous_abs.measurable.comp hx
        exact ((h6.const_add 1).const_mul K).ennreal_ofReal
      have h7 := lintegral_const_mul (μ := gaussLaw) 4 (hg.mul hf)
      simp only [Pi.mul_apply] at h7
      rw [mul_left_comm]
      change _ = _ * (4 * I)
      rw [← h7]
      congr 1
      exact lintegral_congr fun z => by ring
  have hn : Measurable fun f => ENNReal.ofReal ((noise k f x)^2) :=
    (((measurable_pi_apply x).comp (noise_measurable k)).pow_const 2).ennreal_ofReal
  calc _ ≤ ∫⁻ f, 4*((up (G+1))⁻¹*I) + 2*ENNReal.ofReal ((noise k f x)^2) ∂gaussLaw := by
        refine lintegral_mono fun f => ?_
        refine (cmean_mono (h1 (noise k f x))).trans ?_
        rw [cmean_add_const a (hm.const_mul _)]
        gcongr
    _ = 4*((up (G+1))⁻¹*I) + 2*∫⁻ f, ENNReal.ofReal ((noise k f x)^2) ∂gaussLaw := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hn]
    _ ≤ _ := by gcongr; exact noise_sq hk x

end OracleCount.MenuSharp
