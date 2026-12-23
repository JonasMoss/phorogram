module

public import AlmostSure.MomentBase

/-! # The majorant as a weighted sum

`treeSum` is the majorant in the proof of `thin_majorant`, for given constants K of the cells. The
weights are deterministic. Their sum is `treeSum` for K = 1, and `tree_weights` bounds it.
`tree_moment` bounds the moments for random constants. -/

open MeasureTheory ProbabilityTheory Set Filter OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open H1Counts (phi share)
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ} {W : Set ℝ} {T A : ℝ} {d J : ℕ}

open Classical in
/-- The majorant from the constants K of the cells. -/
def treeSum (f : ℝ → ℝ) (W : Set ℝ) (T A : ℝ) (d J : ℕ) (K : ℕ → ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range (2^d), if Rel f W d k then T*K 0 k else 0) +
    ∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), if Rel f W (d+p) q then
      T/√((2:ℝ)^p)*(1/A^3*share f d p q (K (p+1) (2*q)) +
        1/A^3*share f d p q (K (p+1) (2*q+1))) else 0

theorem share_one {p q : ℕ} : share f d p q 1 = rate f d p q := by simp [share, rate]

theorem treeSum_nonneg (hT : 0 < T) (hA : 0 < A) {K : ℕ → ℕ → ℝ} (h : ∀ j k, 0 ≤ K j k) :
    0 ≤ treeSum f W T A d J K := by
  refine add_nonneg (Finset.sum_nonneg fun k _ => ?_)
    (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_)
  · split_ifs
    · exact mul_nonneg hT.le (h _ _)
    · exact le_rfl
  · split_ifs
    · have h1 : 0 ≤ share f d p q (K (p+1) (2*q)) := share_nonneg (h _ _)
      have h2 : 0 ≤ share f d p q (K (p+1) (2*q+1)) := share_nonneg (h _ _)
      positivity
    · exact le_rfl

open Classical in
/-- **The sum of the weights.** -/
theorem tree_weights (hD : Dens f g) (hT : 0 < T) (hA : 0 < A) (hA1 : A ≤ 1) (hW : MeasurableSet W)
    (hd : (2:ℝ)^d ≤ 2*T) (hdJ : (2:ℝ)^(d+J) ≤ T^3) :
    treeSum f W T A d J (fun _ _ => 1) ≤ 96/A^3*(T^2*((∫ x in Ioc 0 1 ∩ W, f x) +
      volume.real (Ioc 0 1 ∩ Pos f W)) + T*√T*√(√T)*((∫ x in (0:ℝ)..1, |g x|) + 1)) := by
  let TV := ∫ x in (0:ℝ)..1, |g x|
  have hTV : 0 ≤ TV := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => abs_nonneg _
  have hA3 : 1 ≤ 1/A^3 := (one_le_div (by positivity)).mpr (pow_le_one₀ hA.le hA1)
  have hone : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) := integrableOn_const (by simp)
  have hgi : IntegrableOn (fun x => |g x|) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hD.int 0 1).abs
  let I₀ := ∫ x in Ioc 0 1 ∩ W, f x
  let v := volume.real (Ioc 0 1 ∩ Pos f W)
  have hI₀ : 0 ≤ I₀ := setIntegral_nonneg (measurableSet_Ioc.inter hW) fun x _ => hD.nonneg x
  have hv : 0 ≤ v := measureReal_nonneg
  have e1 : (∑ k ∈ Finset.range (2^d), if Rel f W d k then T*1 else 0) ≤ 2*T^2*I₀ := by
    have h1 := rel_roots hD hW d
    have h2 := width_mul d
    push_cast at h2
    have h3 : 1 ≤ 2*T*width d := by
      rw [← h2]; exact mul_le_mul_of_nonneg_right hd (width_pos d).le
    calc _ = ((Finset.range (2^d)).filter fun k => Rel f W d k).card * (T*1) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.range (2^d)).filter fun k => Rel f W d k).card * (T*(2*T*width d)) := by
          gcongr
      _ = 2*T^2*(((Finset.range (2^d)).filter fun k => Rel f W d k).card * width d) := by ring
      _ ≤ _ := by gcongr
  have hJ : (J:ℝ) ≤ 20*√(√T) :=
    depth_small hT ((pow_le_pow_right₀ (by norm_num) (Nat.le_add_left J d)).trans hdJ)
  have e2 : (∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), if Rel f W (d+p) q then
      T/√((2:ℝ)^p)*(1/A^3*share f d p q 1 + 1/A^3*share f d p q 1) else 0) ≤
      1/A^3*2*(48*T^2*v + T*√T*((20*√(√T))*(TV+1))) := by
    let φm (p q : ℕ) := if Rel f W (d+p) q then
      phi (level' f d p q) * cellInt f (fun _ => 1) (d+p) q else 0
    let w (p q : ℕ) := cellInt f (fun x => |g x|) (d+p) q + cellInt f (fun _ => 1) (d+p) q
    have hw0 (p q) : 0 ≤ w p q := add_nonneg (cellInt_nonneg hD.cont (fun _ => abs_nonneg _) _ _)
      (cellInt_nonneg hD.cont (fun _ => zero_le_one) _ _)
    calc _ ≤ ∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)),
          1/A^3*2*(4*T^2*φm p q + T*√T*w p q) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q hq => ?_
          unfold φm
          split_ifs
          · have h1 := hD.rate_le hT hd (Finset.mem_range.mp hq)
            have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1/A^3*2)
            refine le_trans (le_of_eq ?_) h3
            rw [share_one]; ring
          · have := hw0 p q
            positivity
      _ = 1/A^3*2*(4*T^2*(∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), φm p q) +
          T*√T*∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), w p q) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 1/A^3*2*(4*T^2*(12*v) + T*√T*((J:ℝ)*(TV+1))) := by
          have h1 : (∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), φm p q) ≤ 12*v :=
            (rel_tree hD hW hone (fun _ => zero_le_one) d J).trans_eq (by simp [v])
          have h2 : (∑ p ∈ Finset.range J, ∑ q ∈ Finset.range (2^(d+p)), w p q) ≤
              (J:ℝ)*(TV+1) := by
            refine (Finset.sum_le_sum (g := fun _ => TV+1) fun p _ => ?_).trans_eq
              (by simp; ring)
            unfold w
            rw [Finset.sum_add_distrib]
            exact add_le_add (cellInt_total hD.cont hgi (fun _ => abs_nonneg _) _)
              ((cellInt_total hD.cont hone (fun _ => zero_le_one) _).trans (by simp))
          gcongr
      _ ≤ 1/A^3*2*(4*T^2*(12*v) + T*√T*((20*√(√T))*(TV+1))) := by gcongr
      _ = _ := by ring
  have h1 : 2*T^2*I₀ ≤ 1/A^3*(2*T^2*I₀) := le_mul_of_one_le_left (by positivity) hA3
  have h2 : 0 ≤ 1/A^3*(T*√T*√(√T)*(TV+1)) := by positivity
  have h3 : 0 ≤ 1/A^3*(T^2*I₀) := by positivity
  calc _ ≤ 1/A^3*(2*T^2*I₀) + 1/A^3*2*(48*T^2*v + T*√T*((20*√(√T))*(TV+1))) :=
        add_le_add (e1.trans h1) e2
    _ = 96/A^3*(T^2*(I₀ + v) + T*√T*√(√T)*(TV+1)) -
        (94*(1/A^3*(T^2*I₀)) + 56*(1/A^3*(T*√T*√(√T)*(TV+1)))) := by ring
    _ ≤ _ := by linarith

/-- **Moments of the majorant.** The norm is at most M times the sum of the weights. -/
theorem tree_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ} {M : ℝ} (hr : 1 ≤ r)
    (hM : 0 ≤ M) (hT : 0 < T) (hA : 0 < A) {K : ℕ → ℕ → Ω → ℝ} (h1 : ∀ j k, Mom μ r M 1 (K j k))
    (h4 : ∀ j k, Mom μ r M 1 fun x => K j k x ^ 4) :
    Mom μ r M (treeSum f W T A d J fun _ _ => 1)
      fun x => treeSum f W T A d J fun j k => K j k x := by
  classical
  have hs (p q j k : ℕ) : Mom μ r M (share f d p q 1) fun x => share f d p q (K j k x) := by
    unfold share
    split_ifs
    · have := (h4 j k).mul (c := 1/√(level' f d p q)^3) (by positivity)
      simpa [div_eq_inv_mul] using this
    · exact h1 j k
  refine Mom.add hr hM (Mom.sum _ hr hM fun k _ => Mom.ite _ fun _ => (h1 0 k).mul hT.le) ?_
  refine Mom.sum _ hr hM fun p _ => Mom.sum _ hr hM fun q _ => Mom.ite _ fun _ => ?_
  exact (((hs p q _ _).mul (by positivity)).add hr hM ((hs p q _ _).mul (by positivity))).mul
    (by positivity)

end OracleCount.AlmostSure
