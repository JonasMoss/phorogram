module

public import RegularSecond.LineSpline.Convert

/-! # The kernel exists

The splines are a closed subspace of L², because point values are bounded. The kernel comes from the
Riesz theorem and the projection from the projection theorem. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U Ω : Set ℝ} {s s' f : ℝ → ℝ} {δ x y : ℝ} {j : ℤ}

theorem ls_comb (H : LineSpline Ω δ s) (H' : LineSpline Ω δ s') (a b : ℝ) :
    LineSpline Ω δ fun x => a * s x + b * s' x :=
  ⟨fun x hx => by simp [H.outside x hx, H'.outside x hx], (H.sq.const_mul a).add (H'.sq.const_mul b),
    fun j hj x hx => by simp only [H.linear j hj x hx, H'.linear j hj x hx]; ring⟩

/-- **Point values are bounded.** -/
theorem ls_eval (P : Pair Ω U) (hδ : 0 < δ) (H : LineSpline Ω δ s) (hy : y ∈ Ω) :
    |s y| ≤ 3 * √(4 / δ * ∫ x, s x ^ 2) := by
  have hU := P.dom
  have h1 : ∀ x ∈ U, |s x| ≤ √(4 / δ * ∫ x, s x ^ 2) := fun x hx => by
    refine abs_le_sqrt ?_
    have h2 := (to_spl P hδ H).sup hU hδ x
    rw [indicator_of_mem hx] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) H.sq.integrable_sq
      (.of_forall fun t => ?_)
    dsimp only
    by_cases ht : t ∈ U
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]; simp [sq_nonneg]
  set r := √(4 / δ * ∫ x, s x ^ 2)
  have hr : 0 ≤ r := sqrt_nonneg _
  by_cases h : y ∈ U
  · linarith [h1 y h]
  · rcases P with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (mem_univ _) h
    · have h0 : y = 0 := le_antisymm (not_lt.mp h) hy
      subst h0
      have h2 := H.linear 0 (by simp) (δ / 2) (by constructor <;> push_cast <;> linarith)
      push_cast at h2
      rw [zero_mul, zero_add, one_mul, sub_zero, div_right_comm, div_self hδ.ne'] at h2
      have h3 := abs_le.mp (h1 δ hδ)
      have h4 := abs_le.mp (h1 (δ / 2) (half_pos hδ))
      rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

theorem sq_norm {u : Lp ℝ 2 (volume : Measure ℝ)} (h : u =ᵐ[volume] s) : ∫ x, s x ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]; simp [pow_two]

theorem inner_eq {u w : Lp ℝ 2 (volume : Measure ℝ)} (h : u =ᵐ[volume] s) (h' : w =ᵐ[volume] s') :
    inner ℝ u w = ∫ x, s x * s' x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h, h'] with x hx hx'
  rw [hx, hx']; simp [mul_comm]

/-- The splines as a subspace of L². -/
def spl (Ω : Set ℝ) (δ : ℝ) : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) where
  carrier := {u | ∃ s, LineSpline Ω δ s ∧ u =ᵐ[volume] s}
  add_mem' := by
    rintro u w ⟨s, h1, h2⟩ ⟨s', h3, h4⟩
    refine ⟨_, ls_comb h1 h3 1 1, ?_⟩
    filter_upwards [h2, h4, Lp.coeFn_add u w] with x a b c
    rw [c, Pi.add_apply, a, b]; ring
  zero_mem' := by
    refine ⟨fun _ => 0, ⟨fun _ _ => rfl, .zero, fun _ _ _ _ => by simp⟩, ?_⟩
    exact Lp.coeFn_zero _ _ _
  smul_mem' := by
    rintro c u ⟨s, h1, h2⟩
    refine ⟨_, ls_comb h1 h1 c 0, ?_⟩
    filter_upwards [h2, Lp.coeFn_smul c u] with x a b
    rw [b, Pi.smul_apply, a]; simp

theorem ls_dist (P : Pair Ω U) (hδ : 0 < δ) {u w : Lp ℝ 2 (volume : Measure ℝ)} (H : LineSpline Ω δ s)
    (H' : LineSpline Ω δ s') (h : u =ᵐ[volume] s) (h' : w =ᵐ[volume] s') (hy : y ∈ Ω) :
    |s y - s' y| ≤ 3 * √(4 / δ) * ‖u - w‖ := by
  have h1 := ls_eval P hδ (ls_comb H H' 1 (-1)) hy
  have h2 : (u - w : Lp ℝ 2 (volume : Measure ℝ)) =ᵐ[volume] fun x => 1 * s x + -1 * s' x := by
    filter_upwards [h, h', Lp.coeFn_sub u w] with x a b c
    rw [c, Pi.sub_apply, a, b]; ring
  rw [sq_norm h2, sqrt_mul (by positivity), sqrt_sq (norm_nonneg _), ← mul_assoc] at h1
  rwa [show s y - s' y = 1 * s y + -1 * s' y by ring]

theorem spl_closed (P : Pair Ω U) (hδ : 0 < δ) : IsClosed (spl Ω δ : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  classical
  refine IsSeqClosed.isClosed fun u w hu hw => ?_
  choose σ h1 h2 using hu
  have hc (y : ℝ) (hy : y ∈ Ω) : ∃ l, Tendsto (fun n => σ n y) atTop (𝓝 l) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    have hK : 0 < 3 * √(4 / δ) + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw.cauchySeq (ε / (3 * √(4 / δ) + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h3 := ls_dist P hδ (h1 m) (h1 n) (h2 m) (h2 n) hy
    have h4 := hN m hm n hn
    rw [dist_eq_norm, lt_div_iff₀ hK] at h4
    rw [Real.dist_eq]
    nlinarith [norm_nonneg (u m - u n)]
  choose! L hL using hc
  have h3 (x : ℝ) : Tendsto (fun n => σ n x) atTop (𝓝 (if x ∈ Ω then L x else 0)) := by
    by_cases hx : x ∈ Ω
    · rw [ite_eq_left hx]; exact hL x hx
    · rw [ite_eq_right hx]; simp only [(h1 _).outside x hx, tendsto_const_nhds]
  have hae : w =ᵐ[volume] fun x => if x ∈ Ω then L x else 0 := by
    obtain ⟨φ, hφ, h4⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
    filter_upwards [h4, ae_all_iff.mpr h2] with x hx h5
    simp only [h5] at hx
    exact tendsto_nhds_unique hx ((h3 x).comp hφ.tendsto_atTop)
  refine ⟨_, ⟨fun x hx => ite_eq_right hx, (Lp.memLp w).ae_eq hae, fun j hj x hx => ?_⟩, hae⟩
  refine tendsto_nhds_unique (h3 x) ?_
  simp only [(h1 _).linear j hj x hx]
  exact (h3 _).add (((h3 _).sub (h3 _)).const_mul _)

theorem spl_complete (P : Pair Ω U) (hδ : 0 < δ) : CompleteSpace (spl Ω δ) :=
  (spl_closed P hδ).completeSpace_coe

/-- **The kernel exists.** -/
theorem exists_kernel (P : Pair Ω U) (hδ : 0 < δ) : ∃ k, SplineKernel Ω δ k := by
  classical
  have hcs := spl_complete P hδ
  choose r h1 h2 using fun u : spl Ω δ => u.2
  have huniq (u : spl Ω δ) (s : ℝ → ℝ) (hs : LineSpline Ω δ s) (h : u.1 =ᵐ[volume] s) (y : ℝ) (hy : y ∈ Ω) :
      r u y = s y := by
    have := ls_dist P hδ (h1 u) hs (h2 u) h hy
    rw [sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  have key (y : ℝ) (hy : y ∈ Ω) : ∃ κ, LineSpline Ω δ κ ∧ ∀ s, LineSpline Ω δ s → ∫ x, κ x * s x = s y := by
    let ℓ : spl Ω δ →ₗ[ℝ] ℝ :=
      { toFun := fun u => r u y
        map_add' := fun u w => by
          refine (huniq _ _ (ls_comb (h1 u) (h1 w) 1 1) ?_ y hy).trans (by ring)
          filter_upwards [h2 u, h2 w, Lp.coeFn_add u.1 w.1] with x a b c
          rw [Submodule.coe_add, c, Pi.add_apply, a, b]; ring
        map_smul' := fun c u => by
          refine (huniq _ _ (ls_comb (h1 u) (h1 u) c 0) ?_ y hy).trans (by simp)
          filter_upwards [h2 u, Lp.coeFn_smul c u.1] with x a b
          rw [Submodule.coe_smul, b, Pi.smul_apply, a]; simp }
    let ℓ' : StrongDual ℝ (spl Ω δ) := ℓ.mkContinuous (3 * √(4 / δ)) fun u => by
      have h3 := ls_eval P hδ (h1 u) hy
      rw [sq_norm (h2 u), sqrt_mul (by positivity), sqrt_sq (norm_nonneg _), ← mul_assoc] at h3
      exact h3
    let κ := (InnerProductSpace.toDual ℝ (spl Ω δ)).symm ℓ'
    refine ⟨r κ, h1 κ, fun s hs => ?_⟩
    let u : spl Ω δ := ⟨hs.sq.toLp s, s, hs, hs.sq.coeFn_toLp⟩
    have h4 : inner ℝ κ u = ℓ' u := InnerProductSpace.toDual_symm_apply
    have h5 : ℓ' u = r u y := rfl
    rw [← huniq u s hs hs.sq.coeFn_toLp y hy, ← h5, ← h4, Submodule.coe_inner]
    exact (inner_eq (h2 κ) hs.sq.coeFn_toLp).symm
  choose! κ h3 h4 using key
  refine ⟨fun x y => κ y x, fun y hy => h3 y hy, fun s hs y hy => h4 y hy s hs⟩

/-- **The projection exists.** -/
theorem exists_proj (P : Pair Ω U) (hδ : 0 < δ) (hf : MemLp f 2 volume) :
    ∃ p, Spl U δ p ∧ ∀ s, Spl U δ s → ∫ x, s x * (f x - p x) = 0 := by
  have hcs := spl_complete P hδ
  let u := hf.toLp f
  obtain ⟨p, h1, h2⟩ := ((spl Ω δ).starProjection_apply_mem u)
  have hin : (spl Ω δ).starProjection u =ᵐ[volume] U.indicator p := by
    filter_upwards [h2, P.ae] with x hx h3
    rw [hx]
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, h1.outside x fun h' => h (h3 h')]
  refine ⟨_, to_spl P hδ h1, fun s hs => ?_⟩
  obtain ⟨s₀, h3, h4⟩ := of_spl P hδ hs
  have h5 := (spl Ω δ).sub_starProjection_mem_orthogonal u
  have h6 : hs.sq.toLp s ∈ spl Ω δ := ⟨s₀, h3, by
    filter_upwards [hs.sq.coeFn_toLp, P.ae] with x hx h7
    rw [hx]
    by_cases h : x ∈ U
    · exact (h4 x h).symm
    · rw [hs.off x h, h3.outside x fun h' => h (h7 h')]⟩
  refine Eq.trans (inner_eq hs.sq.coeFn_toLp ?_).symm (((spl Ω δ).mem_orthogonal _).mp h5 _ h6)
  filter_upwards [Lp.coeFn_sub u ((spl Ω δ).starProjection u), hf.coeFn_toLp, hin] with x a b c
  rw [a, Pi.sub_apply, b, c]

end OracleCount.RegularSecond.LineSpline
