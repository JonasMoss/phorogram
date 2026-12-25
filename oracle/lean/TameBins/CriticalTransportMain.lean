module

public import TameBins.CriticalTransport
import Mathlib.Tactic

/-!
# The transport between two near densities on [0,1]

`exists_map`: the increasing map that carries one density to another. `near_map`: if the densities
are near in C¹, the map is near the identity and D = g - φ ∘ S is small in C¹. Everything that
`Carry` needs follows from this, since S' = 1 + D / (φ ∘ S), and since the increments of g are at
least a constant times the length. `transport_goal` is the statement of block B.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
namespace CriticalTransport
variable {F G φ g : ℝ → ℝ} {m M c : ℝ}

/-! ### The map -/

theorem prim_lower (hF : Continuous F) (h : ∀ x, m ≤ F x) {x y : ℝ} (hxy : x ≤ y) :
    m * (y - x) ≤ prim F y - prim F x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨z, -, hz⟩ := exists_mean hF hlt
  rw [hz]; exact mul_le_mul_of_nonneg_right (h z) (sub_nonneg.mpr hxy)

/-- The distribution function of a density that is bounded below on the line. -/
theorem exists_iso (hF : Continuous F) (hm : 0 < m) (h : ∀ x, m ≤ F x) :
    ∃ P : ℝ ≃o ℝ, ∀ x, P x = prim F x := by
  have h1 : StrictMono (prim F) := fun x y hxy => by
    have := prim_lower hF h hxy.le
    have := mul_pos hm (sub_pos.mpr hxy)
    linarith
  have h2 : Function.Surjective (prim F) := by
    refine (prim_cont hF).surjective ?_ ?_
    · refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hm)
      filter_upwards [eventually_ge_atTop 0] with x hx
      simpa [prim_zero] using prim_lower hF h hx
    · refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hm)
      filter_upwards [eventually_le_atBot 0] with x hx
      have := prim_lower hF h hx
      rw [prim_zero] at this
      simp only [id]; linarith
  exact ⟨StrictMono.orderIsoOfSurjective _ h1 h2, fun x => rfl⟩

theorem exists_map {f' g' : ℝ → ℝ} (hF : Dens F f') (hG : Dens G g') (hm : 0 < m)
    (h1 : ∀ x, m ≤ F x) (h2 : ∀ x, m ≤ G x) :
    ∃ S : ℝ ≃o ℝ, S 0 = 0 ∧ S 1 = 1 ∧ (∀ x, prim F (S x) = prim G x) ∧
      (∀ x, HasDerivAt S (G x / F (S x)) x) ∧
      ∀ n, (iidLaw (densLaw G) n).map (fun X i => S (X i)) = iidLaw (densLaw F) n := by
  obtain ⟨P, hP⟩ := exists_iso hF.cont hm h1
  obtain ⟨Q, hQ⟩ := exists_iso hG.cont hm h2
  have key (x : ℝ) : prim F (P.symm (Q x)) = prim G x := by rw [← hP, P.apply_symm_apply, hQ]
  refine ⟨Q.trans P.symm, ?_, ?_, key, fun x => ?_, fun n => ?_⟩
  · change P.symm (Q 0) = 0
    rw [P.symm_apply_eq, hP, hQ, prim_zero, prim_zero]
  · change P.symm (Q 1) = 1
    rw [P.symm_apply_eq, hP, hQ, hF.prim_one, hG.prim_one]
  · have hd := HasDerivAt.of_local_left_inverse (f := prim F) (g := P.symm)
      P.symm.continuous.continuousAt (prim_deriv hF.cont (P.symm (Q x)))
      (hm.trans_le (h1 _)).ne' (Eventually.of_forall fun y => by rw [← hP, P.apply_symm_apply])
    have hq : HasDerivAt Q (G x) x := by
      rw [show (Q : ℝ → ℝ) = prim G from funext hQ]; exact prim_deriv hG.cont x
    have := hd.comp x hq
    rw [inv_mul_eq_div] at this
    exact this
  · have mP : Measurable fun (U : Fin n → ℝ) i => P.symm (U i) := Measurable.of_eval fun i =>
      P.symm.continuous.measurable.comp (measurable_pi_apply i)
    have mm {f : ℝ → ℝ} (hf : Continuous f) : Measurable fun (X : Fin n → ℝ) i => prim f (X i) :=
      Measurable.of_eval fun i => (prim_cont hf).measurable.comp (measurable_pi_apply i)
    have e1 := congrArg (Measure.map fun U i => P.symm (U i)) (hG.pi_map n)
    have e2 := congrArg (Measure.map fun U i => P.symm (U i)) (hF.pi_map n)
    rw [Measure.map_map mP (mm hG.cont)] at e1
    rw [Measure.map_map mP (mm hF.cont)] at e2
    refine Eq.trans ?_ (e1.trans (e2.symm.trans (Eq.trans ?_ Measure.map_id)))
    · congr 1; ext X i
      change P.symm (Q (X i)) = P.symm (prim G (X i)); rw [hQ]
    · congr 1; ext X i
      change P.symm (prim F (X i)) = X i; rw [← hP, P.symm_apply_apply]

/-! ### Bounds for one density -/

theorem smooth_der (h : Smooth01 φ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt φ (derivWithin φ (Icc 0 1) x) (Icc 0 1) x :=
  (h.smooth.differentiableOn one_ne_zero x hx).hasDerivWithinAt

theorem smooth_cont (h : Smooth01 φ) : ContinuousOn (derivWithin φ (Icc 0 1)) (Icc 0 1) :=
  h.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

theorem smooth_bounds (h : Smooth01 φ) : ∃ m M c : ℝ, 0 < m ∧ 1 ≤ M ∧ 0 < c ∧
    ∀ x ∈ Icc (0:ℝ) 1, m ≤ φ x ∧ φ x ≤ M ∧ c ≤ |derivWithin φ (Icc 0 1) x| ∧
      |derivWithin φ (Icc 0 1) x| ≤ M := by
  have hne : (Icc (0:ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  have c1 := h.smooth.continuousOn
  have c2 := (smooth_cont h).abs
  obtain ⟨a, ha, h1⟩ := isCompact_Icc.exists_isMinOn hne c1
  obtain ⟨b, hb, h2⟩ := isCompact_Icc.exists_isMaxOn hne c1
  obtain ⟨d, hd, h3⟩ := isCompact_Icc.exists_isMinOn hne c2
  obtain ⟨e, he, h4⟩ := isCompact_Icc.exists_isMaxOn hne c2
  exact ⟨φ a, max 1 (max (φ b) |derivWithin φ (Icc 0 1) e|), |derivWithin φ (Icc 0 1) d|,
    h.pos a ha, le_max_left _ _, abs_pos.mpr (h.slope d hd), fun x hx =>
    ⟨h1 hx, (h2 hx).trans ((le_max_left _ _).trans (le_max_right _ _)), h3 hx,
      (h4 hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- Increments of a function whose slope is bounded below. -/
theorem smooth_steep (h : Smooth01 g) (hc : ∀ x ∈ Icc (0:ℝ) 1, c ≤ |derivWithin g (Icc 0 1) x|)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) : c * |x - y| ≤ |g x - g y| := by
  wlog hxy : x < y generalizing x y
  · rcases (not_lt.mp hxy).eq_or_lt with rfl | hlt
    · simp
    · rw [abs_sub_comm x, abs_sub_comm (g x)]; exact this hy hx hlt
  have sub : Icc x y ⊆ Icc 0 1 := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope g (derivWithin g (Icc 0 1)) hxy
    (h.smooth.continuousOn.mono sub) fun z hz =>
      (smooth_der h (sub (Ioo_subset_Icc_self hz))).hasDerivAt
        (Icc_mem_nhds (hx.1.trans_lt hz.1) (hz.2.trans_le hy.2))
  have e' : g y - g x = derivWithin g (Icc 0 1) z * (y - x) := by
    rw [e, div_mul_cancel₀ _ (sub_pos.mpr hxy).ne']
  rw [abs_sub_comm x, abs_sub_comm (g x), e', abs_mul]
  exact mul_le_mul_of_nonneg_right (hc z (sub (Ioo_subset_Icc_self hz))) (abs_nonneg _)

theorem small {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), f ε ≤ η := by
  have : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [h0] at this
  exact this.eventually_le_const hη

/-! ### Two near densities -/

/-- The map between near densities is near the identity, and g - φ ∘ S is small in C¹. -/
theorem near_map (hφ : Smooth01 φ) (hm : 0 < m) (hM : 1 ≤ M)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, m ≤ φ x ∧ φ x ≤ M ∧ c ≤ |derivWithin φ (Icc 0 1) x| ∧
      |derivWithin φ (Icc 0 1) x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ ε ∧ ∀ g, Smooth01 g → C1Near φ g σ → ∀ S : ℝ ≃o ℝ, S 0 = 0 → S 1 = 1 →
      (∀ x, prim (ext φ) (S x) = prim (ext g) x) →
      (∀ x, HasDerivAt S (ext g x / ext φ (S x)) x) → ∀ x ∈ Icc (0:ℝ) 1,
        S x ∈ Icc (0:ℝ) 1 ∧ |S x - x| ≤ ε ∧ |g x - φ (S x)| ≤ ε ∧ |g x / φ (S x) - 1| ≤ ε ∧
        ∀ y ∈ Icc (0:ℝ) 1, |(g x - φ (S x)) - (g y - φ (S y))| ≤ ε * |x - y| := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (smooth_cont hφ)) (ε/2) (by positivity)
  have hev := (((small (f := fun σ => σ) (by fun_prop) rfl hε).and
    (small (f := fun σ => σ/m) (by fun_prop) (by simp) (lt_min hε hδ))).and
    ((small (f := fun σ => σ + M*(σ/m)) (by fun_prop) (by simp) hε).and
    (small (f := fun σ => (σ + M*(σ/m))/m) (by fun_prop) (by simp) hε))).and
    ((small (f := fun σ => M*((σ + M*(σ/m))/m) + σ) (by fun_prop) (by simp)
      (half_pos hε)).and self_mem_nhdsWithin)
  obtain ⟨σ, ⟨⟨k1, k2⟩, k3, k4⟩, k5, hσ⟩ := hev.exists
  replace hσ : 0 < σ := hσ
  have hM0 : 0 < M := by linarith
  refine ⟨σ, hσ, k1, fun g hg hn S h0 h1 hS hd => ?_⟩
  have mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : S x ∈ Icc (0:ℝ) 1 :=
    ⟨h0 ▸ S.monotone hx.1, h1 ▸ S.monotone hx.2⟩
  have cF := hφ.h1.dens.cont
  have cG := hg.h1.dens.cont
  have hF (x : ℝ) : m ≤ ext φ x := (hb _ (clip_mem x)).1
  have dist1 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |S x - x| ≤ σ/m := by
    have e : prim (ext φ) (S x) - prim (ext φ) x = ∫ t in (0:ℝ)..x, (ext g t - ext φ t) := by
      rw [hS, intervalIntegral.integral_sub (cG.intervalIntegrable _ _)
        (cF.intervalIntegrable _ _)]; rfl
    have h2 : |prim (ext φ) (S x) - prim (ext φ) x| ≤ σ := by
      rw [e, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := σ) fun t ht => ?_).trans ?_
      · rw [uIoc_of_le hx.1] at ht
        have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.trans hx.2⟩
        rw [ext_eq ht', ext_eq ht']; exact (hn t ht').1
      · rw [sub_zero, abs_of_nonneg hx.1]; exact mul_le_of_le_one_right hσ.le hx.2
    rw [le_div_iff₀ hm]
    rw [abs_le] at h2
    rcases le_total x (S x) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [prim_lower cF hF h]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [prim_lower cF hF h]
  have dist2 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |g x - φ (S x)| ≤ σ + M*(σ/m) := by
    have h2 : |φ x - φ (S x)| ≤ M * |x - S x| :=
      (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz => smooth_der hφ hz) (fun z hz => (hb z hz).2.2.2) (mem hx) hx
    have h3 := dist1 hx
    rw [abs_sub_comm] at h3
    calc _ ≤ |g x - φ x| + |φ x - φ (S x)| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add (hn x hx).1 (h2.trans (mul_le_mul_of_nonneg_left h3 hM0.le))
  have dist3 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |g x / φ (S x) - 1| ≤ (σ + M*(σ/m))/m := by
    have h2 := (hb _ (mem hx)).1
    have h3 := hm.trans_le h2
    rw [div_sub_one h3.ne', abs_div, abs_of_pos h3]
    exact div_le_div₀ (by positivity) (dist2 hx) hm h2
  intro x hx
  refine ⟨mem hx, (dist1 hx).trans (k2.trans (min_le_left _ _)), (dist2 hx).trans k3,
    (dist3 hx).trans k4, fun y hy => ?_⟩
  refine (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => g z - φ (S z)) (f' := fun z => derivWithin g (Icc 0 1) z -
      derivWithin φ (Icc 0 1) (S z) * (g z / φ (S z))) (fun z hz => ?_) (fun z hz => ?_) hy hx
  · have h2 := (hd z).hasDerivWithinAt (s := Icc 0 1)
    rw [ext_eq hz, ext_eq (mem hz)] at h2
    exact (smooth_der hg hz).sub ((smooth_der hφ (mem hz)).comp z h2 fun w hw => mem hw)
  · have a1 := (hn z hz).2
    have a2 := hu z hz (S z) (mem hz) (by
      rw [Real.dist_eq, abs_sub_comm]; exact (dist1 hz).trans (k2.trans (min_le_right _ _)))
    rw [Real.dist_eq] at a2
    have a3 : |derivWithin φ (Icc 0 1) (S z) * (g z / φ (S z) - 1)| ≤
        M*((σ + M*(σ/m))/m) := by
      rw [abs_mul]
      exact mul_le_mul (hb _ (mem hz)).2.2.2 (dist3 hz) (abs_nonneg _) hM0.le
    rw [Real.norm_eq_abs]
    rw [mul_sub, mul_one] at a3
    rw [abs_le] at *
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- Near densities are carried to each other with constants near 1 and 0. -/
theorem near_carry (hφ : Smooth01 φ) {κ η ϑ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hη : 0 < η)
    (hϑ : 0 < ϑ) : ∃ σ : ℝ, 0 < σ ∧ ∀ g, Smooth01 g → C1Near φ g σ → ∃ S : ℝ ≃o ℝ,
      Carry (ext φ) (ext g) (fun x => ext g x / ext φ (S x)) S (1+κ) η ∧
      (∀ x ∈ Icc (0:ℝ) 1, S x ∈ Icc (0:ℝ) 1 ∧ |S x - x| ≤ ϑ) ∧
      ∀ n, (iidLaw (densLaw (ext g)) n).map (fun X i => S (X i)) = iidLaw (densLaw (ext φ)) n := by
  obtain ⟨m, M, c, hm, hM, hc, hb⟩ := smooth_bounds hφ
  have hev := (((small (f := fun ε => ε) (by fun_prop) rfl hϑ).and
    (small (f := fun ε => ε) (by fun_prop) rfl (half_pos hm))).and
    ((small (f := fun ε => ε) (by fun_prop) rfl (half_pos hc)).and
    (small (f := fun ε => ε) (by fun_prop) rfl (half_pos hκ)))).and
    (((small (f := fun ε => ε/(c/2)) (by fun_prop) (by simp) (half_pos hκ)).and
    (small (f := fun ε => ε/m + ε*(M+ε+ε)/(m*m)) (by fun_prop) (by simp) hη)).and
      self_mem_nhdsWithin)
  obtain ⟨ε, ⟨⟨k1, k2⟩, k3, k4⟩, ⟨k5, k6⟩, hε⟩ := hev.exists
  replace hε : 0 < ε := hε
  obtain ⟨σ, hσ, hσε, H⟩ := near_map hφ hm hM hb hε
  refine ⟨σ, hσ, fun g hg hn => ?_⟩
  have lowG (x : ℝ) : m/2 ≤ ext g x := by
    have h1 := (hn _ (clip_mem x)).1
    have h2 := (hb _ (clip_mem x)).1
    rw [abs_le] at h1
    change m/2 ≤ g _; linarith [h1.1]
  have lowF (x : ℝ) : m ≤ ext φ x := (hb _ (clip_mem x)).1
  obtain ⟨S, s0, s1, s2, s3, s4⟩ := exists_map hφ.h1.dens hg.h1.dens (half_pos hm)
    (fun x => (half_le_self hm.le).trans (lowF x)) lowG
  have H' := H g hg hn S s0 s1 s2 s3
  have cF := hφ.h1.dens.cont
  have cG := hg.h1.dens.cont
  have cS := S.continuous
  have rat {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      |(g x - φ (S x)) - (g y - φ (S y))| ≤ κ/2 * |g x - g y| := by
    have h1 := (H' x hx).2.2.2.2 y hy
    have h2 : c/2 * |x - y| ≤ |g x - g y| := smooth_steep hg (fun z hz => by
      have h3 := (hn z hz).2
      have h4 := (hb z hz).2.2.1
      have h5 := abs_sub_abs_le_abs_sub (derivWithin φ (Icc 0 1) z) (derivWithin g (Icc 0 1) z)
      rw [abs_sub_comm] at h5
      linarith) hx hy
    calc _ ≤ ε * |x - y| := h1
      _ = ε/(c/2) * (c/2 * |x - y|) := by field_simp
      _ ≤ _ := mul_le_mul k5 h2 (by positivity) (by positivity)
  refine ⟨S, ⟨cF, cG, s0, s1, s3, ?_, s2, by linarith, ?_, ?_, ?_, ?_, ?_⟩,
    fun x hx => ⟨(H' x hx).1, (H' x hx).2.1.trans k1⟩, s4⟩
  · exact cG.div (cF.comp cS) fun x => (hm.trans_le (lowF _)).ne'
  · intro x hx
    obtain ⟨h1, -, -, h2, -⟩ := H' x hx
    simp only [ext_eq hx, ext_eq h1]
    rw [abs_le] at h2
    nlinarith [h2.1]
  · intro x hx
    obtain ⟨h1, -, -, h2, -⟩ := H' x hx
    simp only [ext_eq hx, ext_eq h1]
    rw [abs_le] at h2
    linarith [h2.2]
  · intro x hx y hy
    rw [ext_eq hx, ext_eq hy, ext_eq (H' x hx).1, ext_eq (H' y hy).1]
    have h1 := rat hx hy
    have h2 := abs_sub_abs_le_abs_sub (φ (S x) - φ (S y)) (g x - g y)
    rw [abs_sub_comm (φ (S x) - φ (S y)), show g x - g y - (φ (S x) - φ (S y)) =
      (g x - φ (S x)) - (g y - φ (S y)) by ring] at h2
    nlinarith [abs_nonneg (g x - g y)]
  · intro x hx y hy
    rw [ext_eq hx, ext_eq hy, ext_eq (H' x hx).1, ext_eq (H' y hy).1]
    have h1 := rat hx hy
    have h2 := abs_sub_abs_le_abs_sub (g x - g y) (φ (S x) - φ (S y))
    rw [show g x - g y - (φ (S x) - φ (S y)) =
      (g x - φ (S x)) - (g y - φ (S y)) by ring] at h2
    have h3 : (1-κ/2) * |g x - g y| ≤ |φ (S x) - φ (S y)| := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1+κ by linarith)
    have h5 : 1 ≤ (1+κ)*(1-κ/2) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 (abs_nonneg (g x - g y))
    linarith
  · intro x hx y hy
    obtain ⟨x1, -, x2, -, x3⟩ := H' x hx
    obtain ⟨y1, -, y2, -, -⟩ := H' y hy
    simp only [ext_eq hx, ext_eq hy, ext_eq x1, ext_eq y1]
    have px := (hb _ x1).1
    have py := (hb _ y1).1
    have px0 := hm.trans_le px
    have py0 := hm.trans_le py
    -- S' = 1 + D / (φ ∘ S)
    have e : g x / φ (S x) - g y / φ (S y) =
        ((g x - φ (S x)) - (g y - φ (S y))) / φ (S x) +
        (g y - φ (S y)) * (φ (S y) - φ (S x)) / (φ (S x) * φ (S y)) := by
      field_simp; ring
    have h1 := x3 y hy
    have h2 : |φ (S y) - φ (S x)| ≤ (M+ε+ε) * |x-y| := by
      have h3 : |g x - g y| ≤ (M+ε) * |x - y| :=
        (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun z hz => smooth_der hg hz) (fun z hz => by
            have h3 := (hn z hz).2
            have h4 := (hb z hz).2.2.2
            have h5 := abs_sub_abs_le_abs_sub (derivWithin g (Icc 0 1) z)
              (derivWithin φ (Icc 0 1) z)
            rw [Real.norm_eq_abs]; linarith) hy hx
      have h4 := abs_sub ((g x - φ (S x)) - (g y - φ (S y))) (g x - g y)
      rw [show (g x - φ (S x)) - (g y - φ (S y)) - (g x - g y) = φ (S y) - φ (S x) by ring] at h4
      linarith
    rw [e]
    have h5 : |((g x - φ (S x)) - (g y - φ (S y))) / φ (S x)| ≤ ε * |x-y| / m := by
      rw [abs_div, abs_of_pos px0]
      exact div_le_div₀ (by positivity) h1 hm px
    have h6 : |(g y - φ (S y)) * (φ (S y) - φ (S x)) / (φ (S x) * φ (S y))| ≤
        ε * ((M+ε+ε) * |x-y|) / (m*m) := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos px0 py0)]
      exact div_le_div₀ (by positivity) (mul_le_mul y2 h2 (abs_nonneg _) hε.le) (by positivity)
        (mul_le_mul px py hm.le px0.le)
    calc _ ≤ ε * |x-y| / m + ε * ((M+ε+ε) * |x-y|) / (m*m) :=
          (abs_add_le _ _).trans (add_le_add h5 h6)
      _ = (ε/m + ε*(M+ε+ε)/(m*m)) * |x-y| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k6 (abs_nonneg _)

/-! ### Block B -/

/-- Two losses that differ by a factor of at most L in both directions. -/
theorem near_factor {a b L ϑ : ℝ} (hb : 0 ≤ b) (hL : 1 ≤ L) (hϑ : L - 1 ≤ ϑ) (h1 : a ≤ L*b)
    (h2 : b ≤ L*a) : |a - b| ≤ ϑ*b := by
  have h3 := mul_le_mul_of_nonneg_right hϑ hb
  have h4 : (2-L)*b ≤ a := by
    refine le_of_mul_le_mul_left (le_trans ?_ h2) (by linarith : 0 < L)
    nlinarith [mul_nonneg (sq_nonneg (L-1)) hb]
  rw [abs_le]; constructor <;> linarith

end CriticalTransport

open CriticalTransport in
/-- **Block B.** The transport between near densities. -/
theorem transport_goal : TransportGoal := by
  intro φ hφ ϑ hϑ
  set κ := min 1 (ϑ/7)
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκϑ : κ ≤ ϑ/7 := min_le_right _ _
  obtain ⟨σ, hσ, H⟩ := near_carry hφ hκ hκ1 (half_pos hϑ) hϑ
  have hL : 1 ≤ (1+κ)^3 := one_le_pow₀ (by linarith)
  have hL' : (1+κ)^3 - 1 ≤ ϑ := by nlinarith [mul_nonneg hκ.le hκ.le]
  refine ⟨σ, hσ, fun g hg hn => ?_⟩
  obtain ⟨S, h, hS, hlaw⟩ := H g hg hn
  refine ⟨S, S.continuous.measurable, S.strictMono.strictMonoOn _, ?_, h.zero, h.one,
    fun x hx => ⟨(hS x hx).2, ?_⟩, fun n => ⟨?_, fun X hX => ⟨?_, fun B hB => ?_⟩⟩⟩
  · refine (contDiff_one_iff_deriv.mpr ⟨fun x => (h.der x).differentiableAt, ?_⟩).contDiffOn
    rw [show deriv S = _ from funext fun x => (h.der x).deriv]
    exact h.conts
  · have e {f : ℝ → ℝ} {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
        prim (OracleCount.ext f) y = ∫ t in (0:ℝ)..y, f t :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le hy.1] at ht
        exact ext_eq ⟨ht.1, ht.2.trans hy.2⟩
    rw [← e (hS x hx).1, ← e hx]; exact h.cdf x
  · have := hlaw n
    rwa [hφ.h1.law_ext, hg.h1.law_ext] at this
  · have := h.oracle X
    rw [oracleLoss_ext, oracleLoss_ext] at this
    exact near_factor (oracleLoss_nonneg _ _) hL hL' this.1 this.2
  · refine ⟨move_free h.zero h.one hB, ?_, occupied_move S X B, size_move S X B,
      fun b hb x hx => ?_⟩
    · have := h.hist hB X
      rw [GeneralPilot.histLoss_ext, GeneralPilot.histLoss_ext] at this
      exact near_factor (histLoss_nonneg _ _ _) hL hL' this.1 this.2
    · refine (h.gap_move hB (fun i => (hX i).1.le) (half_pos hϑ).le hb hx).trans ?_
      have hm : 0 ≤ n * sampleMass X b.1 b.2 := by rw [sampleMass_card]; positivity
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hm)
        (sub_nonneg.mpr (hB.proper b hb).2.1.le)
      nlinarith

end OracleCount.LineCount
