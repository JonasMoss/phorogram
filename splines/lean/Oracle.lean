import Mathlib

/-! Least squares in a real Hilbert space and sampling noise in orthonormal coordinates. -/
namespace Phorograms
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {f u v g : E}

def contrast (u v : E) : ℝ := ‖v‖ ^ 2 - 2 * ⟪u,v⟫

theorem fit_iff (hv : v ∈ K) :
    IsMinOn (contrast u) K v ↔ ‖u-v‖ = ⨅ w : K, ‖u-w.val‖ := by
  have eq (x : E) : contrast u x = ‖u-x‖ ^ 2 - ‖u‖ ^ 2 := by
    unfold contrast
    rw [norm_sub_sq_real]
    ring
  have lower : BddBelow (Set.range (fun w : K => ‖u-w.val‖)) :=
    ⟨0, by rintro _ ⟨x,rfl⟩; exact norm_nonneg _⟩
  constructor
  · intro h
    let _ : Nonempty K := ⟨⟨v,hv⟩⟩
    apply le_antisymm (le_ciInf fun w => ?_)
    · exact ciInf_le lower ⟨v,hv⟩
    have hh : contrast u v ≤ contrast u w.val := h w.property
    rw [eq, eq] at hh
    nlinarith [norm_nonneg (u-w.val)]
  · intro h w hw
    have hh : ‖u-v‖ ≤ ‖u-w‖ := by
      rw [h]
      exact ciInf_le lower ⟨w,hw⟩
    change contrast u v ≤ contrast u w
    rw [eq,eq]
    gcongr

theorem fit_exists (ne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (u : E) :
    ∃ v ∈ K, IsMinOn (contrast u) K v := by
  obtain ⟨v,hv,h⟩ := exists_norm_eq_iInf_of_complete_convex ne hc hK u
  exact ⟨v,hv,(fit_iff hv).mpr h⟩

/-- Sharp deterministic inequality. The noise is the representer of the
empirical minus population functional on the model. -/
theorem fit_oracle (hK : Convex ℝ K) (hv : v ∈ K) (hg : g ∈ K)
    (ξ : E) (fit : IsMinOn (contrast (f+ξ)) K v) :
    ‖v-f‖ ^ 2 ≤ ‖g-f‖ ^ 2 + ‖ξ‖ ^ 2 := by
  have h := (norm_eq_iInf_iff_real_inner_le_zero hK hv).mp
    ((fit_iff hv).mp fit) g hg
  have hsq := sq_nonneg ‖ξ + (g-v)‖
  rw [norm_add_sq_real, norm_sub_sq_real] at hsq
  rw [norm_sub_sq_real, norm_sub_sq_real]
  simp only [inner_sub_left, inner_add_left, inner_sub_right,
    real_inner_self_eq_norm_sq] at h hsq
  rw [real_inner_comm g f, real_inner_comm v f, real_inner_comm g v] at h
  linarith

/-- A selected nearest point depends continuously on the data vector.
In particular any two minimizers for the same input coincide. -/
theorem fit_dist {u' v' : E} (hK : Convex ℝ K) (hv : v ∈ K) (hv' : v' ∈ K)
    (fit : IsMinOn (contrast u) K v) (fit' : IsMinOn (contrast u') K v') :
    dist v v' ≤ dist u u' := by
  have a := (norm_eq_iInf_iff_real_inner_le_zero hK hv).mp ((fit_iff hv).mp fit) v' hv'
  have b := (norm_eq_iInf_iff_real_inner_le_zero hK hv').mp ((fit_iff hv').mp fit') v hv
  have c := real_inner_le_norm (u-u') (v-v')
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hz : v-v' = 0
  · simp [hz]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  apply le_trans _ c
  rw [← sq, norm_sub_sq_real]
  simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq] at a b ⊢
  rw [real_inner_comm v v'] at b
  linarith

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n : ℕ}

def avg (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ := (∑ i, X i ω) * (n : ℝ)⁻¹

lemma avg_L2 {X : Fin n → Ω → ℝ} (h : ∀ i, MemLp (X i) 2 μ) :
    MemLp (avg X) 2 μ :=
  (memLp_finsetSum Finset.univ (fun i _ => h i)).mul_const _

theorem avg_variance {X : Fin n → Ω → ℝ}
    (h : ∀ i, MemLp (X i) 2 μ) (hi : Pairwise fun i j => IndepFun (X i) (X j) μ) :
    Var[avg X; μ] = (∑ i, Var[X i; μ]) * ((n : ℝ)⁻¹)^2 := by
  have he : avg X = fun ω => (∑ i, X i) ω * (n : ℝ)⁻¹ := by
    ext ω
    simp [avg]
  rw [he, variance_mul_const, IndepFun.variance_sum (fun i _ => h i)
    (fun _ _ _ _ hij => hi hij)]
variable [Fintype ι] [IsProbabilityMeasure μ] {e : ι → E} {X : ι → Fin n → Ω → ℝ}

def noise (μ : Measure Ω) (e : ι → E) (X : ι → Fin n → Ω → ℝ) (ω : Ω) :=
  ∑ j, (avg (X j) ω - μ[avg (X j)]) • e j

omit [IsProbabilityMeasure μ] in
lemma noise_sq (he : Orthonormal ℝ e) (ω : Ω) :
    ‖noise μ e X ω‖ ^ 2 = ∑ j, (avg (X j) ω - μ[avg (X j)]) ^ 2 := by
  unfold noise
  rw [← real_inner_self_eq_norm_sq, he.inner_sum]
  simp [sq]

lemma noise_integrable (he : Orthonormal ℝ e) (h : ∀ j i, MemLp (X j i) 2 μ) :
    Integrable (fun ω => ‖noise μ e X ω‖ ^ 2) μ := by
  simp_rw [noise_sq he]
  exact integrable_finsetSum _ (fun j _ =>
    ((avg_L2 (h j)).sub (memLp_const _)).integrable_sq)

theorem noise_bound (he : Orthonormal ℝ e) (h : ∀ j i, MemLp (X j i) 2 μ)
    (hi : ∀ j, Pairwise fun i l => IndepFun (X j i) (X j l) μ)
    (hn : 0 < n) (M : ℝ) (hm : ∀ i, ∑ j, Var[X j i; μ] ≤ M) :
    (∫ ω, ‖noise μ e X ω‖ ^ 2 ∂μ) ≤ M / n := by
  simp_rw [noise_sq he]
  rw [integral_finsetSum]
  · have hv (j : ι) : (∫ ω, (avg (X j) ω - μ[avg (X j)]) ^ 2 ∂μ) =
        (∑ i, Var[X j i; μ]) * ((n : ℝ)⁻¹)^2 := by
      rw [← variance_eq_integral (avg_L2 (h j)).aemeasurable, avg_variance (h j) (hi j)]
    simp_rw [hv]
    rw [← Finset.sum_mul, Finset.sum_comm]
    apply (mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun i _ => hm i))
      (sq_nonneg ((n : ℝ)⁻¹))).trans
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by positivity
    apply le_of_eq
    field_simp
  · exact fun j _ => ((avg_L2 (h j)).sub (memLp_const _)).integrable_sq

omit [IsProbabilityMeasure μ] in
theorem fit_loss_measurable (h : ∀ j i, MemLp (X j i) 2 μ)
    (hK : Convex ℝ K) (hc : IsComplete K) (hg : g ∈ K) (est : Ω → E)
    (hv : ∀ ω, est ω ∈ K)
    (fit : ∀ ω, IsMinOn (contrast (f + noise μ e X ω)) K (est ω)) :
    AEStronglyMeasurable (fun ω => ‖est ω - f‖ ^ 2) μ := by
  choose P hP hfit using fit_exists ⟨g,hg⟩ hc hK
  have lip : LipschitzWith 1 P := LipschitzWith.of_dist_le_mul fun x y => by
    simpa using fit_dist hK (hP x) (hP y) (hfit x) (hfit y)
  have eq : est = fun ω => P (f + noise μ e X ω) := by
    ext ω
    apply dist_le_zero.mp
    simpa using fit_dist hK (hv ω) (hP _) (fit ω) (hfit (f + noise μ e X ω))
  have hm : AEStronglyMeasurable (noise μ e X) μ := by
    unfold noise
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    exact ((avg_L2 (h j)).aestronglyMeasurable.sub aestronglyMeasurable_const).smul
      aestronglyMeasurable_const
  rw [eq]
  exact ((lip.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_const.add hm)).sub aestronglyMeasurable_const).norm.pow 2

theorem risk_oracle (he : Orthonormal ℝ e) (h : ∀ j i, MemLp (X j i) 2 μ)
    (hi : ∀ j, Pairwise fun i l => IndepFun (X j i) (X j l) μ)
    (hn : 0 < n) (M : ℝ) (hm : ∀ i, ∑ j, Var[X j i; μ] ≤ M)
    (hK : Convex ℝ K) (hg : g ∈ K) (est : Ω → E)
    (hv : ∀ ω, est ω ∈ K)
    (fit : ∀ ω, IsMinOn (contrast (f + noise μ e X ω)) K (est ω))
    (meas : AEStronglyMeasurable (fun ω => ‖est ω - f‖ ^ 2) μ) :
    Integrable (fun ω => ‖est ω - f‖ ^ 2) μ ∧
    (∫ ω, ‖est ω - f‖ ^ 2 ∂μ) ≤ ‖g-f‖ ^ 2 + M / n := by
  have hu := (integrable_const (μ := μ) (‖g-f‖ ^ 2)).add (noise_integrable he h)
  have hd : ∀ ω, ‖est ω-f‖ ^ 2 ≤ ‖g-f‖ ^ 2 + ‖noise μ e X ω‖ ^ 2 :=
    fun ω => fit_oracle hK (hv ω) hg _ (fit ω)
  have hall := hu.mono' meas (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hd ω)
  refine ⟨hall, (integral_mono hall hu hd).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (noise_integrable he h)]
  simpa using add_le_add_right (noise_bound he h hi hn M hm) (‖g-f‖ ^ 2)
/-- A pointwise sum-of-squares bound is sufficient, even for unbounded densities. -/
theorem variance_from_leverage (h : ∀ j i, MemLp (X j i) 2 μ)
    (M : ℝ) (lev : ∀ i, ∀ᵐ ω ∂μ, ∑ j, (X j i ω)^2 ≤ M) (i : Fin n) :
    ∑ j, Var[X j i; μ] ≤ M := by
  calc
    _ ≤ ∑ j, ∫ ω, (X j i ω)^2 ∂μ :=
      Finset.sum_le_sum fun j _ => variance_le_expectation_sq (h j i).aestronglyMeasurable
    _ = ∫ ω, ∑ j, (X j i ω)^2 ∂μ :=
      (integral_finsetSum _ (fun j _ => (h j i).integrable_sq)).symm
    _ ≤ ∫ _ : Ω, M ∂μ := integral_mono_ae
      (integrable_finsetSum _ fun j _ => (h j i).integrable_sq) (integrable_const _) (lev i)
    _ = M := by simp

/-- On the model span the shifted contrast is exactly empirical least squares
provided the observation coordinates have the population coefficients as means. -/
theorem empirical_contrast (he : Orthonormal ℝ e) (h : ∀ j i, MemLp (X j i) 2 μ)
    (hn : 0 < n) (mean : ∀ j i, μ[X j i] = ⟪f,e j⟫)
    (a : ι → ℝ) (ω : Ω) :
    contrast (f + noise μ e X ω) (∑ j, a j • e j) =
      ‖∑ j, a j • e j‖ ^ 2 - 2 * ∑ j, a j * avg (X j) ω := by
  have hm (j : ι) : μ[avg (X j)] = ⟪f,e j⟫ := by
    unfold avg
    rw [integral_mul_const, integral_finsetSum _ (fun i _ => (h j i).integrable (by norm_num))]
    simp only [mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  unfold contrast noise
  rw [inner_add_left, he.inner_sum, inner_sum, ← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right, hm]
  simp
  ring

/-- Projecting a fit onto any convex set containing the target cannot hurt. -/
theorem postprocess (hK : Convex ℝ K) (hv : v ∈ K) (hf : f ∈ K)
    (fit : IsMinOn (contrast u) K v) : ‖v-f‖ ^ 2 ≤ ‖u-f‖ ^ 2 := by
  have hh : IsMinOn (contrast (f+(u-f))) K v := by simpa using fit
  simpa using fit_oracle hK hv hf (u-f) hh
end
end Phorograms
