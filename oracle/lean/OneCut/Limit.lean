module
public import OneCut.Cells
import SharpRisk.Weak
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-! # The best price for a density

`densityWorth Q θ f` is the integral of (f |f'|)^(2/3) times the best price `rate Q (θ f)`.

* `worth_limit'`: it is the limit of the best prices of the piecewise linear approximations.
* `worth_small`: for small θ it is lower than its value without information by θ² times
  (k-1)/(18 μ t⋆) ∫ f^(8/3) |f'|^(2/3), up to a smaller error. -/
open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Patterns HaarRisk SharpRisk GeneralPilot HaarRisk.NodalGrid

variable {Q : Pattern} {f : ℝ → ℝ} {θ θ₁ M : ℝ}

/-- Best price for the density f, per unit of the scale. -/
def densityWorth (Q : Pattern) (θ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, weight (deriv f x) (ext f x)*rate Q (θ*ext f x)

/-- θ₁ is small enough for the pattern. -/
structure Small (Q : Pattern) (θ₁ : ℝ) : Prop where
  pos : 0 < θ₁
  le : θ₁ ≤ 1/8
  sep : ∀ θ ≤ θ₁, Sep Q θ
  cont : ContinuousOn (rate Q) (Ioc 0 θ₁)

theorem exists_small (hd : DenseCut Q) : ∃ θ₁, Small Q θ₁ := by
  obtain ⟨θ₀,h0,h1,hs⟩ := exists_sep Q
  exact ⟨θ₀/2,by linarith,by linarith,fun θ h => hs θ (by linarith),
    (rate_cont hd h0 h1 hs).mono fun θ h => ⟨h.1,by linarith [h.2]⟩⟩

theorem rate_mem (hd : DenseCut Q) (h : Small Q θ₁) (h0 : 0 < θ) (h1 : θ ≤ θ₁) :
    rate Q θ ∈ Icc 0 (fixedRate Q) := by
  have h2 := gainRate_nonneg hd h0 (h1.trans h.le)
  exact ⟨rate_nonneg hd (h.sep θ h1) h0 (h1.trans h.le),by unfold rate; linarith⟩

theorem weight_nonneg (a : ℝ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ weight a b :=
  rpow_nonneg (mul_nonneg (abs_nonneg _) hb) _

theorem weight_zero (a : ℝ) : weight a 0 = 0 := by
  simp [weight,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]

theorem weight_le (a v : ℝ) : weight a (v^2) ≤ a^2+v^2 := by
  have h := geom_mean_le_arith_mean2_weighted (w₁ := 1/3) (w₂ := 2/3) (p₁ := a^2) (p₂ := v^2)
    (by norm_num) (by norm_num) (sq_nonneg _) (sq_nonneg _) (by norm_num)
  have e : (a^2)^(1/3:ℝ) = |a|^(2/3:ℝ) := by
    rw [← sq_abs,← rpow_natCast,← rpow_mul (abs_nonneg _)]; norm_num
  rw [weight,mul_rpow (abs_nonneg _) (sq_nonneg _),← e]
  nlinarith [sq_nonneg a,sq_nonneg v]

/-- The integrand, with θ v² cut off at θ₁. -/
def clipped (Q : Pattern) (θ₁ θ a v : ℝ) : ℝ := weight a (v^2)*rate Q (min (θ*v^2) θ₁)

theorem clipped_eq (a : ℝ) {v : ℝ} (h : θ*v^2 ≤ θ₁) :
    clipped Q θ₁ θ a v = weight a (v^2)*rate Q (θ*v^2) := by rw [clipped,min_eq_left h]

theorem clipped_mem (hd : DenseCut Q) (h : Small Q θ₁) (hθ : 0 < θ) (a v : ℝ) :
    clipped Q θ₁ θ a v ∈ Icc 0 (fixedRate Q*weight a (v^2)) := by
  by_cases hv : v = 0
  · simp [clipped,hv,weight_zero]
  have hm := rate_mem hd h (lt_min (by positivity : 0 < θ*v^2) h.pos) (min_le_right _ _)
  have hw := weight_nonneg a (sq_nonneg v)
  exact ⟨mul_nonneg hw hm.1,(mul_le_mul_of_nonneg_left hm.2 hw).trans_eq (mul_comm _ _)⟩

theorem weight_cont : Continuous fun z : ℝ × ℝ => weight z.1 (z.2^2) := by
  unfold weight
  exact (by fun_prop : Continuous fun z : ℝ × ℝ => |z.1| * z.2^2).rpow_const
    fun _ => .inr (by norm_num)

theorem clipped_cont (hd : DenseCut Q) (h : Small Q θ₁) (hθ : 0 < θ) :
    Continuous fun z : ℝ × ℝ => clipped Q θ₁ θ z.1 z.2 := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hv : z.2 = 0
  · have h0 : clipped Q θ₁ θ z.1 z.2 = 0 := by simp [clipped,hv,weight_zero]
    have hl : Tendsto (fun z : ℝ × ℝ => fixedRate Q*weight z.1 (z.2^2)) (𝓝 z) (𝓝 0) := by
      have := (weight_cont.const_mul (fixedRate Q)).tendsto z
      simpa [hv,weight_zero] using this
    rw [ContinuousAt,h0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun z => (clipped_mem hd h hθ _ _).1) fun z => (clipped_mem hd h hθ _ _).2
  · refine weight_cont.continuousAt.mul ?_
    have hU : IsOpen {z : ℝ × ℝ | z.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    have hc : ContinuousOn (fun z : ℝ × ℝ => rate Q (min (θ*z.2^2) θ₁)) {z | z.2 ≠ 0} := by
      refine h.cont.comp (by fun_prop) fun z hz => ⟨lt_min ?_ h.pos,min_le_right _ _⟩
      have : z.2 ≠ 0 := hz
      positivity
    exact hc.continuousAt (hU.mem_nhds hv)

/-! ### Integrals of functions of two sequences that converge in square mean -/

theorem square_limit {μ : Measure ℝ} [IsFiniteMeasure μ] {u : ℕ → ℝ → ℝ} {a : ℝ → ℝ}
    (hi : ∀ n, Integrable (fun x => (u n x-a x)^2) μ)
    (hl : Tendsto (fun n => ∫ x, (u n x-a x)^2 ∂μ) atTop (𝓝 0)) : TendstoInMeasure μ u atTop a := by
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε he
  have hlim := hl.div_const (ε^2)
  rw [zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => measureReal_nonneg) fun n => ?_
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _))
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun x => sq_nonneg _)) (hi n) (ε^2))
  intro x hx
  rw [mem_ofPred,Real.dist_eq] at hx
  exact (pow_le_pow_left₀ he.le hx 2).trans_eq (sq_abs _)

theorem mass_limit {μ : Measure ℝ} [IsFiniteMeasure μ] {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hC : 0 ≤ C) (h0 : ∀ z, 0 ≤ φ z) (hb : ∀ z, φ z ≤ C*(z.1^2+z.2^2)) {u w : ℕ → ℝ → ℝ}
    {a v : ℝ → ℝ} (hu : ∀ n, MemLp (u n) 2 μ) (hw : ∀ n, MemLp (w n) 2 μ) (ha : MemLp a 2 μ)
    (hv : MemLp v 2 μ) (hu' : Tendsto (fun n => ∫ x, (u n x-a x)^2 ∂μ) atTop (𝓝 0))
    (hw' : Tendsto (fun n => ∫ x, (w n x-v x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, φ (u n x,w n x) ∂μ) atTop (𝓝 (∫ x, φ (a x,v x) ∂μ)) := by
  have hi n : Integrable (fun x => (u n x-a x)^2) μ := ((hu n).sub ha).integrable_sq
  have hj n : Integrable (fun x => (w n x-v x)^2) μ := ((hw n).sub hv).integrable_sq
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ,hψ,h1⟩ := ((square_limit hi hu').comp hns).exists_seq_tendsto_ae
  obtain ⟨χ,hχ,h2⟩ := ((square_limit hj hw').comp (hns.comp hψ.tendsto_atTop)).exists_seq_tendsto_ae
  let σ := fun n => ns (ψ (χ n))
  have hσ : Tendsto σ atTop atTop := hns.comp (hψ.tendsto_atTop.comp hχ.tendsto_atTop)
  refine ⟨ψ ∘ χ,?_⟩
  let H := fun x => 2*C*(a x^2+v x^2)
  let V := fun n x => (u n x-a x)^2+(w n x-v x)^2
  have hH : Integrable H μ := (ha.integrable_sq.add hv.integrable_sq).const_mul _
  have hV n : Integrable (V n) μ := (hi n).add (hj n)
  refine SharpRisk.pratt (G := fun n x => H x+2*C*V (σ n) x) (G' := H)
    (fun n => hφ.comp_aestronglyMeasurable ((hu _).aestronglyMeasurable.prodMk (hw _).aestronglyMeasurable))
    (fun n => hH.add ((hV _).const_mul _)) hH (fun n => ae_of_all _ fun x => h0 _)
    (fun n => ae_of_all _ fun x => ?_) ?_ ?_ ?_
  · refine (hb _).trans ?_
    simp only [H,V,Function.comp_apply]
    change C*(u (σ n) x^2+w (σ n) x^2) ≤ _
    nlinarith [mul_nonneg hC (sq_nonneg (u (σ n) x-2*a x)),
      mul_nonneg hC (sq_nonneg (w (σ n) x-2*v x))]
  · filter_upwards [h1,h2] with x hx hy
    exact (hφ.tendsto _).comp ((hx.comp hχ.tendsto_atTop).prodMk_nhds hy)
  · filter_upwards [h1,h2] with x hx hy
    have hx' : Tendsto (fun n => u (σ n) x) atTop (𝓝 (a x)) := hx.comp hχ.tendsto_atTop
    have hy' : Tendsto (fun n => w (σ n) x) atTop (𝓝 (v x)) := hy
    have hl := (((hx'.sub_const (a x)).pow 2).add ((hy'.sub_const (v x)).pow 2)).const_mul (2*C)
    simpa using hl.const_add (H x)
  · have ht := (((hu'.add hw').comp hσ).const_mul (2*C)).const_add (∫ x, H x ∂μ)
    simp only [add_zero,mul_zero,Function.comp_apply] at ht
    refine ht.congr fun n => ?_
    refine Eq.symm ((integral_add hH ((hV _).const_mul _)).trans (congrArg _ ?_))
    exact (integral_const_mul _ _).trans (congrArg _ (integral_add (hi _) (hj _)))

/-! ### The approximations -/

theorem exists_top (hf : H1Density f) : ∃ M > 0, ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hf.dens.cont.continuousOn
  exact ⟨max M 1,lt_max_of_lt_right one_pos,fun x hx => (hM (mem_image_of_mem _ hx)).trans
    (le_max_left _ _)⟩

/-- The noise rate of a cell is at most the largest value of the density. -/
theorem level2_le (hf : H1Density f) (hM : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ M) {J i : ℕ}
    (hi : i < J) : level2 J f i ≤ M := by
  have hJ : 0 < (J:ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have h0 : 0 ≤ M := (hf.dens.nonneg 0).trans (hM 0 ⟨le_rfl,zero_le_one⟩)
  have hc : Continuous fun x => √(ext f x) := hf.dens.cont.sqrt
  have hl : (i:ℝ)/J ≤ ((i+1:ℕ):ℝ)/J := by gcongr; exact_mod_cast i.le_succ
  have h1 : ((i+1:ℕ):ℝ)/J ≤ 1 := (div_le_one hJ).mpr (by exact_mod_cast hi)
  have e : side J (amp f) i = J*∫ x in (i:ℝ)/J..((i+1:ℕ):ℝ)/J, √(ext f x) := by
    rw [side,amp,prim_sub hc]
  have a1 : 0 ≤ ∫ x in (i:ℝ)/J..((i+1:ℕ):ℝ)/J, √(ext f x) :=
    intervalIntegral.integral_nonneg_of_forall hl fun _ => sqrt_nonneg _
  have a2 : ∫ x in (i:ℝ)/J..((i+1:ℕ):ℝ)/J, √(ext f x) ≤ √M*(1/J) := by
    refine (intervalIntegral.integral_mono_on hl (hc.intervalIntegrable _ _)
      intervalIntegrable_const fun x hx => sqrt_le_sqrt
        (hM x ⟨(by positivity : (0:ℝ) ≤ i/J).trans hx.1,hx.2.trans h1⟩)).trans_eq ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
    push_cast; field_simp; ring
  have a3 : side J (amp f) i ≤ √M := by
    rw [e]
    refine (mul_le_mul_of_nonneg_left a2 hJ.le).trans_eq ?_
    field_simp
  have a4 : 0 ≤ side J (amp f) i := by rw [e]; exact mul_nonneg hJ.le a1
  exact (pow_le_pow_left₀ a4 a3 2).trans_eq (sq_sqrt h0)

theorem nodalWorth_eq (hf : H1Density f) (hM : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ M) (hθ : 0 < θ)
    (h : θ*M ≤ θ₁) {J : ℕ} (hJ : 0 < J) : nodalWorth Q θ J f =
      ∫ x in Ioc (0:ℝ) 1, clipped Q θ₁ θ (deriv (nodal J f) x) (nodalNoise J f x) := by
  rw [nodalWorth,intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hn : (range fun i : ℕ => ((i:ℝ)+1)/J).Countable := countable_range _
  have h1 : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), x ∉ range fun i : ℕ => ((i:ℝ)+1)/J :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (hn.measure_zero volume))
  filter_upwards [h1,ae_restrict_mem measurableSet_Ioc] with x hx hx1
  obtain ⟨i,hi,hc⟩ : ∃ i < J, x ∈ NodalGrid.cell J i := by
    have hp : 0 < x*J := mul_pos hx1.1 hj
    have hk : 0 < ⌈x*J⌉₊ := Nat.ceil_pos.mpr hp
    have a1 : x*J ≤ ⌈x*J⌉₊ := Nat.le_ceil _
    have a2 : (⌈x*J⌉₊:ℝ) < x*J+1 := Nat.ceil_lt_add_one hp.le
    have a3 : ⌈x*J⌉₊ ≤ J := Nat.ceil_le.mpr (mul_le_of_le_one_left hj.le hx1.2)
    have a4 : ((⌈x*J⌉₊-1 : ℕ):ℝ) = (⌈x*J⌉₊:ℝ)-1 := by
      push_cast [Nat.cast_sub (show 1 ≤ ⌈x*J⌉₊ from hk)]; ring
    refine ⟨⌈x*J⌉₊-1,by omega,(div_lt_iff₀ hj).mpr (by rw [a4]; linarith),?_⟩
    refine lt_of_le_of_ne ((le_div_iff₀ hj).mpr (by rw [a4]; linarith)) fun h => hx ⟨_,h.symm⟩
  have d1 : deriv (nodal J f) x = side J f i := (hatSum_hasDerivAt hi (fun k => f (k/J)) hc).deriv
  have d2 : nodalNoise J f x = side J (amp f) i :=
    (hatSum_hasDerivAt hi (fun k => amp f (k/J)) hc).deriv
  rw [steps_on hi hc,d1,d2,clipped_eq]
  · rfl
  · exact (mul_le_mul_of_nonneg_left (level2_le hf hM hi) hθ.le).trans h

theorem densityWorth_eq (hf : H1Density f) (hM : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ M) (hθ : 0 < θ)
    (h : θ*M ≤ θ₁) : densityWorth Q θ f =
      ∫ x in Ioc (0:ℝ) 1, clipped Q θ₁ θ (deriv f x) (densityAmp f x) := by
  rw [densityWorth,intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have e : densityAmp f x^2 = ext f x := sq_sqrt (hf.dens.nonneg _)
  rw [clipped_eq _ (by rw [e]; exact (mul_le_mul_of_nonneg_left
    (hM x (Ioc_subset_Icc_self hx)) hθ.le).trans h),e]

theorem slope_memLp (hf : H1Density f) : MemLp (deriv f) 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
  (memLp_two_iff_integrable_sq hf.ac.intervalIntegrable_deriv.1.aestronglyMeasurable).mpr hf.sq.1

theorem amp_memLp (hf : H1Density f) : MemLp (densityAmp f) 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
  (memLp_two_iff_integrable_sq
    ((densityAmp_cont hf).intervalIntegrable 0 1).1.aestronglyMeasurable).mpr
      (((densityAmp_cont hf).pow 2).intervalIntegrable 0 1).1

theorem nodal_memLp (f : ℝ → ℝ) (J : ℕ) :
    MemLp (deriv (nodal J f)) 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
  (memLp_two_iff_integrable_sq ((nodal_signal f J).int 0 1).1.aestronglyMeasurable).mpr
    ((nodal_signal f J).sq 0 1).1

/-- The best prices of the approximations converge. -/
theorem worth_limit' (hd : DenseCut Q) (hs : Small Q θ₁) (hf : H1Density f)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ M) (hθ : 0 < θ) (h : θ*M ≤ θ₁) :
    Tendsto (fun J => nodalWorth Q θ J f) atTop (𝓝 (densityWorth Q θ f)) := by
  rw [densityWorth_eq hf hM hθ h]
  have h0 := (fixedRate_pos Q).le
  have l1 := slope_tendsto hf.ac hf.sq
  have l2 := nodal_noise_tendsto hf
  simp only [intervalIntegral.integral_of_le zero_le_one] at l1 l2
  have key := mass_limit (clipped_cont hd hs hθ) h0 (fun z => (clipped_mem hd hs hθ z.1 z.2).1)
    (fun z => (clipped_mem hd hs hθ z.1 z.2).2.trans
      (mul_le_mul_of_nonneg_left (weight_le _ _) h0))
    (u := fun J => deriv (nodal J f)) (w := fun J => nodalNoise J f)
    (fun J => nodal_memLp f J) (fun J => nodal_memLp (amp f) J) (slope_memLp hf) (amp_memLp hf) l1
    (l2.congr fun J => integral_congr_ae (ae_of_all _ fun x => sub_sq_comm _ _))
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  exact (nodalWorth_eq hf hM hθ h hJ).symm

/-! ### Small θ -/

/-- The integral of f^(8/3) |f'|^(2/3). -/
def J2 (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, (f x)^(8/3:ℝ)*|deriv f x|^(2/3:ℝ)

/-- What information gains for the density f. -/
def densityGain (Q : Pattern) (θ : ℝ) (f : ℝ → ℝ) : ℝ := fixedRate Q*Information.J f-densityWorth Q θ f

theorem gainRate_bound (hd : DenseCut Q) (h : Small Q θ₁) :
    ∃ C ≥ 0, ∀ t, 0 < t → t ≤ θ₁ → gainRate Q t ≤ C*t^2 := by
  have h1 := (gain_rate Q).eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h1
  have hδ0 : 0 < δ := hδ
  have hP := (fixedRate_pos Q).le
  set K := (dof Q:ℝ)/(18*mu Q*tie Q)+1
  have hK : 0 ≤ K := by
    have := mu_pos Q
    have : 0 < tie Q := by rw [tie_eq]; positivity
    positivity
  refine ⟨max K (fixedRate Q/δ^2),le_max_of_le_left hK,fun t ht ht' => ?_⟩
  rcases lt_or_ge t δ with h2|h2
  · have h3 : gainRate Q t/t^2 < K := hδ' ⟨ht,h2⟩
    rw [div_lt_iff₀ (by positivity)] at h3
    exact h3.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have h3 : gainRate Q t ≤ fixedRate Q := by
      have := (rate_mem hd h ht ht').1
      unfold rate at this; linarith
    refine h3.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    gcongr

theorem weight_int (hf : H1Density f) :
    Integrable (fun x => weight (deriv f x) (ext f x)) (volume.restrict (Ioc (0:ℝ) 1)) := by
  have e : (fun x => weight (deriv f x) (ext f x)) =
      fun x => weight (deriv f x) (densityAmp f x^2) := by
    funext x; rw [show densityAmp f x^2 = ext f x from sq_sqrt (hf.dens.nonneg _)]
  rw [e]
  refine ((slope_memLp hf).integrable_sq.add (amp_memLp hf).integrable_sq).mono'
    (weight_cont.comp_aestronglyMeasurable ((slope_memLp hf).aestronglyMeasurable.prodMk
      (amp_memLp hf).aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (weight_nonneg _ (sq_nonneg _))]
  exact weight_le _ _

theorem weight_total (f : ℝ → ℝ) :
    Information.J f = ∫ x in Ioc (0:ℝ) 1, weight (deriv f x) (ext f x) := by
  rw [Information.J,intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  simp only [weight]
  rw [ext_eq (Ioc_subset_Icc_self hx),mul_comm]

theorem densityGain_nonneg (hd : DenseCut Q) (hs : Small Q θ₁) (hf : H1Density f)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, ext f x ≤ M) (hθ : 0 < θ) (h : θ*M ≤ θ₁) : 0 ≤ densityGain Q θ f := by
  rw [densityGain,sub_nonneg,densityWorth_eq hf hM hθ h,weight_total,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => (clipped_mem hd hs hθ _ _).1)
    ((weight_int hf).const_mul _) (ae_of_all _ fun x => ?_)
  have := (clipped_mem hd hs hθ (deriv f x) (densityAmp f x)).2
  rwa [show densityAmp f x^2 = ext f x from sq_sqrt (hf.dens.nonneg _)] at this

/-- **The gain of a density for small θ.** -/
theorem worth_small (hd : DenseCut Q) (hs : Small Q θ₁) (hf : H1Density f) :
    Tendsto (fun θ => densityGain Q θ f/θ^2) (𝓝[>] 0)
      (𝓝 (dof Q/(18*mu Q*tie Q)*J2 f)) := by
  obtain ⟨M,hM0,hM⟩ := exists_top hf
  obtain ⟨C,hC,hb⟩ := gainRate_bound hd hs
  set c := (dof Q:ℝ)/(18*mu Q*tie Q)
  let W := fun x => weight (deriv f x) (ext f x)
  have eqs (x : ℝ) : densityAmp f x^2 = ext f x := sq_sqrt (hf.dens.nonneg _)
  have W0 (x : ℝ) : 0 ≤ W x := weight_nonneg _ (hf.dens.nonneg _)
  have Wi : Integrable W (volume.restrict (Ioc (0:ℝ) 1)) := weight_int hf
  have Jeq : Information.J f = ∫ x in Ioc (0:ℝ) 1, W x := weight_total f
  have J2eq : c*J2 f = ∫ x in Ioc (0:ℝ) 1, W x*(c*ext f x^2) := by
    rw [J2,intervalIntegral.integral_of_le zero_le_one,← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [W,weight]
    have h0 := hf.dens.nonneg x
    rw [← ext_eq (f := f) (Ioc_subset_Icc_self hx),mul_rpow (abs_nonneg _) h0,
      show (8/3:ℝ) = 2/3+(2:ℕ) by norm_num,rpow_add_natCast' h0 (by norm_num)]
    ring
  rw [J2eq]
  have small : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ θ < θ₁/M := Ioo_mem_nhdsGT (div_pos hs.pos hM0)
  -- the gain as an integral
  have Gi {θ : ℝ} (hθ : 0 < θ) (h : θ < θ₁/M) :
      Integrable (fun x => W x*rate Q (θ*ext f x)) (volume.restrict (Ioc (0:ℝ) 1)) ∧
      densityGain Q θ f/θ^2 = ∫ x in Ioc (0:ℝ) 1, W x*gainRate Q (θ*ext f x)/θ^2 := by
    have h' : θ*M ≤ θ₁ := ((lt_div_iff₀ hM0).mp h).le
    have i1 : Integrable (fun x => W x*rate Q (θ*ext f x)) (volume.restrict (Ioc (0:ℝ) 1)) := by
      have m := (clipped_cont hd hs hθ).comp_aestronglyMeasurable
        ((slope_memLp hf).aestronglyMeasurable.prodMk
        (amp_memLp hf).aestronglyMeasurable)
      have e : (fun x => clipped Q θ₁ θ (deriv f x) (densityAmp f x))
          =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] fun x => W x*rate Q (θ*ext f x) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [clipped_eq _ (by rw [eqs]; exact (mul_le_mul_of_nonneg_left
          (hM x (Ioc_subset_Icc_self hx)) hθ.le).trans h'),eqs]
      refine Integrable.congr ((Wi.const_mul (fixedRate Q)).mono' m (ae_of_all _ fun x => ?_)) e
      have := clipped_mem hd hs hθ (deriv f x) (densityAmp f x)
      rw [Real.norm_of_nonneg this.1]
      simpa only [W,eqs] using this.2
    refine ⟨i1,?_⟩
    rw [densityGain,Jeq,densityWorth,intervalIntegral.integral_of_le zero_le_one,
      ← integral_const_mul,← integral_sub (Wi.const_mul _) i1,← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [rate]; ring
  have key : Tendsto (fun θ => ∫ x in Ioc (0:ℝ) 1, W x*gainRate Q (θ*ext f x)/θ^2) (𝓝[>] 0)
      (𝓝 (∫ x in Ioc (0:ℝ) 1, W x*(c*ext f x^2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C*M^2*W x) ?_ ?_
      (Wi.const_mul _) (ae_of_all _ fun x => ?_)
    · filter_upwards [small] with θ ⟨h1,h2⟩
      refine (((Wi.const_mul (fixedRate Q)).sub (Gi h1 h2).1).div_const (θ^2)).1.congr
        (ae_of_all _ fun x => ?_)
      simp only [rate,Pi.sub_apply]; ring
    · filter_upwards [small] with θ ⟨h1,h2⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have h0 := hf.dens.nonneg x
      have hx' := hM x (Ioc_subset_Icc_self hx)
      rcases h0.eq_or_lt with h3|h3
      · have : W x = 0 := by simp only [W,← h3,weight_zero]
        simp [this]
      have h4 : θ*ext f x ≤ θ₁ :=
        (mul_le_mul_of_nonneg_left hx' h1.le).trans ((lt_div_iff₀ hM0).mp h2).le
      have h5 := gainRate_nonneg hd (mul_pos h1 h3) (h4.trans hs.le)
      have h6 := hb _ (mul_pos h1 h3) h4
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (W0 x) h5) (sq_nonneg _)),
        div_le_iff₀ (by positivity)]
      calc W x*gainRate Q (θ*ext f x) ≤ W x*(C*(θ*ext f x)^2) := by gcongr; exact W0 x
        _ ≤ W x*(C*(θ*M)^2) := by gcongr; exact W0 x
        _ = _ := by ring
    · have h0 := hf.dens.nonneg x
      rcases h0.eq_or_lt with h3|h3
      · have : W x = 0 := by simp only [W,← h3,weight_zero]
        simp [this]
      have l : Tendsto (fun θ : ℝ => θ*ext f x) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · have : Tendsto (fun θ : ℝ => θ*ext f x) (𝓝 0) (𝓝 (0*ext f x)) :=
            tendsto_id.mul_const _
          rw [zero_mul] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with θ hθ using mul_pos hθ h3
      have l2 := (((gain_rate Q).comp l).mul_const (ext f x^2)).const_mul (W x)
      refine l2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      have : (0:ℝ) < θ := hθ
      simp only [Function.comp_apply]
      field_simp
  refine key.congr' ?_
  filter_upwards [small] with θ ⟨h1,h2⟩ using (Gi h1 h2).2.symm

end OracleCount.OneCut
