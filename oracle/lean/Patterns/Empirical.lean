module
public import Patterns.White
public import HaarRisk.EmpiricalLimit
public import HaarRisk.PaperKmt
import HaarRisk.Dictionary
import Information.Positive
import H1Counts.Public
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Tactic

/-! # The limit theorem for samples

`patternRisk S f n` is the mean of n^(2/3) times the integrated squared error of the best
histogram whose partition comes from finitely many cuts by patterns of the menu S. The choice of
the partition uses the density and the sample. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Patterns
open HaarRisk SharpRisk GeneralPilot Information

variable {ι : Type*} [Finite ι] {S : ι → Pattern} {f : ℝ → ℝ} {η C c : ℝ} {n : ℕ}

def patternLoss (S : ι → Pattern) (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) :=
  ⨅ T : PTree S, widthScale n^2 * lossOf f X (T.bins 0 1)

def patternRisk (S : ι → Pattern) (f : ℝ → ℝ) (n : ℕ) :=
  ∫ X, patternLoss S f X ∂sampleLaw f n

omit [Finite ι] in
theorem loss_eq (S : ι → Pattern) (hf : H1Density f) (X : Fin n → ℝ) :
    patternLoss S f X = value S (ext f)
      (fun x => widthScale n * (leftCDF X x - prim (ext f) x)) (widthScale n) 0 1 := by
  refine iInf_congr fun T => ?_
  obtain ⟨V,hv,hb,hF⟩ := T.embed zero_lt_one
  rw [cost,← hF,empirical_fold X _ hf hv,hb]

theorem loss_measurable (S : ι → Pattern) (hf : H1Density f) (n : ℕ) :
    Measurable fun X : Fin n → ℝ => patternLoss S f X := by
  simp_rw [loss_eq S hf]
  refine value_measurable S (ext f) _ 0 1 fun t => Measurable.const_mul (Measurable.sub_const ?_ _) _
  unfold leftCDF
  exact (Finset.measurable_fun_sum _ fun i _ => Measurable.ite
    (measurableSet_lt (measurable_pi_apply i) measurable_const) measurable_const
      measurable_const).div_const _

omit [Finite ι] in
theorem loss_nonneg (S : ι → Pattern) (f : ℝ → ℝ) (X : Fin n → ℝ) : 0 ≤ patternLoss S f X :=
  le_ciInf fun T => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ he =>
    intervalIntegral.integral_nonneg_of_forall (T.proper he).2.1.le fun _ => sq_nonneg _)

theorem Fine.transport (h : Fine S η) (hf : H1Density f) (X : Fin n → ℝ) (B : ℝ → ℝ) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hw : η*ρ ≤ widthScale n)
    (he : ∀ x ∈ Icc (0:ℝ) 1, |widthScale n * (leftCDF X x - prim (ext f) x) - B x| ≤ ε) :
    |√(patternLoss S f X) - √(value S (ext f) B (widthScale n) 0 1)| ≤
      2*ε*widthScale n/(η*ρ) + ρ*slopeNorm f := by
  have hm : 0 < widthScale n := (mul_pos h.pos hρ).trans_le hw
  rw [loss_eq S hf]
  have hw' : η*(ρ/widthScale n) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hm,one_mul]
    exact hw
  have h' := value_perturb h hf.dens.toSignal (widthScale n) (div_pos hρ hm) hw' he
  rw [treeEnergy,div_pow,← mul_div_assoc,mul_comm (widthScale n ^ 2),
    div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne'),Real.sqrt_mul (sq_nonneg ρ),
    Real.sqrt_sq hρ.le,div_div_eq_mul_div] at h'
  exact h'

theorem Fine.comparison (h : Fine S η) (hf : H1Density f) (hm : 1 ≤ widthScale n) {ρ : ℝ}
    (hρ : 0 < ρ) (hw : η*ρ ≤ widthScale n) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℝ} {X : Ω → Fin n → ℝ} {Y : Ω → ℝ → ℝ} {D Z : Ω → ℝ}
    (hc : CountComparison μ f n r X Y D Z) :
    |√(patternRisk S f n) - √(whiteRisk S f (widthScale n))| ≤
      √(4*(2/(η*ρ))^2*r + 4*(ρ*slopeNorm f)^2 + 2*levelNorm f^2/widthScale n) := by
  have hη := h.pos
  let m := widthScale n
  have hm' : 0 < m := zero_lt_one.trans_le hm
  let L := fun x : Fin n → ℝ => patternLoss S f x
  let V := fun y : ℝ → ℝ => value S (ext f) y m 0 1
  let W := fun ω t => whiteProcess (densityAmp f) m t ω
  have hx := density_clock hf m hm
  have hw' : MeasurePreserving W whiteLaw (whiteLaw.map W) :=
    ⟨Measurable.of_eval (fun i => hx.measurable i),rfl⟩
  have hl : Measurable L := loss_measurable S hf n
  have hv : Measurable V :=
    value_measurable S (ext f) m 0 1 (X := fun t (y : ℝ → ℝ) => y t) fun t => measurable_pi_apply t
  have hi : Integrable (V ∘ Y) μ := (hc.noise.integrable_comp hv.aestronglyMeasurable).mpr
    ((hw'.integrable_comp hv.aestronglyMeasurable).mp
      (value_integrable S (ext f) m (X := whiteProcess (densityAmp f) m) zero_lt_one
        hx.measurable (hx.integrable_sq 0 1)))
  let E := fun ω => (√(L (X ω)) - √(V (Y ω)))^2
  let A := 4*(2/(η*ρ))^2
  let B := 4*(ρ*slopeNorm f)^2
  let C := 2*levelNorm f^2/m
  let R := fun ω => A*(m*m/n*D ω)^2 + B + C*Z ω^2
  have hiAB : Integrable (fun ω => A*(m*m/n*D ω)^2 + B) μ :=
    (hc.error.const_mul A).add (integrable_const B)
  have hR : Integrable R μ := hiAB.add (hc.normal.const_mul C)
  have he : E ≤ᵐ[μ] R := by
    filter_upwards [hc.diff] with ω hω
    let G := fun x => Y ω x - Z ω / √m * prim (ext f) x
    have h₁ := h.transport hf (X ω) G (ε := m/n*D ω) hρ hw hω
    rw [show 2*(m/n*D ω)*widthScale n = 2*(m*m/n*D ω) by unfold m; ring] at h₁
    have h₂ := value_shift S (ext f) G m (Z ω / √m) hf.dens.cont
    simp only [G,sub_add_cancel] at h₂
    exact comparison_square (d := m*m/n*D ω) (z := Z ω) (η := η) (ρ := ρ) (u := slopeNorm f)
      (v := levelNorm f) hm' h₁ h₂
  have hiE : Integrable E μ := by
    have hme : Measurable E := (((hl.comp hc.sample.measurable).sqrt.sub
      (hv.comp hc.noise.measurable).sqrt).pow_const 2)
    exact hR.mono' hme.aestronglyMeasurable (he.mono fun ω hω =>
      by rw [Real.norm_of_nonneg (show 0 ≤ E ω from sq_nonneg _)]; exact hω)
  have H := (root_mean (hl.comp hc.sample.measurable) (hv.comp hc.noise.measurable)
    (fun ω => loss_nonneg S f (X ω)) (fun ω => value_nonneg S (ext f) (Y ω) m zero_lt_one) hi hiE).2
  rw [hc.sample.hasLaw.integral_comp hl.aestronglyMeasurable,
    hc.noise.hasLaw.integral_comp hv.aestronglyMeasurable,
    ← hw'.hasLaw.integral_comp hv.aestronglyMeasurable] at H
  refine H.trans (Real.sqrt_le_sqrt ((integral_mono_ae hiE hR he).trans ?_))
  unfold R
  rw [integral_add hiAB (hc.normal.const_mul C),
    integral_add (hc.error.const_mul A) (integrable_const B),integral_const_mul,
    integral_const B,probReal_univ,one_smul,integral_const_mul C,hc.second,mul_one]
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hc.bound
    (show 0 ≤ A by unfold A; positivity)) _) _

variable [Nonempty ι]

theorem empirical_transfer (S : ι → Pattern) (hf : H1Density f) (ha : CountApproximation f) :
    Tendsto (fun n => patternRisk S f n - whiteRisk S f (widthScale n)) atTop (𝓝 0) := by
  obtain ⟨η,h1,hS⟩ := exists_fine S
  have hη := hS.pos
  obtain ⟨r,hr,h⟩ := ha
  have root : Tendsto (fun n => √(patternRisk S f n) - √(whiteRisk S f (widthScale n)))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have hl : Tendsto (fun ρ : ℝ => 4*(ρ*slopeNorm f)^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).mul_const (slopeNorm f)).pow 2).const_mul 4
    obtain ⟨ρ,hρ,hd⟩ := ((show ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ from self_mem_nhdsWithin).and
      (hl.eventually (gt_mem_nhds (pow_pos he 2)))).exists
    have H := (((hr.const_mul (4*(2/(η*ρ))^2)).add_const (4*(ρ*slopeNorm f)^2)).add
      (tendsto_const_nhds.div_atTop scale_top :
        Tendsto (fun n => 2*levelNorm f^2/widthScale n) atTop (𝓝 0)))
    simp only [mul_zero,zero_add,add_zero] at H
    filter_upwards [h,scale_top.eventually (eventually_ge_atTop 1),
      scale_top.eventually (eventually_ge_atTop (η*ρ)),H.eventually (gt_mem_nhds hd)]
      with n hn hm hw ht
    obtain ⟨Ω,_,μ,_,X,Y,D,Z,hcmp⟩ := hn
    rw [Real.dist_eq,sub_zero]
    exact (hS.comparison hf hm hρ hw hcmp).trans_lt ((Real.sqrt_lt' he).mpr ht)
  let K := slopeEnergy ((Ioc (0:ℝ) 1).indicator (deriv f)) + 1/η
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd : 0 < min 1 (ε/2/(2*√K+1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.mp root _ hd,scale_top.eventually (eventually_ge_atTop 1)]
    with n ht hm
  have hk : whiteRisk S f (widthScale n) ≤ K :=
    hS.mean_bound h1 hf.dens.toSignal (density_clock hf _ hm) (white_mass hf _).le hm
  rw [Real.dist_eq,sub_zero,abs_sub_comm] at ht ⊢
  exact (unroot (integral_nonneg fun _ => value_nonneg _ _ _ _ zero_lt_one)
    (integral_nonneg fun _ => loss_nonneg _ _ _) hk (half_pos he) ht.le).trans_lt
      (half_lt_self he)

theorem count_approximation (hf : H1Density f) : CountApproximation f := by
  obtain ⟨C,c,hC,hc,h⟩ := exists_uniformKMT
  exact h.approximation hC hc hf

theorem Profile.empirical {P : ℝ → ℝ} (hP : Profile S P) (hf : H1Density f) :
    Tendsto (fun n => patternRisk S f n - phaseIntegral P f (widthScale n)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,sub_add_sub_cancel,add_zero] using
    (empirical_transfer S hf (count_approximation hf)).add ((white_phase_limit hf hP).comp scale_top)

/-- For every finite menu of patterns one continuous profile gives the mean risk of the oracle at
every density with a square-integrable derivative. The logarithm of each piece is a period. -/
theorem pattern_profile (S : ι → Pattern) :
    ∃ P : ℝ → ℝ, Continuous P ∧ (∀ i j, Function.Periodic P (Real.log ((S i).p j))) ∧
      ∀ f, H1Density f →
        Tendsto (fun n => patternRisk S f n - phaseIntegral P f (widthScale n)) atTop (𝓝 0) := by
  obtain ⟨P,hP,-⟩ := exists_profile S
  refine ⟨P,hP.cont,fun i j => ?_,fun f hf => hP.empirical hf⟩
  have h := hP.periods _ (AddSubgroup.neg_mem _
    (AddSubgroup.subset_closure (⟨i,j,rfl⟩ : -Real.log ((S i).p j) ∈ logSteps S)))
  rwa [neg_neg] at h

omit [Nonempty ι] in
/-- Every finite menu loses to the free oracle by a fixed margin. -/
theorem pattern_gap (S : ι → Pattern) (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, sharpC*J f + δ ≤ patternRisk S f n := by
  classical
  obtain ⟨c,hc,h⟩ := finite_dictionary_gap hf hne
  have := Fintype.ofFinite ι
  let F := Finset.univ.biUnion fun i => (Finset.range ((S i).k-1)).image fun j =>
    (S i).cut (j+1) / (S i).cut (j+2)
  have hcut (i) (j : ℕ) (hj : j+1 < (S i).k) :
      0 < (S i).cut (j+1) ∧ (S i).cut (j+1) < (S i).cut (j+2) :=
    ⟨((S i).cut_nonneg j).trans_lt ((S i).cut_lt ⟨j,by omega⟩),(S i).cut_lt ⟨j+1,hj⟩⟩
  have hF : ∀ x ∈ F, x ∈ Ioo (0:ℝ) 1 := by
    intro x hx
    obtain ⟨i,_,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h1,h2⟩ := hcut i j (by have := Finset.mem_range.mp hj; omega)
    exact ⟨div_pos h1 (h1.trans h2),(div_lt_one (h1.trans h2)).mpr h2⟩
  refine ⟨c/((F.card:ℝ)+1)^10/2,by positivity,?_⟩
  filter_upwards [(h F hF).2,eventually_gt_atTop 0] with n hn hn'
  refine hn.trans (integral_mono (dictLoss_integrable hf _ _ hn') ?_ fun X => ?_)
  · refine ((dictLoss_integrable hf (fun _ _ => ∅) 0 hn')).mono'
      (loss_measurable S hf n).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (loss_nonneg _ _ _)]
    have : Nonempty {T : Tree // T.Valid 0 0 1 ∧ T.Allowed (fun _ _ => (∅ : Finset ℝ)) 0 1} :=
      ⟨⟨.leaf,zero_lt_one,trivial⟩⟩
    refine le_ciInf fun ⟨T,hv,ha⟩ => ?_
    cases T with
    | leaf => exact ciInf_le ⟨0,forall_mem_range.mpr fun T => mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ he => intervalIntegral.integral_nonneg_of_forall
          (T.proper he).2.1.le fun _ => sq_nonneg _)⟩ (.leaf : PTree S)
    | split t L R => exact absurd ha.1 (Finset.notMem_empty _)
  · refine le_ciInf fun T => ?_
    obtain ⟨U,hv,hb,-,ha⟩ := T.embed_in zero_lt_one
    rw [← hb]
    refine ciInf_le (f := fun U : {T : Tree // T.Valid 0 0 1 ∧ T.Allowed (fractionCuts F) 0 1} =>
      widthScale n^2 * lossOf f X (U.val.bins 0 1)) ⟨0,forall_mem_range.mpr fun U =>
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ he =>
          intervalIntegral.integral_nonneg_of_forall (U.property.1.bins_free.proper _ he).2.1.le
            fun _ => sq_nonneg _)⟩ ⟨U,hv,ha _ fun i l r hlr j hj => ?_⟩
    refine Finset.mem_image.mpr ⟨_,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩⟩,?_⟩
    obtain ⟨h1,h2⟩ := hcut i j hj
    have := (h1.trans h2).ne'
    unfold Pattern.knot
    field_simp
    ring

/-- If the logarithms of the pieces generate a dense group, one constant serves all densities.
It exceeds the constant of the free oracle. -/
theorem pattern_dense_limit (S : ι → Pattern)
    (hd : Dense (AddSubgroup.closure (logSteps S) : Set ℝ)) :
    ∃ L : ℝ, sharpC < L ∧ ∀ f, H1Density f →
      Tendsto (patternRisk S f) atTop (𝓝 (L * J f)) := by
  obtain ⟨P,hP,h⟩ := exists_profile S
  obtain ⟨L,hL,rfl⟩ := h hd
  suffices hl : ∀ f, H1Density f → Tendsto (patternRisk S f) atTop (𝓝 (L * J f)) by
    have hn : ∃ x ∈ Icc (0:ℝ) 1, density x ≠ 1 := ⟨0,⟨le_rfl,zero_le_one⟩,by norm_num [density]⟩
    obtain ⟨δ,hδ,hg⟩ := pattern_gap S density_h1 hn
    have hb := ge_of_tendsto (hl _ density_h1) hg
    exact ⟨L,lt_of_mul_lt_mul_right (a := J density) ((lt_add_of_pos_right _ hδ).trans_le hb) (J_pos density_h1 hn).le,hl⟩
  intro f hf
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    (empirical_transfer S hf (count_approximation hf)).add
      ((constant_price_limit hf L (white_phase_limit hf hP)).comp scale_top)

/-- Either all pieces are powers of one number, or one constant serves all densities. -/
theorem pattern_limit (S : ι → Pattern) :
    (∃ r ∈ Ioo (0:ℝ) 1, ∀ i j, ∃ a : ℕ, (S i).p j = r^a) ∨
      ∃ L : ℝ, sharpC < L ∧ ∀ f, H1Density f → Tendsto (patternRisk S f) atTop (𝓝 (L * J f)) := by
  let H := AddSubgroup.closure (logSteps S)
  rcases H.dense_or_isCyclic with hd | hc
  · exact Or.inr (pattern_dense_limit S hd)
  left
  obtain ⟨s,hs⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp hc
  have hmem (i) (j : Fin (S i).k) : ∃ a : ℤ, a*s = -Real.log ((S i).p j) := by
    have h : -Real.log ((S i).p j) ∈ AddSubgroup.zmultiples s := by
      rw [hs]
      exact AddSubgroup.subset_closure ⟨i,j,rfl⟩
    obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    exact ⟨a,by rw [← ha,zsmul_eq_mul]⟩
  have hpos (i) (j : Fin (S i).k) : 0 < -Real.log ((S i).p j) :=
    neg_pos.mpr (Real.log_neg ((S i).pos j) ((S i).p_lt j))
  have hs0 : s ≠ 0 := by
    have i := Classical.arbitrary ι
    obtain ⟨a,ha⟩ := hmem i ⟨0,(S i).kpos⟩
    intro h
    have := hpos i ⟨0,(S i).kpos⟩
    simp [← ha,h] at this
  refine ⟨Real.exp (-|s|),⟨Real.exp_pos _,by simpa using hs0⟩,
    fun i j => ?_⟩
  obtain ⟨a,ha⟩ := hmem i j
  refine ⟨a.natAbs,?_⟩
  have h : (a.natAbs:ℝ)*|s| = -Real.log ((S i).p j) := by
    rw [Nat.cast_natAbs,Int.cast_abs,← abs_mul,ha,abs_of_pos (hpos i j)]
  rw [← Real.exp_natCast_mul,mul_neg,h,neg_neg,Real.exp_log ((S i).pos j)]

end OracleCount.Patterns
