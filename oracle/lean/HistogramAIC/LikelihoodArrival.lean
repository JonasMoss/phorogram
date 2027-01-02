module
public import HistogramAIC.LikelihoodStops
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! Fixed-sample comparison by a triangular change of variables.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory ProbabilityTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate

variable {n : ℕ}

abbrev gaps (n : ℕ) := Measure.pi (fun _ : Fin n => expMeasure 1)

theorem pdf_integral (s : Set ℝ) (hs : MeasurableSet s) :
    ∫ x in s, exponentialPDFReal 1 x = (expMeasure 1).real s := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (exponentialPDFReal_nonneg zero_lt_one))
    (measurable_exponentialPDFReal 1).aestronglyMeasurable]
  rw [Measure.real_def]
  change _ = ((volume.withDensity (exponentialPDF 1)) s).toReal
  rw [withDensity_apply _ hs]
  rfl

theorem pdf_int : Integrable (exponentialPDFReal 1) volume := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  by_contra h
  have he := pdf_integral univ MeasurableSet.univ
  rw [setIntegral_univ,integral_undef h,probReal_univ] at he
  exact zero_ne_one he

def jointPDF (g : Sample n) := ∏ i, exponentialPDFReal 1 (g i)

theorem product_density (n : ℕ) :
    gaps n = volume.withDensity (fun g => ENNReal.ofReal (jointPDF g)) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  apply Measure.pi_eq
  intro s hs
  have hi : Integrable jointPDF (volume : Measure (Sample n)) :=
    Integrable.fintype_prod (μ:=fun _ : Fin n => volume)
      (f:=fun _ => exponentialPDFReal 1) (fun _ => pdf_int)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (hi.integrableOn)
      (ae_of_all _ fun g => Finset.prod_nonneg fun _ _ => exponentialPDFReal_nonneg zero_lt_one _)]
  rw [volume_pi,Measure.restrict_pi_pi]
  unfold jointPDF
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => exponentialPDFReal 1)]
  have he (i : Fin n) := pdf_integral (s i) (hs i)
  simp_rw [he,Measure.real_def]
  rw [← ENNReal.toReal_prod,ENNReal.ofReal_toReal (by rw [← Measure.pi_pi]; exact measure_ne_top _ _)]

def tri (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j ≤ i then (n:ℝ)⁻¹ else 0

theorem det_tri (n : ℕ) : (tri n).det = ((n:ℝ)^n)⁻¹ := by
  have ht : (tri n).IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [tri,not_le.mpr h]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp [tri]

def arrival (g : Sample n) := (tri n).mulVecLin g

theorem arrival_eq (g : Sample n) (i : Fin n) :
    arrival g i = (∑ j ∈ Finset.Iic i, g j) / n := by
  change (∑ j, tri n i j * g j) = _
  simp only [tri,Matrix.of_apply,ite_mul,zero_mul]
  rw [← Finset.sum_filter,← Finset.mul_sum,div_eq_mul_inv,mul_comm]
  congr 2
  ext j
  simp

theorem arrival_volume [NeZero n] (E : Set (Sample n)) (he : MeasurableSet E) :
    volume (arrival ⁻¹' E) = ENNReal.ofReal ((n:ℝ)^n) * volume E := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hm : Measurable (tri n).mulVecLin :=
    (LinearMap.continuous_on_pi _).measurable
  have hh := Real.map_matrix_volume_pi_eq_smul_volume_pi (M:=tri n)
    (by rw [det_tri]; positivity)
  rw [det_tri,inv_inv,abs_of_pos (by positivity)] at hh
  unfold arrival
  rw [← Measure.map_apply hm he,hh,smul_apply]
  rfl

def ordered (x : Sample n) := Monotone x ∧ ∀ i, x i ∈ Ioc (0:ℝ) 1

theorem arrival_sum (g : Sample n) (i : Fin n) :
    ∑ j ∈ Finset.Iic i, g j = arrival g i * n := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  rw [arrival_eq,div_mul_cancel₀ _ hn]

theorem arrival_positive {g : Sample n} (h : ordered (arrival g)) (i : Fin n) :
    0 ≤ g i := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast i.pos
  have hs := arrival_sum g i
  by_cases hi : i.val = 0
  · have he : Finset.Iic i = {i} := by ext j; simp; omega
    rw [he,Finset.sum_singleton] at hs
    rw [hs]; exact mul_nonneg (h.2 i).1.le hn.le
  let k : Fin n := ⟨i.val-1,by omega⟩
  have hkval : k.val = i.val-1 := rfl
  have hk : k < i := by omega
  have he : Finset.Iic i = insert i (Finset.Iic k) := by
    ext j
    simp only [Finset.mem_Iic,Finset.mem_insert]
    omega
  rw [he,Finset.sum_insert (by simp [not_le.mpr hk]),arrival_sum] at hs
  linarith [mul_le_mul_of_nonneg_right (h.1 hk.le) hn.le]

theorem density_lower [NeZero n] {g : Sample n} (h : ordered (arrival g)) :
    exp (-(n:ℝ)) ≤ jointPDF g := by
  let i : Fin n := ⟨n-1,by have := NeZero.pos n; omega⟩
  have hiv : i.val = n-1 := rfl
  have ht : Finset.Iic i = Finset.univ := by ext j; simp; omega
  have hs := arrival_sum g i
  rw [ht] at hs
  have hu : (∑ j, g j) ≤ (n:ℝ) := by
    rw [hs]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (h.2 i).2
  have he (j : Fin n) : exponentialPDFReal 1 (g j) = exp (-g j) := by
    simp [exponentialPDFReal,gammaPDFReal,arrival_positive h j]
  unfold jointPDF
  simp_rw [he]
  rw [← exp_sum,Finset.sum_neg_distrib]
  exact exp_le_exp.mpr (neg_le_neg hu)

theorem volume_bound [NeZero n] {E : Set (Sample n)} (he : MeasurableSet E)
    (ho : ∀ x ∈ E, ordered x) :
    ENNReal.ofReal (exp (-(n:ℝ))) * ENNReal.ofReal ((n:ℝ)^n) * volume E ≤
      gaps n (arrival ⁻¹' E) := by
  have hm : Measurable (arrival (n:=n)) := (LinearMap.continuous_on_pi (tri n).mulVecLin).measurable
  rw [mul_assoc,← arrival_volume E he,product_density,withDensity_apply _ (he.preimage hm),
    ← setLIntegral_const]
  exact lintegral_mono_ae (by
    filter_upwards [ae_restrict_mem (μ:=volume) (he.preimage hm)] with g hg
    exact ENNReal.ofReal_le_ofReal (density_lower (ho _ hg)))

def permMass (σ : Equiv.Perm (Fin n)) (x : Sample n) := fun i => OracleCount.cdf (x (σ i))

theorem perm_bound (σ : Equiv.Perm (Fin n)) {E : Set (Sample n)} (he : MeasurableSet E) :
    iid n (permMass σ ⁻¹' E) ≤ volume E := by
  have hx : Measurable (fun x : Sample n => fun i => OracleCount.cdf (x i)) := by fun_prop
  have hp := (measurePreserving_piCongrLeft (fun _ : Fin n => linearLaw) σ).symm
  have eq : permMass σ = (fun x : Sample n => fun i => OracleCount.cdf (x i)) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ).symm := by
    ext x i
    rfl
  rw [eq,Set.preimage_comp,hp.measure_preimage (hx he).nullMeasurableSet,
    ← Measure.map_apply hx he,linearLaw_pi_map_cdf,
    ← Measure.restrict_pi_pi,← volume_pi]
  exact Measure.restrict_le_self _

def spacing (x : Sample n) (i : Fin n) :=
  (x i - if hi : i.val = 0 then 0 else x ⟨i.val-1,by omega⟩) * n

theorem measurable_spacing (n : ℕ) : Measurable (spacing (n:=n)) := by
  apply Measurable.of_eval
  intro i
  unfold spacing
  split <;> fun_prop

theorem spacing_arrival (g : Sample n) : spacing (arrival g) = g := by
  ext i
  unfold spacing
  split
  · rename_i h
    have he : Finset.Iic i = {i} := by ext j; simp; omega
    rw [sub_zero,← arrival_sum,he,Finset.sum_singleton]
  · rename_i h
    let k : Fin n := ⟨i.val-1,by omega⟩
    have hv : k.val = i.val-1 := rfl
    have he : Finset.Iic i = insert i (Finset.Iic k) := by
      ext j
      simp only [Finset.mem_Iic,Finset.mem_insert]
      omega
    change (arrival g i-arrival g k)*n = _
    rw [sub_mul,← arrival_sum,← arrival_sum,he,Finset.sum_insert
      (by simp only [Finset.mem_Iic]; omega),add_sub_cancel_right]

theorem ordered_meas (n : ℕ) : MeasurableSet {x : Sample n | ordered x} := by
  have he : {x : Sample n | ordered x} =
      (⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {x : Sample n | x i ≤ x j}) ∩
      ⋂ i, {x : Sample n | x i ∈ Ioc (0:ℝ) 1} := by
    ext x
    simp [ordered,Monotone]
  rw [he]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i)
      (measurable_pi_apply j)).inter (MeasurableSet.iInter fun i =>
        measurableSet_Ioc.preimage (measurable_pi_apply i))

def sortedMass (x : Sample n) :=
  permMass (Tuple.sort (fun i => OracleCount.cdf (x i))) x

theorem sorted_ordered (n : ℕ) : ∀ᵐ x ∂iid n, ordered (sortedMass x) := by
  filter_upwards [linearLaw_pi_interior n] with x hx
  refine ⟨Tuple.monotone_sort (fun i => OracleCount.cdf (x i)),fun i => ?_⟩
  rw [← cdf_image_Ioc]
  exact mem_image_of_mem _ (Ioo_subset_Ioc_self (hx _))

def cost (n : ℕ) := (n.factorial:ℝ)/(exp (-(n:ℝ))*(n:ℝ)^n)

theorem iid_transfer [NeZero n] {B : Set (Sample n)} (hb : MeasurableSet B) :
    (iid n).real {x | spacing (sortedMass x) ∈ B} ≤ cost n * (gaps n).real B := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  let E := {x : Sample n | ordered x} ∩ spacing ⁻¹' B
  have he := (ordered_meas n).inter (hb.preimage (measurable_spacing n))
  have hw : arrival ⁻¹' E ⊆ B := fun g hg => by
    have ht : spacing (arrival g) ∈ B := hg.2
    rwa [spacing_arrival] at ht
  have hp := (volume_bound he (fun _ h => h.1)).trans (measure_mono hw)
  let A := fun σ : Equiv.Perm (Fin n) => permMass σ ⁻¹' E
  have hs : {x | spacing (sortedMass x) ∈ B} ≤ᵐ[iid n] ⋃ σ, A σ := by
    filter_upwards [sorted_ordered n] with x hx
    intro h
    exact mem_iUnion.mpr ⟨Tuple.sort (fun i => OracleCount.cdf (x i)),hx,h⟩
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hσ (σ) : (iid n).real (A σ) ≤ (gaps n).real B / (exp (-(n:ℝ))*(n:ℝ)^n) := by
    have h := (mul_le_mul_right (perm_bound σ he)
      (ENNReal.ofReal (exp (-(n:ℝ))) * ENNReal.ofReal ((n:ℝ)^n))).trans hp
    have hr := ENNReal.toReal_mono (measure_ne_top _ _) h
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (n:ℝ)^n)] at hr
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hr
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)).trans
    ((measureReal_iUnion_fintype_le A).trans
      ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => hσ i)).trans ?_))
  rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,cost]
  exact le_of_eq (by ring)

theorem cost_bound [NeZero n] : cost n ≤ exp 1 * √(n:ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hn : 0 < ((k+1:ℕ):ℝ) := by positivity
  have hs : Stirling.stirlingSeq (k+1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq_one] at hs
  have eq : cost (k+1) = Stirling.stirlingSeq (k+1) * √(2*((k+1:ℕ):ℝ)) := by
    rw [cost,Stirling.stirlingSeq,div_pow,← exp_natCast_mul,mul_one,exp_neg]
    have : 0 < √(2*((k+1:ℕ):ℝ)) := by positivity
    field_simp
  rw [eq]
  refine (mul_le_mul_of_nonneg_right hs (sqrt_nonneg _)).trans_eq ?_
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
