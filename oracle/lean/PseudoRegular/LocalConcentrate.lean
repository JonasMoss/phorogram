module

public import PseudoRegular.StageD
import Mathlib.Tactic

/-! Two-sided concentration for deterministic block-dependent prices and mesh sizes. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk AlmostSure SharpCount

variable {f : ℝ → ℝ} {n m T : ℕ}

private theorem mixed_near (h : H1Density f) (hT : 0 < T) (θ : ℕ → ℕ → ℝ) (k : ℕ → ℕ → ℕ)
    (hp : ∀ n J, 0 ≤ θ n J) (hk : ∀ n J, 0 < k n J ∧ k n J ≤ m) :
    ∃ c : ℕ → ℝ, ∀ ε : ℝ, 0 < ε → Sure f fun n X =>
      |∑ J ∈ Finset.range (blocks T n), blockU (θ n J) (ext f) X (blocks T n) (k n J) J - c n| ≤ ε * scale n := by
  have hm := (hk 0 0).1.trans_le (hk 0 0).2
  let D (n J : ℕ) := biasU (θ n J) (ext f) n (blocks T n) (k n J) J
  let V (n J : ℕ) (w : Batch) := clip (m * (n:ℝ)^(1/75:ℝ))
    (batchU (θ n J) (ext f) n (blocks T n) (k n J) J w - D n J)
  have hmeas (n J : ℕ) : Measurable[AlmostSure.regionField ((J:ℝ)/blocks T n)
      (((J:ℝ)+1)/blocks T n)] (V n J) := by
    let := AlmostSure.regionField ((J:ℝ)/blocks T n) (((J:ℝ)+1)/blocks T n)
    have hB := batchU_measurable (θ n J) (ext f) n (blocks T n) J (hk n J).1
    unfold V clip
    exact measurable_const.max (measurable_const.min (hB.sub_const _))
  refine ⟨fun n => (∑ J ∈ Finset.range (blocks T n), ∫ w, V n J w ∂poissonSample (densLaw f) n)
    + ∑ J ∈ Finset.range (blocks T n), D n J,fun ε hε => ?_⟩
  refine ((grid_concentrate h hT hm hmeas (fun _ _ _ => abs_clip (by positivity) _) hε).and
    (grid_sure h hT hm)).mono ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X hX
  have he (J) (hJ : J ∈ Finset.range (blocks T n)) :
      V n J (draw n X) = blockU (θ n J) (ext f) X (blocks T n) (k n J) J - D n J := by
    unfold V
    have hN := blocks_pos hT hn
    have hkj := (hk n J).1
    have hr : RegAt (ext f) n (1/((blocks T n:ℝ)*k n J)) ((n:ℝ)^(1/75:ℝ)) (draw n X) := by
      intro l r hl hr hw
      exact hX.2 l r hl hr (le_trans (by gcongr; exact (hk n J).2) hw)
    have hh := batchU_near (hp n J) h.dens.cont hn hkj (Finset.mem_range.mp hJ)
      (by positivity) hr
    rw [clip_eq (hh.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hk n J).2) (by positivity))), batchU_draw _ _ _ hn]
  have h1 := hX.1
  rw [Finset.sum_congr rfl he,Finset.sum_sub_distrib,sub_sub,add_comm (∑ J ∈ _, D n J)] at h1
  exact h1

private theorem mixed_crude_reg (h : H1Density f) (X : Fin n → ℝ) {N m : ℕ} (hN : 0 < N) (hm : 0 < m) :
    RegAt (ext f) n (1/((N:ℝ)*m)) (n*((N:ℝ)*m)) (draw n X) := by
  have := h.dens.prob
  intro l r hl hr hw
  have hlr : l ≤ r := sub_nonneg.mp ((by positivity : 0 ≤ 1/((N:ℝ)*m)).trans hw)
  have h1 : (cnt (draw n X) l r : ℝ) ≤ n := by exact_mod_cast cnt_le (draw n X) l r
  have h2 : (densLaw (ext f)).real (Ico l r) ≤ 1 := measureReal_le_one
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
  have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (measureReal_nonneg (μ := densLaw (ext f)) (s := Ico l r))
  rw [← densLaw_Ico h.dens hl hlr hr]
  have hh : |(cnt (draw n X) l r : ℝ) - n * (densLaw (ext f)).real (Ico l r)| ≤ n := by
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (cnt (draw n X) l r)]
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans ?_
  have hp := (div_le_iff₀ (by positivity : 0 < (N:ℝ)*m)).mp hw
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (n:ℝ))]

private theorem mixed_spread (h : H1Density f) (hT : 0 < T) (θ : ℕ → ℕ → ℝ) (k : ℕ → ℕ → ℕ)
    (hp : ∀ n J, 0 ≤ θ n J) (hk : ∀ n J, 0 < k n J ∧ k n J ≤ m) (hn : 0 < n)
    (X Y : Fin n → ℝ) :
    |(∑ J ∈ Finset.range (blocks T n), blockU (θ n J) (ext f) X (blocks T n) (k n J) J) -
      ∑ J ∈ Finset.range (blocks T n), blockU (θ n J) (ext f) Y (blocks T n) (k n J) J| ≤
      8*(m:ℝ)^2 * (n:ℝ)^2 := by
  let N := blocks T n
  have hN := blocks_pos hT hn
  have hu (Z : Fin n → ℝ) (J) (hJ : J < N) :
      |blockU (θ n J) (ext f) Z N (k n J) J - biasU (θ n J) (ext f) n N (k n J) J| ≤
        m*(n*((N:ℝ)*m)) := by
    rw [← batchU_draw _ _ _ hn]
    refine (batchU_near (hp n J) h.dens.cont hn (hk n J).1 hJ (by positivity)
      (mixed_crude_reg h Z hN (hk n J).1)).trans ?_
    have := (hk n J).2
    gcongr
  have ht1 : 1 ≤ scale n := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hsq : (N:ℝ)^2 ≤ 4*n := by
    have hb := pow_le_pow_left₀ (Nat.cast_nonneg N) (blocks_le_twice hT hn) 2
    rw [← scale_cube n]
    nlinarith [mul_le_mul_of_nonneg_left ht1 (sq_nonneg (scale n))]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2*(m*(n*((N:ℝ)*m)))) ?_).trans ?_
  · intro J hJ
    have h1 := abs_le.mp (hu X J (Finset.mem_range.mp hJ))
    have h2 := abs_le.mp (hu Y J (Finset.mem_range.mp hJ))
    rw [abs_le]; constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
  · rw [Finset.card_range,nsmul_eq_mul]
    unfold N at *
    linarith only [mul_le_mul_of_nonneg_right hsq (show 0 ≤ (n:ℝ)*(m:ℝ)^2 by positivity)]


private theorem mixed_event_distance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {E : Set Ω} {D c η : ℝ}
    (hi : Integrable Z P) (hE : MeasurableSet E) (hη : 0 < η)
    (hb : ∀ X Y, |Z X - Z Y| ≤ D) (hc : ∀ X ∈ E, |Z X - c| ≤ η) {X} (hx : X ∈ E) :
    |Z X - ∫ Y, Z Y ∂P| ≤ 2*η + P.real Eᶜ * D := by
  have ha : Integrable (Eᶜ.indicator (fun _ : Ω => D)) P := (integrable_const _).indicator hE.compl
  have he : Z X - (∫ Y, Z Y ∂P) = ∫ Y, Z X - Z Y ∂P := by
    rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  rw [he]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    ((integrable_const _).sub hi).abs ((integrable_const (2*η)).add ha) ?_).trans_eq ?_)
  · intro Y
    change |Z X - Z Y| ≤ 2*η + Eᶜ.indicator (fun _ => D) Y
    by_cases hy : Y ∈ E
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hy),abs_le]
      constructor <;> linarith [(abs_le.mp (hc X hx)).1,(abs_le.mp (hc X hx)).2,
        (abs_le.mp (hc Y hy)).1,(abs_le.mp (hc Y hy)).2]
    · rw [indicator_of_mem (mem_compl hy)]
      linarith [hb X Y]
  · rw [integral_add' (integrable_const _) ha, integral_const,probReal_univ,one_smul,
      integral_indicator_const _ hE.compl,smul_eq_mul]

theorem mixed_sure (h : H1Density f) (hT : 0 < T) (θ : ℕ → ℕ → ℝ) (k : ℕ → ℕ → ℕ)
    (hp : ∀ n J, 0 ≤ θ n J) (hk : ∀ n J, 0 < k n J ∧ k n J ≤ m) {ε : ℝ} (he : 0 < ε) :
    Sure f fun n X =>
      |(∑ J ∈ Finset.range (blocks T n), blockU (θ n J) (ext f) X (blocks T n) (k n J) J) -
        ∑ J ∈ Finset.range (blocks T n), ∫ Y, blockU (θ n J) (ext f) Y (blocks T n) (k n J) J
          ∂sampleLaw f n| ≤ ε * scale n := by
  have := h.prob
  have h4 : 0 < ε/4 := by positivity
  obtain ⟨c,hc⟩ := mixed_near h hT θ k hp hk
  obtain ⟨C,hC⟩ := hc (ε/8) (by positivity)
  let D := 8*(m:ℝ)^2
  refine ⟨C,?_⟩
  filter_upwards [hC,scale_limit.eventually (eventually_ge_atTop (C*D/(ε/4))),eventually_gt_atTop 0]
    with n ⟨E,hE,hP,hnear⟩ hs hn
  have hi (J) (hJ : J ∈ Finset.range (blocks T n)) :
      Integrable (fun X => blockU (θ n J) (ext f) X (blocks T n) (k n J) J) (sampleLaw f n) := by
    have hx := integrable_blockU (hp n J) h.dens hn (hk n J).1 (Finset.mem_range.mp hJ)
    rwa [h.law_ext] at hx
  have hI := integrable_finsetSum _ hi
  have hT' := scale_pos hn
  have hsmall : (sampleLaw f n).real Eᶜ * (D*n^2) ≤ scale n * (ε/4) := by
    refine (mul_le_mul_of_nonneg_right hP (by unfold D; positivity)).trans ?_
    rw [show C/(n:ℝ)^2 * (D*n^2) = C*D by field_simp]
    exact (div_le_iff₀ h4).mp hs
  refine ⟨E,hE,hP,fun X hX => ?_⟩
  have hdist := mixed_event_distance hI hE (show 0 < ε/8*scale n by positivity)
    (mixed_spread h hT θ k hp hk hn) hnear hX
  rw [← integral_finsetSum _ hi]
  refine hdist.trans ?_
  unfold D at hsmall
  linarith [mul_pos he hT']

end OracleCount.PseudoRegular
