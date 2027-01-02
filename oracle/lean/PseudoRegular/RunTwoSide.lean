module

public import PseudoRegular.RunConcentrate
import Mathlib.Tactic

/-! Two-sided control for the grid competitor, simultaneously available at any finite set of prices. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk AlmostSure SharpCount

def gridSum (f : ℝ → ℝ) (q : ℕ) (t : ℝ) {n : ℕ} (X : Fin n → ℝ) :=
  ∑ J ∈ Finset.range (blocks q n), blockU t (ext f) X (blocks q n) (q*q) J

variable {f : ℝ → ℝ} {t : ℝ} {q n : ℕ}

private theorem crude_reg (h : H1Density f) (X : Fin n → ℝ) {N m : ℕ} (hN : 0 < N) (hm : 0 < m) :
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

private theorem gridSpread (h : H1Density f) (ht : 0 ≤ t) (hq : 0 < q) (hn : 0 < n)
    (X Y : Fin n → ℝ) :
    |gridSum f q t X - gridSum f q t Y| ≤ 8*((q:ℝ)*q)^2 * (n:ℝ)^2 := by
  let N := blocks q n
  let m := q*q
  have hm := Nat.mul_pos hq hq
  have hN := blocks_pos hq hn
  have hu (Z : Fin n → ℝ) (J) (hJ : J < N) :
      |blockU t (ext f) Z N m J - biasU t (ext f) n N m J| ≤ m*(n*((N:ℝ)*m)) := by
    rw [← batchU_draw _ _ _ hn]
    exact batchU_near ht h.dens.cont hn hm hJ (by positivity) (crude_reg h Z hN hm)
  have ht1 : 1 ≤ scale n := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hsq : (N:ℝ)^2 ≤ 4*n := by
    have hb := pow_le_pow_left₀ (Nat.cast_nonneg N) (blocks_le_twice hq hn) 2
    rw [← scale_cube n]
    nlinarith [mul_le_mul_of_nonneg_left ht1 (sq_nonneg (scale n))]
  unfold gridSum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2*(m*(n*((N:ℝ)*m)))) ?_).trans ?_
  · intro J hJ
    have h1 := abs_le.mp (hu X J (Finset.mem_range.mp hJ))
    have h2 := abs_le.mp (hu Y J (Finset.mem_range.mp hJ))
    rw [abs_le]; constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
  · rw [Finset.card_range,nsmul_eq_mul]
    unfold N m at *
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hsq (show 0 ≤ (n:ℝ)*((q:ℝ)*q)^2 by positivity)]


private theorem event_distance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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

theorem gridSum_sure (h : H1Density f) (ht : 0 ≤ t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, Sure f fun n X =>
      |gridSum f q t X - runG f t * scale n| ≤ ε * scale n := by
  have := h.prob
  have hlim := mesh_limitU h.dens ht
  rw [runG_ext] at hlim
  have h4 : 0 < ε/4 := by positivity
  filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp hlim _ h4] with q hq h1
  obtain ⟨c,hc⟩ := blockU_near h ht hq (Nat.mul_pos hq hq)
  obtain ⟨C,hC⟩ := hc (ε/8) (by positivity)
  let D := 8*((q:ℝ)*q)^2
  refine ⟨C,?_⟩
  filter_upwards [hC,Metric.tendsto_nhds.mp (blockSumU_tendsto ht h.dens hq hq) _ h4,
    scale_limit.eventually (eventually_ge_atTop (C*D/(ε/4))),eventually_gt_atTop 0]
    with n ⟨E,hE,hp,hnear⟩ h2 hs hn
  have hi (J) (hJ : J ∈ Finset.range (blocks q n)) :
      Integrable (fun X => blockU t (ext f) X (blocks q n) (q*q) J) (sampleLaw f n) := by
    have hx := integrable_blockU ht h.dens hn (Nat.mul_pos hq hq) (Finset.mem_range.mp hJ)
    rwa [h.law_ext] at hx
  have hI : Integrable (gridSum f q t (n := n)) (sampleLaw f n) := integrable_finsetSum _ hi
  have h3 := (dist_triangle _ _ _).trans_lt (add_lt_add h2 h1)
  rw [Real.dist_eq,h.law_ext,← integral_finsetSum _ hi] at h3
  change |(∫ X, gridSum f q t X ∂sampleLaw f n) / scale n - runG f t| < _ at h3
  have hT := scale_pos hn
  rw [div_sub' hT.ne', abs_div,abs_of_pos hT,div_lt_iff₀ hT] at h3
  have hsmall : (sampleLaw f n).real Eᶜ * (D*n^2) ≤ scale n * (ε/4) := by
    refine (mul_le_mul_of_nonneg_right hp (by unfold D; positivity)).trans ?_
    rw [show C/(n:ℝ)^2 * (D*n^2) = C*D by field_simp]
    exact (div_le_iff₀ h4).mp hs
  refine ⟨E,hE,hp,fun X hX => ?_⟩
  have hdist := event_distance hI hE (show 0 < ε/8*scale n by positivity)
    (gridSpread h ht hq hn) hnear hX
  unfold D at hsmall
  rw [abs_le]
  constructor <;> linarith only [hsmall,(abs_le.mp hdist).1,(abs_le.mp hdist).2,
    (abs_lt.mp h3).1,(abs_lt.mp h3).2]

end OracleCount.PseudoRegular
