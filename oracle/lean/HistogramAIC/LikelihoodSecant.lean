module
public import HistogramAIC.LikelihoodMotionScores
import Mathlib.Tactic

/-! Compare the forward increment with the same increment at the backward image.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean

/-- Two constant secants suffice for the integral witness. -/
theorem smooth_of_second {t e w wp wm : ℝ} (ht : 0 < t)
    (hb : |wp+wm-4*w| ≤ t*e) : SmoothAt t e w wp wm := by
  let a := (wp-2*w)/t
  let b := (2*w-wm)/t
  let g := fun s : ℝ => if 0 < s then a else b
  have ha : (fun _ => a) =ᵐ[volume.restrict (uIoc 0 t)] g := by
    rw [uIoc_of_le ht.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (ite_eq_left hs.1).symm
  have hb' : (fun _ => b) =ᵐ[volume.restrict (uIoc (-t) 0)] g := by
    rw [uIoc_of_le (neg_nonpos.mpr ht.le)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (ite_eq_right (not_lt.mpr hs.2)).symm
  refine ⟨g,(a+b)/2,intervalIntegrable_const.congr_ae ha,
    intervalIntegrable_const.congr_ae hb',?_,?_,?_⟩
  · rw [← intervalIntegral.integral_congr_ae_restrict ha,intervalIntegral.integral_const,
      smul_eq_mul,sub_zero,mul_div_cancel₀ _ ht.ne']
  · rw [← intervalIntegral.integral_congr_ae_restrict hb',intervalIntegral.integral_const,
      smul_eq_mul,zero_sub,neg_neg,mul_div_cancel₀ _ ht.ne']
  intro s _
  have h : |a-b| ≤ e := by
    rw [show a-b = (wp+wm-4*w)/t by unfold a b; ring,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    linarith
  unfold g
  split <;> apply abs_le.mpr <;> constructor <;> linarith [abs_le.mp h]

namespace Segment.Variation

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F G H : Ω → ℝ} {B L δ : ℝ} {T : Ω → Ω} {A : Set Ω}

/-- Test-function normalization of the variation bound, absorbing the
factor two into δ. -/
def Shift (μ : Measure Ω) (T : Ω → Ω) (δ : ℝ) : Prop :=
  Measurable T ∧ ∀ (f : Ω → ℝ), Measurable f → (∀ x, |f x| ≤ 1) →
    |(∫ x, f x ∂μ) - ∫ x, f (T x) ∂μ| ≤ δ

theorem bounded_int (hf : Measurable F) (hb : ∀ x, |F x| ≤ B) : Integrable F μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

omit [IsProbabilityMeasure μ] in
theorem Shift.scale (h : Shift μ T δ) (hl : 0 < L) (hf : Measurable F)
    (hb : ∀ x, |F x| ≤ L) :
    |(∫ x, F x ∂μ) - ∫ x, F (T x) ∂μ| ≤ L*δ := by
  have hu (x) : |F x / L| ≤ 1 := by
    rw [abs_div,abs_of_pos hl,div_le_iff₀ hl,one_mul]
    exact hb x
  have he := h.2 _ (hf.div_const L) hu
  rw [integral_div,integral_div,← sub_div,abs_div,abs_of_pos hl,div_le_iff₀ hl] at he
  exact he.trans_eq (mul_comm _ _)

/-- G and H are the signed scores. Outside A the forward score at the
backward image recovers the baseline. No derivative of a maximizer enters. -/
theorem second_bound (h : Shift μ T δ) (hl : 0 < L) (ha : MeasurableSet A)
    (hf : Measurable F) (hg : Measurable G) (hh : Measurable H)
    (bf : ∀ x, |F x| ≤ B) (bg : ∀ x, |G x| ≤ B) (bh : ∀ x, |H x| ≤ B)
    (inv : ∀ x ∉ A, G (T x) = F x ∧ F (T x) = H x)
    (inc : ∀ x ∉ A, |G x-F x| ≤ L ∧ |F x-H x| ≤ L) :
    |(∫ x, G x ∂μ) + (∫ x, H x ∂μ) - 2*(∫ x, F x ∂μ)| ≤ L*δ + 8*B*μ.real A := by
  let f := fun x => max (-L) (min L (G x-F x))
  have fm : Measurable f := measurable_const.max (measurable_const.min (hg.sub hf))
  have fb (x) : |f x| ≤ L :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have fu (x) : |f x| ≤ 2*B := by
    have ht : |G x-F x| ≤ 2*B := (abs_sub _ _).trans (by linarith [bg x,bf x])
    rcases le_total L (2*B) with he|he
    · exact (fb x).trans he
    unfold f
    rw [min_eq_right ((abs_le.mp ht).2.trans he),max_eq_right (by linarith [(abs_le.mp ht).1])]
    exact ht
  let r := fun x => G x+H x-2*F x-(f x-f (T x))
  have rb (x) : |r x| ≤ A.indicator (fun _ => 8*B) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      unfold r
      apply abs_le.mpr
      constructor <;> linarith [abs_le.mp (bf x),abs_le.mp (bg x),abs_le.mp (bh x),
        abs_le.mp (fu x),abs_le.mp (fu (T x))]
    obtain ⟨h1,h2⟩ := inv x hx
    obtain ⟨i1,i2⟩ := inc x hx
    rw [indicator_of_notMem hx]
    unfold r f
    rw [h1,h2,min_eq_right (abs_le.mp i1).2,max_eq_right (abs_le.mp i1).1,
      min_eq_right (abs_le.mp i2).2,max_eq_right (abs_le.mp i2).1]
    ring_nf
    simp
  have fi : Integrable F μ := bounded_int hf bf
  have gi : Integrable G μ := bounded_int hg bg
  have hi : Integrable H μ := bounded_int hh bh
  have bi : Integrable f μ := bounded_int fm fb
  have ti : Integrable (fun x => f (T x)) μ := bounded_int (fm.comp h.1) (fun x => fb _)
  have ri : Integrable r μ := ((gi.add hi).sub (fi.const_mul 2)).sub (bi.sub ti)
  have he := (abs_integral_le_integral_abs (μ:=μ) (f:=r)).trans
    (integral_mono ri.abs ((integrable_const _).indicator ha) rb)
  unfold r at he
  have i1 : Integrable (fun x => G x+H x-2*F x) μ := (gi.add hi).sub (fi.const_mul 2)
  have i2 : Integrable (fun x => f x-f (T x)) μ := bi.sub ti
  rw [integral_sub i1 i2,
    integral_sub (gi.fun_add hi) (fi.const_mul 2),integral_add gi hi,integral_const_mul,
    integral_sub bi ti,integral_indicator_const _ ha,smul_eq_mul] at he
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp he,abs_le.mp (h.scale hl fm fb)]

open PoissonGrid

namespace Moves
variable {n j : ℕ} (D : Moves n j) (K : ℕ) (p : ℝ)

def initial (i : Fin (j+1)) (w : Batch) := clipped n K D.B p i (record i w)
def after (t : ℝ) (d : Fin 2) (i : Fin (j+1)) (w : Batch) :=
  D.moved K t p d i (record i w)

theorem after_meas (t : ℝ) (d : Fin 2) (i : Fin (j+1)) :
    Measurable (D.after K p t d i) :=
  measurable_const.max (measurable_const.min (((best_meas K p i).comp
    (D.meas d i t)).comp (record_meas i)))

theorem after_bound (t : ℝ) (d : Fin 2) (i : Fin (j+1)) (w : Batch) :
    |D.after K p t d i w| ≤ D.B :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith [D.nonneg]) (min_le_left _ _)⟩

def avg (t : ℝ) (d : Fin 2) (i : Fin (j+1)) :=
  ∫ w, D.after K p t d i w ∂law n

theorem avg_sum (t : ℝ) (i : Fin (j+1)) :
    (∫ w, ∑ d, D.after K p t d i w ∂law n) = ∑ d, D.avg K p t d i :=
  integral_finsetSum _ fun d _ => bounded_int (D.after_meas K p t d i) (D.after_bound K p t d i)

def diff (d : Fin 2) (i : Fin (j+1)) :=
  D.avg K p D.step d i + D.avg K p (-D.step) d i - 2*(∫ w, D.initial K p i w ∂law n)

theorem diff_eq :
    (D.blocks K).wp p + (D.blocks K).wm p - 4*(D.blocks K).w p =
      ∑ i, ∑ d, D.diff K p d i := by
  have h1 : (D.blocks K).wp p = ∑ i, ∑ d, D.avg K p D.step d i := by
    simp only [blocks,Family.blocks,family,mean]
    norm_num
    exact Finset.sum_congr rfl fun i _ => by simpa only [Fin.sum_univ_two,after] using D.avg_sum K p D.step i
  have h2 : (D.blocks K).wm p = ∑ i, ∑ d, D.avg K p (-D.step) d i := by
    simp only [blocks,Family.blocks,family,mean]
    norm_num
    exact Finset.sum_congr rfl fun i _ => by simpa only [Fin.sum_univ_two,after] using D.avg_sum K p (-D.step) i
  have h0 : (D.blocks K).w p = ∑ i, ∫ w, D.initial K p i w ∂law n := by
    simp [blocks,Family.blocks,family,mean,initial]
  rw [h1,h2,h0,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.sum_univ_two,diff]
  ring

/-- The exceptional set and inverse transformation can be chosen separately
for each block and motion. -/
def Comparison (L δ η : ℝ) (d : Fin 2) (i : Fin (j+1)) :=
  let F := D.initial K p i
  let G := D.after K p D.step d i
  let H := D.after K p (-D.step) d i
  ∃ (A : Set Batch) (T : Batch → Batch), MeasurableSet A ∧ (law n).real A ≤ η ∧
    Shift (law n) T δ ∧
    (∀ w ∉ A, G (T w) = F w ∧ F (T w) = H w) ∧
    (∀ w ∉ A, |G w-F w| ≤ L ∧ |F w-H w| ≤ L)

theorem smooth {η e : ℝ} (hl : 0 < L)
    (hc : ∀ d i, D.Comparison K p L δ η d i)
    (budget : (↑(j+1:ℕ):ℝ)*(2*(L*δ+8*D.B*η)) ≤ D.step*e) :
    SmoothAt (D.blocks K).step e ((D.blocks K).w p) ((D.blocks K).wp p) ((D.blocks K).wm p) := by
  apply smooth_of_second D.pos
  rw [D.diff_eq]
  have hd (d : Fin 2) (i : Fin (j+1)) : |D.diff K p d i| ≤ L*δ+8*D.B*η := by
    obtain ⟨A,T,ha,hb,ht,hi,hg⟩ := hc d i
    have hf : Measurable (D.initial K p i) :=
      (clipped_meas n K D.B p i).comp (record_meas i)
    have bf (w) : |D.initial K p i w| ≤ D.B := clipped_bound n K D.nonneg p i _
    exact (second_bound ht hl ha hf (D.after_meas K p D.step d i)
      (D.after_meas K p (-D.step) d i) bf (D.after_bound K p D.step d i)
      (D.after_bound K p (-D.step) d i) hi hg).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) D.nonneg)))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ budget)
  have hu (i : Fin (j+1)) : |∑ d, D.diff K p d i| ≤ 2*(L*δ+8*D.B*η) := by
    rw [Fin.sum_univ_two,two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hd _ i) (hd _ i))
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hu i)

end Moves
end Segment.Variation
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean
