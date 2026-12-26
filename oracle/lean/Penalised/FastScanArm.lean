module
public import Penalised.FastScanChain
import Mathlib.Tactic

/-! A half of the path, in physical coordinates. Its outermost
observation can be integrated first with a killed Gaussian kernel. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanArm
open MeasureTheory Filter Topology Set Real ScanPassage ScanFDD ScanBarrier ScanChain
open ScanEntrance ScanMesh ScanJoin

variable {T b : ℝ} {l : List Test} {g : Test}

private theorem step_bound (h : valid (g::l) T) (hb : 0 < b)
    (ih : ∀ x, 0 < x → mass l g.time x ∈ Icc 0 (first g.time x)) :
    IntegrableOn (fun x => g.value x * killed (T-g.time) x b * mass l g.time x) (Ioi 0) ∧
    mass (g::l) T b ∈ Icc 0 (first T b) := by
  obtain ⟨hj,ht,hl⟩ := h
  have hd := sub_pos.mpr ht
  let F x := g.value x * killed (T-g.time) x b * mass l g.time x
  let B x := first g.time x * killed (T-g.time) x b
  have he : (∫ x in Ioi (0:ℝ), B x) = first T b := by
    unfold B
    rw [entrance_mass hj hd hb,add_sub_cancel]
  have hi : IntegrableOn B (Ioi 0) := by
    by_contra h'
    exact (first_positive (hj.trans ht) hb).ne' (he.symm.trans (integral_undef h'))
  have hk : ∀ᵐ x ∂volume.restrict (Ioi 0), F x ∈ Icc 0 (B x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hv := g.range x
    have hx' := ih x hx
    have hp := killed_nonneg hd (le_of_lt hx) hb.le
    refine ⟨mul_nonneg (mul_nonneg hv.1 hp) hx'.1,?_⟩
    unfold B F
    rw [mul_comm (first _ _)]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right hv.2 hp).trans_eq (one_mul _))
      hx'.2 hx'.1 hp
  have hm : Measurable F :=
    (g.meas.mul (by unfold killed phi; fun_prop)).mul (mass_meas _ _)
  have hf : IntegrableOn F (Ioi 0) := by
    refine Integrable.mono' hi hm.aestronglyMeasurable ?_
    filter_upwards [hk] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  refine ⟨hf,integral_nonneg_of_ae (hk.mono fun x hx => hx.1),?_⟩
  exact (integral_mono_ae hf hi (hk.mono fun x hx => hx.2)).trans_eq he

theorem mass_bound (h : valid l T) (hT : 0 < T) (hb : 0 < b) :
    mass l T b ∈ Icc 0 (first T b) := by
  induction l generalizing T b with
  | nil => exact ⟨(first_positive hT hb).le,le_rfl⟩
  | cons g l ih => exact (step_bound h hb (fun x hx => ih h.2.2 h.1 hx)).2

theorem mass_step (h : valid (g::l) T) (hb : 0 < b) :
    ENNReal.ofReal (mass (g::l) T b) =
      ∫⁻ x in Ioi (0:ℝ), V g x * (ENNReal.ofReal (killed (T-g.time) x b) *
        ENNReal.ofReal (mass l g.time x)) := by
  have hi := (step_bound h hb (fun x hx => mass_bound h.2.2 h.1 hx)).1
  have hk (x) (hx : x ∈ Ioi (0:ℝ)) := killed_nonneg (sub_pos.mpr h.2.1) (le_of_lt hx) hb.le
  rw [mass,ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (mul_nonneg (g.range _).1 (hk _ hx)) (mass_bound h.2.2 h.1 hx).1)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [mul_assoc,ENNReal.ofReal_mul (g.range _).1,ENNReal.ofReal_mul (hk _ hx)]
  rfl

def Δ (d : Bool) (z t : ℝ) := if d then t-z else z-t

def arm (d : Bool) (m z : ℝ) : List Test → ℝ → ℝ → ENNReal
  | [], T, b => H (Δ d z T) b m
  | g::l, T, b =>
    ∫⁻ x, V g x * (K (Δ d z T - Δ d z g.time) b x m * arm d m z l g.time x)

@[fun_prop]
theorem arm_meas {Ω : Type*} [MeasurableSpace Ω] (d : Bool) (l : List Test)
    (T : ℝ) {m z b : Ω → ℝ} (hm : Measurable m) (hz : Measurable z) (hb : Measurable b) :
    Measurable (fun x => arm d (m x) (z x) l T (b x)) := by
  induction l generalizing T Ω with
  | nil => simp only [arm]; cases d <;> simp [Δ] <;> fun_prop
  | cons g l ih =>
    simp only [arm]
    refine Measurable.lintegral_prod_right ?_
    refine Measurable.mul ?_ (Measurable.mul ?_ ?_)
    · fun_prop
    · cases d <;> simp [Δ] <;> fun_prop
    exact ih g.time (hm.comp measurable_fst) (hz.comp measurable_fst) measurable_snd

variable {m z : ℝ} {d : Bool}

theorem arm_zero (h : ¬m < b) (d : Bool) (z : ℝ) (l : List Test) (T : ℝ) :
    arm d m z l T b = 0 := by
  cases l <;> simp [arm,H,K,lt_min_iff,h]

theorem arm_eq (h : valid (l.map (move d m z)) (Δ d z T)) (hb : m < b) :
    arm d m z l T b = ENNReal.ofReal (mass (l.map (move d m z)) (Δ d z T) (b-m)) := by
  induction l generalizing T b with
  | nil => simp [arm,mass,H,hb]
  | cons g l ih =>
    rw [List.map_cons] at h
    rw [arm,List.map_cons,mass_step h (sub_pos.mpr hb),
      ← lintegral_indicator measurableSet_Ioi,← lintegral_add_left_eq_self _ m]
    refine lintegral_congr fun y => ?_
    by_cases hy : 0 < y
    · have hm : m < m+y := lt_add_of_pos_right _ hy
      rw [indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy),ih h.2.2 hm,K_symm,K,
        ite_eq_left (lt_min hm hb),add_sub_cancel_left]
      rfl
    simp [K,lt_min_iff,hy]

theorem P_last (l : List Test) (g : Test) (A T a b m : ℝ) :
    P (l++[g]) A T a b m =
      ∫⁻ y, V g y * (P l A g.time a y m * K (T-g.time) y b m) := by
  induction l generalizing A a with
  | nil => simp [P]
  | cons f l ih =>
    simp only [List.cons_append,P,ih]
    let F := fun x y => V g y *
      ((V f x * (K (f.time-A) a x m * P l f.time g.time x y m)) * K (T-g.time) y b m)
    trans ∫⁻ x, ∫⁻ y, F x y
    · refine lintegral_congr fun x => ?_
      rw [← lintegral_const_mul _ (by fun_prop),← lintegral_const_mul _ (by fun_prop)]
      exact lintegral_congr fun y => by unfold F; ring
    rw [lintegral_lintegral_swap (by unfold F;fun_prop)]
    refine lintegral_congr fun y => ?_
    unfold F
    rw [lintegral_const_mul _ (by fun_prop),lintegral_mul_const _ (by fun_prop)]

theorem right_arm (l : List Test) (g : Test) (T b m z : ℝ) :
    arm true m z (g::l).reverse T b =
      ∫⁻ x, V g x * (H (g.time-z) x m * P l g.time T x b m) := by
  induction l using List.reverseRecOn generalizing T b with
  | nil =>
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,arm,P,Δ,ite_true,
      sub_sub_sub_cancel_right]
    refine lintegral_congr fun x => ?_
    rw [K_symm,mul_comm (H _ _ _)]
  | append_singleton l f ih =>
    rw [← List.cons_append,List.reverse_append,List.reverse_singleton,List.singleton_append,arm]
    simp only [Δ,ite_true,sub_sub_sub_cancel_right,ih,P_last]
    let F := fun y x => V g x *
      (H (g.time-z) x m * (V f y * (P l g.time f.time x y m * K (T-f.time) y b m)))
    trans ∫⁻ y, ∫⁻ x, F y x
    · refine lintegral_congr fun y => ?_
      rw [← lintegral_const_mul _ (by fun_prop),← lintegral_const_mul _ (by fun_prop),K_symm]
      exact lintegral_congr fun x => by unfold F; ring
    rw [lintegral_lintegral_swap (by unfold F;fun_prop)]
    refine lintegral_congr fun x => ?_
    unfold F
    rw [lintegral_const_mul _ (by fun_prop),lintegral_const_mul _ (by fun_prop)]

end OracleCount.Penalised.Extreme.Fast.ScanArm
