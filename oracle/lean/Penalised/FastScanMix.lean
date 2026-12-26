module
public import Penalised.FastScanArm
import Mathlib.Tactic

/-! Integrate the marked time in the two-sided reconstruction, first
at fixed minimum level, then over all levels. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanMix
open MeasureTheory Filter Topology Set Real ScanPassage ScanFDD ScanBarrier ScanChain
open ScanEntrance ScanMesh ScanJoin ScanArm

variable {A T a b m z : ℝ} {l r : List Test} {g : Test}

theorem q_time (ht : A < T) (a b m : ℝ) :
    (∫⁻ z in Ioo A T, 2 * H (z-A) a m * H (T-z) b m) = q (T-A) a b m := by
  rw [← q_integral (sub_pos.mpr ht),← lintegral_indicator measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo,← lintegral_add_left_eq_self _ A]
  refine lintegral_congr fun x => ?_
  have he : A+x ∈ Ioo A T ↔ x ∈ Ioo 0 (T-A) := by
    simp only [mem_Ioo]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  simp [indicator,he,show T-(A+x) = T-A-x by ring]

theorem time_split {t : ℝ} (h : A < t) (h' : t < T) (f : ℝ → ENNReal) :
    (∫⁻ z in Ioo A T, f z) = (∫⁻ z in Ioo A t, f z) + ∫⁻ z in Ioo t T, f z := by
  simp only [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← lintegral_union measurableSet_Ioc
    (Ioc_disjoint_Ioc.mpr ((min_le_left ..).trans (le_max_right ..))),
    Ioc_union_Ioc_eq_Ioc h.le h'.le]

def D : List Test → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ENNReal
  | [], A, T, a, b, m, z => 2 * H (z-A) a m * H (T-z) b m
  | g::l, A, T, a, b, m, z =>
    if z < g.time then
      ∫⁻ x, V g x * (2 * H (z-A) a m * H (g.time-z) x m * P l g.time T x b m)
    else
      ∫⁻ x, V g x * (K (g.time-A) a x m * D l g.time T x b m z)

@[fun_prop]
theorem D_meas {Ω : Type*} [MeasurableSpace Ω] (l : List Test)
    (A T : ℝ) {a b m z : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hm : Measurable m) (hz : Measurable z) :
    Measurable (fun x => D l A T (a x) (b x) (m x) (z x)) := by
  induction l generalizing A Ω with
  | nil => simp only [D]; fun_prop
  | cons g l ih =>
    simp only [D]
    refine Measurable.ite (measurableSet_lt hz measurable_const) (by fun_prop) ?_
    refine Measurable.lintegral_prod_right ?_
    refine Measurable.mul ?_ (Measurable.mul ?_ ?_)
    · fun_prop
    · fun_prop
    exact ih g.time measurable_snd (hb.comp measurable_fst) (hm.comp measurable_fst)
      (hz.comp measurable_fst)

theorem ordered_lt (h : ordered l A T) : A < T := by
  induction l generalizing A with
  | nil => exact h
  | cons g l ih => exact h.1.trans (ih h.2)

theorem time_mass (hl : ordered l A T) (a b m : ℝ) :
    (∫⁻ z in Ioo A T, D l A T a b m z) = Q l A T a b m := by
  induction l generalizing A a with
  | nil => exact q_time hl _ _ _
  | cons g l ih =>
    obtain ⟨h,hl⟩ := hl
    rw [time_split h (ordered_lt hl)]
    have he : (∫⁻ z in Ioo A g.time, D (g::l) A T a b m z) =
        ∫⁻ x, V g x * (q (g.time-A) a x m * P l g.time T x b m) := by
      trans ∫⁻ z in Ioo A g.time, ∫⁻ x,
        V g x * (2 * H (z-A) a m * H (g.time-z) x m * P l g.time T x b m)
      · exact setLIntegral_congr_fun measurableSet_Ioo fun z hz => by rw [D,ite_eq_left hz.2]
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun x => ?_
      rw [lintegral_const_mul _ (by fun_prop),lintegral_mul_const _ (by fun_prop),q_time h]
    have hf : (∫⁻ z in Ioo g.time T, D (g::l) A T a b m z) =
        ∫⁻ x, V g x * (K (g.time-A) a x m * Q l g.time T x b m) := by
      trans ∫⁻ z in Ioo g.time T, ∫⁻ x,
        V g x * (K (g.time-A) a x m * D l g.time T x b m z)
      · exact setLIntegral_congr_fun measurableSet_Ioo fun z hz => by
          rw [D,ite_eq_right (not_lt.mpr hz.1.le)]
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun x => ?_
      rw [lintegral_const_mul _ (by fun_prop),lintegral_const_mul _ (by fun_prop),ih hl]
    rw [he,hf,Q,← lintegral_add_left (by fun_prop)]
    exact lintegral_congr fun x => (mul_add ..).symm


theorem split_arms (hl : ordered l A z) (hr : ordered r z T) (a b m : ℝ) :
    D (l++r) A T a b m z = 2 * arm false m z l A a * arm true m z r.reverse T b := by
  induction l generalizing A a with
  | nil =>
    cases r with
    | nil => rfl
    | cons g r =>
      rw [List.nil_append,D,ite_eq_left hr.1,right_arm,arm]
      simp only [Δ, Bool.false_eq_true, ite_false]
      rw [← lintegral_const_mul _ (by fun_prop)]
      exact lintegral_congr fun x => by ring
  | cons g l ih =>
    rw [List.cons_append,D,ite_eq_right (not_lt.mpr (ordered_lt hl.2).le),arm]
    simp only [Δ, Bool.false_eq_true, ite_false,sub_sub_sub_cancel_left]
    rw [← lintegral_const_mul _ (by fun_prop),← lintegral_mul_const _ (by fun_prop)]
    exact lintegral_congr fun x => by rw [ih hl.2]; ring

theorem ordered_split (hl : ordered l A T) (hz : z ∈ Ioo A T)
    (h : ∀ g ∈ l, z ≠ g.time) :
    ∃ p r, l = p++r ∧ ordered p A z ∧ ordered r z T := by
  induction l generalizing A with
  | nil => exact ⟨[],[],rfl,hz.1,hz.2⟩
  | cons g l ih =>
    rcases lt_or_gt_of_ne (h g (List.mem_cons_self ..)) with h₁|h₁
    · exact ⟨[],g::l,rfl,hz.1,h₁,hl.2⟩
    obtain ⟨p,r,he,hp,hr⟩ := ih hl.2 ⟨h₁,hz.2⟩ (fun f hf => h f (List.mem_cons_of_mem _ hf))
    exact ⟨g::p,r,by rw [he]; rfl,⟨hl.1,hp⟩,hr⟩

theorem valid_left (hl : ordered l A z) (m : ℝ) :
    valid (l.map (move false m z)) (z-A) := by
  induction l generalizing A with
  | nil => trivial
  | cons g l ih =>
    rw [List.map_cons,valid]
    exact ⟨sub_pos.mpr (ordered_lt hl.2),sub_lt_sub_left hl.1 _,ih hl.2⟩

theorem ordered_last (hl : ordered (l++[g]) A T) :
    ordered l A g.time ∧ g.time < T := by
  induction l generalizing A with
  | nil => exact hl
  | cons f l ih =>
    obtain ⟨h₁,h₂⟩ := ih hl.2
    exact ⟨⟨hl.1,h₁⟩,h₂⟩

theorem valid_right (hr : ordered r z T) (m : ℝ) :
    valid (r.reverse.map (move true m z)) (T-z) := by
  induction r using List.reverseRecOn generalizing T with
  | nil => trivial
  | append_singleton r g ih =>
    obtain ⟨h₁,h₂⟩ := ordered_last hr
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons,valid]
    exact ⟨sub_pos.mpr (ordered_lt h₁),sub_lt_sub_right h₂ _,ih h₁⟩

open ScanTrim ScanBessel

def joint (T a b m z : ℝ) : ENNReal := 2 * H z a m * H (T-z) b m

theorem constructed (hl : ordered l 0 T) (hz : z ∈ Ioo 0 T)
    (h : ∀ g ∈ l, z ≠ g.time) (a b m : ℝ) :
    D l 0 T a b m z = joint T a b m z *
      ENNReal.ofReal (∫ X, observe l (path T a b m z X) ∂pairLaw) := by
  obtain ⟨p,r,rfl,hp,hr⟩ := ordered_split hl hz h
  rw [split_arms hp hr]
  by_cases ha : m < a
  · by_cases hb : m < b
    · have hp' := valid_left hp m
      rw [sub_zero] at hp'
      have hr' := valid_right hr m
      have he := weighted_tests hz ha hb hp' hr'
      rw [List.reverse_reverse] at he
      have hp0 : Δ false z 0 = z := by simp [Δ]
      have hp'' : valid (p.map (move false m z)) (Δ false z 0) := hp0.symm ▸ hp'
      have hm := (mass_bound hp' hz.1 (sub_pos.mpr ha)).1
      have h₁ := (first_positive hz.1 (sub_pos.mpr ha)).le
      have h₂ := (first_positive (sub_pos.mpr hz.2) (sub_pos.mpr hb)).le
      have hn : 0 ≤ density T a b m z := mul_nonneg (mul_nonneg zero_le_two h₁) h₂
      rw [arm_eq hp'' ha,arm_eq (d := true) (z := z) (T := T) hr' hb,hp0]
      have hv := congrArg ENNReal.ofReal he
      rw [ENNReal.ofReal_mul hn,density,ENNReal.ofReal_mul (mul_nonneg zero_le_two h₁),
        ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_mul (mul_nonneg zero_le_two hm),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at hv
      simp only [joint,H,ite_eq_left ha,ite_eq_left hb]
      exact hv.symm
    simp [joint,H,hb,arm_zero hb]
  simp [joint,H,ha,arm_zero ha]


theorem observe_lintegral (l : List Test) (T a b m z : ℝ) :
    ENNReal.ofReal (∫ X, observe l (path T a b m z X) ∂pairLaw) =
      ∫⁻ X, ENNReal.ofReal (observe l (path T a b m z X)) ∂pairLaw := by
  have hm : Measurable (path T a b m z) :=
    measurable_path measurable_const measurable_const measurable_const measurable_const
      measurable_const measurable_id
  have h := observe_meas (p := fun X t => path T a b m z X t) (ContinuousMap.measurable_iff_eval.mp hm) l
  apply ofReal_integral_eq_lintegral_ofReal
  · refine Integrable.mono' (integrable_const (1:ℝ)) h.aestronglyMeasurable ?_
    filter_upwards with X
    have hv := observe_range l (path T a b m z X)
    rw [Real.norm_of_nonneg hv.1]
    exact hv.2
  filter_upwards with X
  exact (observe_range l _).1

theorem reconstructed_density (hl : ordered l 0 T) (a b : ℝ) :
    (∫⁻ m, ∫⁻ z in Ioo 0 T, joint T a b m z *
      ∫⁻ X, ENNReal.ofReal (observe l (path T a b m z X)) ∂pairLaw) = G l 0 T a b := by
  rw [← Q_mass hl]
  refine lintegral_congr fun m => ?_
  rw [← time_mass hl]
  have hae : ∀ᵐ z ∂volume.restrict (Ioo 0 T), ∀ g ∈ l, z ≠ g.time := by
    clear hl
    induction l with
    | nil => simp
    | cons g l ih =>
      have he : ∀ᵐ z ∂volume.restrict (Ioo 0 T), z ≠ g.time := by
        apply ae_restrict_of_ae
        rw [ae_iff]
        simp
      filter_upwards [he,ih] with z hz h
      simp [hz]
      exact h
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hae] with z hz h
  rw [constructed hl hz h,observe_lintegral]

end OracleCount.Penalised.Extreme.Fast.ScanMix
