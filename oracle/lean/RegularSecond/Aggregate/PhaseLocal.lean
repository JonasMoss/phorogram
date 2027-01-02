module

public import RegularSecond.Aggregate.Phases

/-! # Localization via the expected regret theorem -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineSpline

variable {f v f' : ℝ → ℝ} {C c : ℝ}


theorem likely_finset {ι : Type} (s : Finset ι) (P : ι → ∀ n : ℕ, (Fin n → ℝ) → Prop)
    (h : ∀ i ∈ s, Likely f (P i)) : Likely f fun n X => ∀ i ∈ s, P i n X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Likely]
  | @insert i s hi ih =>
    refine ((h i (Finset.mem_insert_self _ _)).and
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))).mono ?_
    exact .of_forall fun n X hx j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hx.1
      · exact hx.2 _ hj

def competitive (f v : ℝ → ℝ) (n : ℕ) (l : ℝ) : Prop :=
  l ≤ floorRisk (LineSpline.pr v) n - 98 / 100 * lineScale f v n

variable (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
  (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f')

include hf hs D hv

theorem competitive_likely :
    Likely f fun n X => competitive f v n (selected f X) := by
  have hd : LineSpline.Dens univ (univ.indicator f) v C := by simpa using D
  have hl := low_likely domain hf hd hv (by simp)
  have hr := (eight_phase_discrete hf hs).1
  have hu : Likely f fun n X => selected f X - bestLoss eightGrids f X ≤
      1 / 100 * lineScale f f' n := by
    have ht := hr.const_mul (100:ℝ)
    rw [mul_zero] at ht
    refine tendsto_measure_of_le ht ?_
    filter_upwards [Origins.selected_integrable edge hf,Origins.selected_ge edge eight_covers f,line_pos D]
      with n hi hp hg
    rw [scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv] at hg
    have := D.weak.isProbability_sample n
    have hb := mul_meas_ge_le_integral_of_nonneg (.of_forall hp)
      (hi.sub (eight_integrable hf n)) (1 / 100 * lineScale f f' n)
    refine (measure_mono (t := {X : Fin n → ℝ | 1 / 100 * lineScale f f' n ≤ selected f X - bestLoss eightGrids f X}) fun X hX => le_of_not_ge hX).trans ?_
    rw [← ofReal_measureReal (μ := sampleLaw f n) (s := {X |
      1 / 100 * lineScale f f' n ≤ selected f X - bestLoss eightGrids f X})]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc, le_div_iff₀ hg]
    linarith only [hb]
  refine (hl.and hu).mono (.of_forall fun n X h => ?_)
  obtain ⟨⟨m,hm,hlow⟩,hreg⟩ := h
  have hb := bestLoss_le f X (G := (1/(m:ℝ),edge m 0)) (eight_covers _ hm 0)
  simp only [edge, Fin.val_zero, Nat.cast_zero, zero_div] at hb
  unfold competitive
  rw [scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv]
  unfold lossAt at hlow
  linarith only [hb, hlow, hreg]

omit hf hs hv in
private theorem width_bound {B : ℝ} (hb : 0 < B) :
    ∀ᶠ n : ℕ in atTop, 2 * bestCount (LineSpline.pr v) n * n *
      (B * lineScale f v n) ≤ (bestCount (LineSpline.pr v) n ^ (3/4+1/20:ℝ))^2 := by
  let A := 2 * B * √(∫ x, f x ^ 2)
  have hA : 0 < A := by have := sq_pos D; unfold A; positivity
  have ht := ((isLittleO_log_rpow_rpow_atTop (1/2) (by norm_num : (0:ℝ) < 1/10)).comp_tendsto
    (tendsto_bestCount D.energy_pos)).def (inv_pos.mpr hA)
  filter_upwards [ht,eventually_gt_atTop 0] with n h hn
  set M := bestCount (LineSpline.pr v) n
  have hM : 0 < M := bestCount_pos D.energy_pos hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply,Real.norm_eq_abs,← sqrt_eq_rpow,abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (rpow_nonneg (bestCount_pos D.energy_pos hn).le _)] at h
  rw [lineScale,← pr_count,sqrt_mul hM.le]
  calc
    _ = M * √M * (A * √(log M)) := by unfold A M; field_simp
    _ ≤ M * √M * M ^ (1/10:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (le_inv_mul_iff₀ hA).mp h
    _ = _ := by rw [sqrt_eq_rpow,← rpow_one_add' hM.le (by norm_num),
      ← rpow_add hM,← rpow_mul_natCast hM.le]; norm_num

def Sharp (f v : ℝ → ℝ) (η : ℝ) {n : ℕ} (X : Fin n → ℝ) :=
  ∀ a ∈ lineMultipliers, ∃ t : ℝ, ∀ m ∈ menu n, ∀ p : Fin 8,
    competitive f v n (loss f (1/m) (edge m p) X) →
      2 * |errorAt f a X m p - t| ≤ η * Gap.gapScale (LineSpline.pr v) n

theorem localized (a : ℕ → ℝ) :
    Likely f fun n X => ∀ m ∈ menu n, competitive f v n (loss f (1/m) (a m) X) →
      m ∈ window (LineSpline.pr v) (1/20) n ∧
      loss f (1/m) (a m) X < risk f n (1/m) (a m) - 96/100 * lineScale f f' n := by
  obtain ⟨B,hb,K,_,h⟩ := near_deviation hf D hv a
  have h1 : Likely f fun _ X => LowAt a f X :=
    tendsto_measure_of_le (u := fun n : ℕ => 1 / (n:ℝ))
      (by simpa only [one_div, Pi.inv_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop)
      (low_rare_at a D)
  have h2 : Likely f fun n X => ∀ m, CloseTo (LineSpline.pr v) n m →
      risk f n (1/m) (a m) - loss f (1/m) (a m) X ≤ B * lineScale f v n :=
    tendsto_measure_of_le (u := fun n : ℕ => K / (n:ℝ))
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) h
  apply (h1.and h2).mono
  filter_upwards [far_bound hf D hv a,near_risk hf hs D hv (by norm_num : (0:ℝ) < 1/100),
    line_pos D, menu_pos, eventually_gt_atTop 0, width_bound D (show 0 < B+1 by positivity)]
    with n hfar hr hg hp hn hw X hx m hm hl
  unfold competitive at hl
  have hm' : (0:ℝ) < m := by exact_mod_cast hp m hm
  have hgap := gap_nonneg D.energy_pos hn hm'
  have hc : CloseTo (LineSpline.pr v) n m := by
    by_contra hh
    linarith only [hfar X hx.1 m hm hh,hgap,hl,hg]
  have hr' := (abs_le.mp (hr m hc (a m))).1
  unfold gap at hgap
  constructor
  · have hu : gap (LineSpline.pr v) n m ≤ (B+1)*lineScale f v n := by
      unfold gap
      linarith only [hr',hx.2 m hc,hl,hg]
    have hM := bestCount_pos D.energy_pos hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have ht := (div_le_iff₀ (by positivity)).mp ((gap_near D.energy_pos hn hc).1.trans hu)
    rw [mul_comm ((B+1)*lineScale f v n)] at ht
    apply mem_window.mpr
    exact le_of_sq_le_sq (by rw [sq_abs]; exact ht.trans hw) (by positivity)
  · rw [← scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv]
    linarith only [hr',hgap,hl,hg]

end OracleCount.RegularSecond.Aggregate.Phases
