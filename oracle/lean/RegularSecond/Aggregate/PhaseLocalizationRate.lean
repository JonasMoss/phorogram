module

public import RegularSecond.Aggregate.PhaseExceptional
public import RegularSecond.Aggregate.PhaseJoint

/-! # Polynomial localization of the empirical eight-phase rule

The mean curvature envelope also controls every grid within one gain scale
of the selected loss. At the edge of the window the deterministic gap grows
faster than this mean by a power of the central count. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineSpline

variable {f v f' : ℝ → ℝ} {C η : ℝ}

private theorem window_of_gap (D : LineSpline.Dens univ f v C)
    (he : 0 < η) (hu : η < 1/4) {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n,
      gap (LineSpline.pr v) n m ≤ A * lineScale f v n * bestCount (LineSpline.pr v) n ^ η →
      m ∈ window (LineSpline.pr v) η n := by
  let K := 2 * A * √(∫ x, f x ^ 2)
  have hk : 0 < K := by have := sq_pos D; unfold K; positivity
  have ht := ((isLittleO_log_rpow_rpow_atTop (1/2) he).comp_tendsto
    (tendsto_bestCount D.energy_pos)).def (inv_pos.mpr hk)
  filter_upwards [ht, menu_pos, eventually_gt_atTop 0,
    (tendsto_bestCount_rpow D.energy_pos (show 0 < 1/2 - 2*η by linarith)).eventually_ge_atTop 10]
    with n h hp hn hlarge m hm hg
  set M := bestCount (LineSpline.pr v) n
  have hM : 0 < M := bestCount_pos D.energy_pos hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hp m hm
  simp only [Function.comp_apply,Real.norm_eq_abs,← sqrt_eq_rpow,abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (rpow_nonneg (bestCount_pos D.energy_pos hn).le _)] at h
  have hb : 2 * (n:ℝ) * gap (LineSpline.pr v) n m ≤ M ^ (1/2 + 2*η : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2 * (n:ℝ))).trans ?_
    rw [lineScale,← pr_count,sqrt_mul hM.le]
    calc
      _ = √M * (K * √(log M)) * M ^ η := by unfold K M; field_simp
      _ ≤ √M * M ^ η * M ^ η := by
        have := (le_inv_mul_iff₀ hk).mp h
        gcongr
      _ = _ := by rw [sqrt_eq_rpow,← rpow_add hM,← rpow_add hM]; ring_nf
  have hc : CloseTo (LineSpline.pr v) n m := by
    by_contra hfar
    have h1 := gap_far D.energy_pos hn hm' (not_le.mp hfar)
    have h2 := gap_nonneg D.energy_pos hn hm'
    have h3 : 10 * M ^ (1/2 + 2*η : ℝ) ≤ M := by
      calc _ ≤ M ^ (1/2 - 2*η : ℝ) * M ^ (1/2 + 2*η : ℝ) :=
              mul_le_mul_of_nonneg_right hlarge (by positivity)
           _ = M := by rw [← rpow_add hM]; ring_nf; simp
    have hflo : (n:ℝ) * floorRisk (LineSpline.pr v) n = 3/2 * M := by
      unfold floorRisk M; field_simp
    unfold gap at h1 h2 hb
    linarith only [hM,h3,hflo,hb,mul_le_mul_of_nonneg_left h1 hn'.le,
      mul_le_mul_of_nonneg_left h2 hn'.le]
  have hd := (div_le_iff₀ (by positivity : 0 < 2*M*n)).mp (gap_near D.energy_pos hn hc).1
  apply mem_window.mpr
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc _ ≤ M * (2 * n * gap (LineSpline.pr v) n m) := by linarith
       _ ≤ M * M ^ (1/2 + 2*η : ℝ) := mul_le_mul_of_nonneg_left hb hM.le
       _ = (M ^ (3/4 + η : ℝ)) ^ 2 := by
         rw [← rpow_one_add' hM.le (by linarith),← rpow_mul_natCast hM.le]; push_cast; ring_nf

/-- Simultaneous localization, including the empirical choice and all menu
minimizers of realized loss. No tail moment or uniqueness assumption is used. -/
theorem localization_rate (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (he : 0 < η) (hu : η < 1/4) :
    ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ∃ m ∈ menu n, ∃ p : Fin 8,
      loss f (1/m) (edge m p) X ≤ selected f X + lineScale f f' n ∧
      lineCount f' n ^ (3/4 + η : ℝ) < |(m:ℝ) - lineCount f' n|} ≤
      ENNReal.ofReal ((n:ℝ)^(-(η/4))) := by
  obtain ⟨v,C,D,hv⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at D
  obtain ⟨L,hL,hcurv⟩ := Origins.curvature_for edge hf hs D hv edge_zero eight_covers
  have hr := (eight_phase_discrete hf hs).1
  filter_upwards [hcurv,hr.eventually_le_const one_pos,Origins.selected_integrable edge hf,
    line_pos D, Origins.pick_spec edge, menu_pos, eventually_gt_atTop 0,
    (tendsto_bestCount D.energy_pos).eventually_ge_atTop 1,
    window_of_gap D he hu (show 0 < L+4 by positivity),hf.count_power domain he]
    with n hc hr hi hg hp hm hn hM hw ht
  obtain ⟨B,hB,hmean,hbound⟩ := hc
  have eq : bestCount (LineSpline.pr v) n = lineCount f' n :=
    (pr_count v n).trans (LineSpline.count_congr hv n)
  have es := scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv n
  rw [← es] at hr
  rw [← eq] at ht
  rw [← es,← eq]
  let M := bestCount (LineSpline.pr v) n
  let γ := lineScale f v n
  let R := fun X : Fin n → ℝ => selected f X - bestLoss eightGrids f X
  let Y := fun X : Fin n → ℝ => 2 * R X + B X
  have hR : Integrable R (sampleLaw f n) := hi.sub (eight_integrable hf n)
  have hY : Integrable Y (sampleLaw f n) := (hR.const_mul 2).add hB
  have hy : 0 ≤ᵐ[sampleLaw f n] Y := by
    filter_upwards [hbound] with X hx
    have hk := (hp X).1
    have hk' : (0:ℝ) < pick X := by exact_mod_cast hm _ hk
    exact (gap_nonneg D.energy_pos hn hk').trans (hx _ hk (phase (pick X) X))
  have hE : ∫ X, Y X ∂sampleLaw f n ≤ (L+2)*γ := by
    unfold Y
    rw [integral_add (hR.const_mul 2) hB, integral_const_mul]
    have hreg : ∫ X, R X ∂sampleLaw f n ≤ γ := (div_le_one hg).mp hr
    linarith only [hreg,hmean]
  let t := (L+2)*γ*M^η
  have hγ : 0 < γ := hg
  have hM0 : 0 < M := by linarith
  have ht0 : 0 < t := by unfold t; positivity
  have hprob := D.weak.isProbability_sample n
  refine (measure_mono_ae (t := {X | t ≤ Y X}) ?_).trans ?_
  · filter_upwards [hbound] with X hx hbad
    obtain ⟨m,hmem,p,hl,hout⟩ := hbad
    by_contra hnot
    have hsmall : 2 * (selected f X - bestLoss eightGrids f X) + B X < (L+2)*γ*M^η :=
      lt_of_not_ge hnot
    have hmul := mul_le_mul_of_nonneg_left (one_le_rpow hM he.le) hγ.le
    apply hout.not_ge
    apply mem_window.mp
    apply hw m hmem
    linarith only [hx m hmem p,hsmall,hmul,hl]
  · rw [← ofReal_measureReal (μ := sampleLaw f n) (s := {X | t ≤ Y X})]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ ht)
    apply le_of_mul_le_mul_left _ ht0
    refine ((mul_meas_ge_le_integral_of_nonneg hy hY t).trans hE).trans_eq ?_
    change _ = (L+2)*γ*M^η*M^(-η)
    rw [mul_assoc,← rpow_add hM0,add_neg_cancel,rpow_zero,mul_one]

/-- The paper window for the actual data-dependent count. -/
theorem pick_localization (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    ∀ᶠ n : ℕ in atTop, sampleLaw f n {X |
      lineCount f' n ^ (3/4 + 1/100 : ℝ) < |(pick X:ℝ) - lineCount f' n|} ≤
      ENNReal.ofReal ((n:ℝ)^(-(1/400):ℝ)) := by
  filter_upwards [localization_rate hf hs (by norm_num : (0:ℝ) < 1/100) (by norm_num),
    Origins.pick_spec edge] with n h hp
  rw [show (1/100:ℝ)/4 = 1/400 by norm_num] at h
  refine (measure_mono ?_).trans h
  intro X hx
  exact ⟨_,(hp X).1,phase (pick X) X,le_add_of_nonneg_right (by unfold lineScale; positivity),hx⟩

/-- Bound pilot error differences only inside the window. The predicate P
restricts the counts further for the fine comparison. -/
def windowError (f v : ℝ → ℝ) (P : ℕ → Prop) (t : ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  ∀ j ∈ menu n, j ∈ window (LineSpline.pr v) (1/100) n → P j → ∀ q : Fin 8,
  ∀ m ∈ menu n, m ∈ window (LineSpline.pr v) (1/100) n → P m → ∀ p : Fin 8,
  ∀ a ∈ lineMultipliers, errorAt f a X j q - errorAt f a X m p ≤ t

/-- With polynomially small failure probability the pilot comparison reduces
to attainment on the menu and two local bounds. Only the coarser bound is
needed at exceptional counts. -/
theorem local_comparison (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f') :
    PolyLikely f fun n X =>
      (∃ j ∈ menu n, ∃ q : Fin 8, loss f (1/j) (edge j q) X = bestLoss eightGrids f X) →
      windowError f v (fun _ => True) (1/100 * lineScale f v n) X →
      ∀ t, windowError f v (fun m => ¬ exceptional v C n m) t X → accurate f t X := by
  have hloc : PolyLikely f fun n X => ∀ m ∈ menu n, ∀ p : Fin 8,
      loss f (1/m) (edge m p) X ≤ selected f X →
      m ∈ window (LineSpline.pr v) (1/100) n := by
    refine ⟨(1/100)/4,by norm_num,?_⟩
    filter_upwards [localization_rate hf hs (by norm_num : (0:ℝ) < 1/100) (by norm_num)]
      with n hn
    refine (measure_mono ?_).trans hn
    intro X hx
    by_contra h
    apply hx
    intro m hm p hl
    rw [mem_window,pr_count,LineSpline.count_congr hv]
    exact le_of_not_gt fun ho => h ⟨m,hm,p,hl.trans (le_add_of_nonneg_right
      (by unfold lineScale; positivity)),ho⟩
  refine (hloc.and (exceptional_rate hf hs D hv)).mono ?_
  filter_upwards [Origins.pick_spec edge,menu_pos,eventually_gt_atTop 0,line_pos D]
    with n hp hm hn hg X hx hj hc t ht
  obtain ⟨j,hj,q,he⟩ := hj
  obtain ⟨hl,k,_,hk,hsep⟩ := hx
  obtain ⟨hw,hspec⟩ := hp X
  have hb : bestLoss eightGrids f X ≤ selected f X :=
    bestLoss_eight_le X (hm _ hw) (phase (pick X) X)
  have hjw := hl j hj q (he.le.trans hb)
  have hpw := hl _ hw (phase (pick X) X) le_rfl
  obtain ⟨a,ha,hd⟩ := Origins.compare_grids edge hf.sq hn X (hm _ hw) (hm _ hj)
    (phase (pick X) X) q (hspec j hj q).1
  have hs : selected f X - loss f (1/j) (edge j q) X ≤ 1/100 * lineScale f v n :=
    hd.trans (hc j hj hjw trivial q _ hw hpw trivial (phase (pick X) X) a ha)
  have hk0 := bestLoss_eight_le (f := f) X (hm _ hk) 0
  rw [show edge k 0 = 0 by simp [edge]] at hk0
  change bestLoss eightGrids f X ≤ lossAt f k X at hk0
  have hjg : ¬ exceptional v C n j := by
    intro h
    linarith only [hsep j h q,he,hk0,hg]
  have hpg : ¬ exceptional v C n (pick X) := by
    intro h
    have hbad : lossAt f k X + 1/100 * lineScale f v n < selected f X :=
      hsep _ h (phase (pick X) X)
    linarith only [hbad,hs,he,hk0]
  exact ⟨j,hj,q,he,ht j hj hjw hjg q _ hw hpw hpg (phase (pick X) X)⟩

end OracleCount.RegularSecond.Aggregate.Phases
