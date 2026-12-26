module
public import OneCut.Blocks
public import OneCut.Gain
public import OneCut.Glue
public import Patterns.White
import Mathlib.Tactic

/-! # The best price for a piecewise linear density

`nodal J f` is linear on each of J cells, and its noise has a constant rate there. So inside a cell
the cost is a rescaled copy of the model on the unit interval. Cut [0,1] by a fixed tree with
narrow bins. The bins inside the cells are independent blocks. The other bins are few.

`nodal_lower` and `nodal_upper`: at large scales the best price is `nodalWorth`, the integral over
the cells of `cellValue`. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Patterns HaarRisk SharpRisk GeneralPilot HaarRisk.NodalGrid AlmostSure

variable {Q : Pattern} {f : ℝ → ℝ} {J i : ℕ} {θ u v m : ℝ}

/-- Rate of the noise in cell i. -/
def level2 (J : ℕ) (f : ℝ → ℝ) (i : ℕ) : ℝ := side J (amp f) i^2

/-- Best price in cell i, per unit of length. -/
def cellValue (Q : Pattern) (θ : ℝ) (J : ℕ) (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  weight (side J f i) (level2 J f i)*rate Q (θ*level2 J f i)

/-- A step function on the cells. -/
def steps (J : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range J, (NodalGrid.cell J i).indicator (fun _ => c i) x

/-- Best price of the piecewise linear approximation. -/
def nodalWorth (Q : Pattern) (θ : ℝ) (J : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, steps J (cellValue Q θ J f) x

theorem steps_int (J : ℕ) (c : ℕ → ℝ) (u v : ℝ) : IntervalIntegrable (steps J c) volume u v := by
  rw [intervalIntegrable_iff]
  exact integrable_finsetSum _ fun i _ => (integrableOn_const (by simp)).indicator measurableSet_Ioo

theorem steps_on (hi : i < J) {x : ℝ} (hx : x ∈ NodalGrid.cell J i) (c : ℕ → ℝ) :
    steps J c x = c i := by
  unfold steps
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi),indicator_of_mem hx]
  intro k _ hk
  apply indicator_of_notMem
  have hJ : 0 < (J:ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  intro hk'
  rcases lt_or_gt_of_ne hk with h|h
  · have hn : (k:ℝ)+1 ≤ i := by exact_mod_cast h
    exact (not_lt.mpr (div_le_div_of_nonneg_right hn hJ.le)) (hx.1.trans hk'.2)
  · have hn : (i:ℝ)+1 ≤ k := by exact_mod_cast h
    exact (not_lt.mpr (div_le_div_of_nonneg_right hn hJ.le)) (hk'.1.trans hx.2)

theorem steps_cell (hi : i < J) (huv : u ≤ v) (hu : (i:ℝ)/J ≤ u) (hv : v ≤ ((i:ℝ)+1)/J)
    (c : ℕ → ℝ) : ∫ x in u..v, steps J c x = (v-u)*c i := by
  have hc : EqOn (steps J c) (fun _ => c i) (uIoo u v) := by
    rw [uIoo_of_le huv]
    exact fun x hx => steps_on hi ⟨hu.trans_lt hx.1,hx.2.trans_le hv⟩ c
  rw [intervalIntegral.integral_congr_uIoo hc,intervalIntegral.integral_const,smul_eq_mul]

theorem steps_bound (J : ℕ) (c : ℕ → ℝ) : ∃ K, 0 ≤ K ∧ ∀ u v, u ≤ v →
    |∫ x in u..v, steps J c x| ≤ K*(v-u) := by
  refine ⟨∑ i ∈ Finset.range J, |c i|,Finset.sum_nonneg fun i _ => abs_nonneg _,fun u v huv => ?_⟩
  rw [← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr huv)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs]
  by_cases h : x ∈ NodalGrid.cell J i
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h,abs_zero]; exact abs_nonneg _

/-! ### Good bins -/

/-- The bin lies in a cell with a slope and with noise. -/
def Good (J : ℕ) (f : ℝ → ℝ) (e : ℝ × ℝ) : Prop :=
  ∃ i : ℕ, i < J ∧ (i:ℝ)/J ≤ e.1 ∧ e.2 ≤ ((i:ℝ)+1)/J ∧ side J f i ≠ 0 ∧ 0 < level2 J f i

/-- The bin has a node inside. -/
def Cross (J : ℕ) (e : ℝ × ℝ) : Prop :=
  ∃ x ∈ (Finset.range (J+1)).image (fun i : ℕ => (i:ℝ)/J), e.1 < x ∧ x < e.2

/-- A bin without a node inside that is not good lies in a cell with no slope or no noise. -/
theorem silent_cell (hJ : 0 < J) {e : ℝ × ℝ} (h0 : 0 ≤ e.1) (h : e.1 < e.2) (h1 : e.2 ≤ 1)
    (hc : ¬ Cross J e) (hg : ¬ Good J f e) : ∃ i : ℕ, i < J ∧ (i:ℝ)/J ≤ e.1 ∧
      e.2 ≤ ((i:ℝ)+1)/J ∧ (side J f i = 0 ∨ side J (amp f) i = 0) := by
  obtain ⟨i,hi,h2,h3⟩ := one_cell hJ h0 h h1 hc
  refine ⟨i,hi,h2,h3,?_⟩
  by_contra! hz
  exact hg ⟨i,hi,h2,h3,hz.1,by have := hz.2; unfold level2; positivity⟩

open Classical in
/-- The good bins of a tree. -/
def goods (V : PTree (one Q)) (J : ℕ) (f : ℝ → ℝ) : Bins := (V.bins 0 1).filter (Good J f)

theorem sum_bins (V : PTree (one Q)) (F : ℝ → ℝ) :
    F 1-F 0 = ∑ e ∈ V.bins 0 1, (F e.2-F e.1) := by
  rw [← V.fold_diff F 0 1,V.fold_bins zero_lt_one]

/-- Only bins with a node inside count for the error. -/
theorem good_sum (hJ : 0 < J) (θ : ℝ) (f : ℝ → ℝ) : ∃ K, 0 ≤ K ∧ ∀ (V : PTree (one Q)) (γ : ℝ),
    0 ≤ γ → V.Narrow γ 0 1 → |nodalWorth Q θ J f-∑ e ∈ goods V J f,
      ∫ x in e.1..e.2, steps J (cellValue Q θ J f) x| ≤ K*((J+1)*γ) := by
  classical
  set s := steps J (cellValue Q θ J f) with hs
  obtain ⟨K,hK,hb⟩ := steps_bound J (cellValue Q θ J f)
  refine ⟨K,hK,fun V γ hγ hV => ?_⟩
  have e1 : nodalWorth Q θ J f = ∑ e ∈ V.bins 0 1, ∫ x in e.1..e.2, s x := by
    have h := sum_bins V fun t => ∫ x in (0:ℝ)..t, s x
    rw [intervalIntegral.integral_same,sub_zero] at h
    rw [nodalWorth,h]
    exact Finset.sum_congr rfl fun e _ =>
      intervalIntegral.integral_interval_sub_left (steps_int _ _ _ _) (steps_int _ _ _ _)
  have e2 : ∑ e ∈ goods V J f, ∫ x in e.1..e.2, s x =
      ∑ e ∈ V.bins 0 1, if Good J f e then ∫ x in e.1..e.2, s x else 0 := Finset.sum_filter _ _
  rw [e1,e2,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hw := bad_width V.free ((Finset.range (J+1)).image (fun i : ℕ => (i:ℝ)/J)) hγ hV
  have hc : (((Finset.range (J+1)).image (fun i : ℕ => (i:ℝ)/J)).card:ℝ) ≤ J+1 := by
    exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_right hc hγ)) hK)
  rw [Finset.mul_sum,Finset.sum_filter]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨h0,h,h1⟩ := V.proper he
  have hn : 0 ≤ K*(e.2-e.1) := mul_nonneg hK (sub_nonneg.mpr h.le)
  by_cases hg : Good J f e
  · rw [ite_eq_left hg,sub_self,abs_zero]; split_ifs <;> [exact hn; exact le_rfl]
  rw [ite_eq_right hg,sub_zero]
  by_cases hx : Cross J e
  · rw [ite_eq_left (show ∃ x ∈ _, _ from hx)]; exact hb _ _ h.le
  · rw [ite_eq_right (show ¬ ∃ x ∈ _, _ from hx)]
    obtain ⟨i,hi,h2,h3,h4⟩ := silent_cell hJ h0 h h1 hx hg
    rw [hs,steps_cell hi h.le h2 h3,cellValue]
    rcases h4 with h4|h4 <;>
      simp [weight,level2,h4,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]

/-! ### The blocks -/

/-- Cell of a good bin. -/
def idx (e : {e // e ∈ goods (Q := Q) V J f}) : ℕ := by
  classical exact ((Finset.mem_filter.mp e.2).2).choose

variable {V : PTree (one Q)}

theorem idx_spec (e : {e // e ∈ goods V J f}) : idx e < J ∧ (idx e:ℝ)/J ≤ e.1.1 ∧
    e.1.2 ≤ ((idx e:ℝ)+1)/J ∧ side J f (idx e) ≠ 0 ∧ 0 < level2 J f (idx e) := by
  classical exact ((Finset.mem_filter.mp e.2).2).choose_spec

theorem good_proper (e : {e // e ∈ goods V J f}) : 0 ≤ e.1.1 ∧ e.1.1 < e.1.2 ∧ e.1.2 ≤ 1 := by
  classical exact V.proper (Finset.mem_filter.mp e.2).1

/-- Noise rate of a good bin at scale m. -/
def qq (m : ℝ) (e : {e // e ∈ goods V J f}) : ℝ := level2 J f (idx e)/m

/-- Logarithm of the scaled length of a good bin. -/
def xx (m : ℝ) (e : {e // e ∈ goods V J f}) : ℝ :=
  log m+log (e.1.2-e.1.1)+log (side J f (idx e)^2/level2 J f (idx e))/3

theorem good_blocks (V : PTree (one Q)) (J : ℕ) (f : ℝ → ℝ) (hm : 1 ≤ m) :
    Blocks whiteLaw (whiteProcess (nodalNoise J f) m) (nodalClock J f m)
      (fun e : {e // e ∈ goods V J f} => e.1) (qq m) := by
  classical
  refine ⟨nodal_clock J f m hm,fun e => (good_proper e).2.1,fun e e' h => ?_,
    fun e => div_pos (idx_spec e).2.2.2.2 (by linarith),fun e u v h1 h2 h3 => ?_⟩
  · rcases V.free.sep _ (Finset.mem_filter.mp e.2).1 _ (Finset.mem_filter.mp e'.2).1 with h4|h4
    · exact absurd (Subtype.ext h4) h
    · exact h4
  · obtain ⟨hi,h4,h5,-,-⟩ := idx_spec e
    obtain ⟨h6,-,h7⟩ := good_proper e
    exact clock_diff hi h2 (h4.trans h1) (h3.trans h5) (h6.trans h1) (h3.trans h7) f m

theorem block_cost (hm : 1 ≤ m) (e : {e // e ∈ goods V J f}) (T : PTree (one Q)) (B : ℝ → ℝ) :
    Patterns.cost (nodal J f) B m T e.1.1 e.1.2 =
      qq m e*unit T (xx m e) (zoom (qq m e) e.1.1 e.1.2 B) := by
  obtain ⟨hi,h4,h5,h6,h7⟩ := idx_spec e
  obtain ⟨-,h,-⟩ := good_proper e
  obtain ⟨c,hc⟩ := nodal_affine hi h4 h5 f
  have hm0 : 0 < m := by linarith
  have hw := sub_pos.mpr h
  have hz := piece_noise h6 h7 hw hm0
  rw [local_rel T (nodal_signal f J).cont h hc (div_pos h7 hm0) (piece_bias h6 h7 hw hm0) hz,
    rel_eq _ _ (by rw [zoom,atTime_eq ⟨le_rfl,zero_le_one⟩]; simp),← mul_assoc,hz]
  rfl

/-- At large scales a block is worth its length times the best price in its cell. -/
theorem worth_limit (hd : DenseCut Q) (hθ : 0 < θ) (hb : ∀ i < J, θ*level2 J f i ≤ 1/8)
    (e : {e // e ∈ goods V J f}) :
    Tendsto (fun m => worth Q (θ*m) (qq m e) (xx m e)) atTop
      (𝓝 (∫ x in e.1.1..e.1.2, steps J (cellValue Q θ J f) x)) := by
  obtain ⟨hi,h4,h5,h6,h7⟩ := idx_spec e
  obtain ⟨-,h,-⟩ := good_proper e
  have hw := sub_pos.mpr h
  rw [steps_cell hi h.le h4 h5,cellValue,← mul_assoc]
  have ht : Tendsto (fun m => xx m e) atTop atTop := tendsto_atTop_add_const_right _ _
    (tendsto_atTop_add_const_right _ _ tendsto_log_atTop)
  have hl := ((least_limit hd (mul_pos hθ h7) (hb _ hi)).comp ht).const_mul
    ((e.1.2-e.1.1)*weight (side J f (idx e)) (level2 J f (idx e)))
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hz := piece_noise h6 h7 hw hm
  have e1 : θ*m*qq m e = θ*level2 J f (idx e) := by unfold qq; field_simp
  have e2 : qq m e*exp (xx m e) =
      (e.1.2-e.1.1)*weight (side J f (idx e)) (level2 J f (idx e)) := by
    have h0 : exp (-(xx m e))*exp (xx m e) = 1 := by rw [← exp_add]; simp
    have h1 : (e.1.2-e.1.1)*weight (side J f (idx e)) (level2 J f (idx e))*exp (-(xx m e)) =
      qq m e := hz
    linear_combination (e.1.2-e.1.1)*weight (side J f (idx e)) (level2 J f (idx e))*h0-
      exp (xx m e)*h1
  rw [worth,e1,e2]; rfl

/-- **Lower half.** A rule whose trees have narrow bins pays at least `nodalWorth`. -/
theorem nodal_lower (hd : DenseCut Q) (hJ : 0 < J) (hθ : 0 < θ)
    (hb : ∀ i < J, θ*level2 J f i ≤ 1/8) {ε : ℝ} (hε : 0 < ε) :
    ∃ β > 0, ∀ᶠ m in atTop, ∀ (U : Type) [MeasurableSpace U] [Countable U]
      [MeasurableSingletonClass U] (ℓ : U → (WhiteVec → ℝ) → ℝ) (B L : ℝ), (∀ t, Measurable (ℓ t)) →
      (∀ t, ∃ T : PTree (one Q), T.Narrow β 0 1 ∧ ∀ ω,
        Patterns.cost (nodal J f) (fun x => whiteProcess (nodalNoise J f) m x ω) m T 0 1 ≤ ℓ t ω) →
      Fit whiteLaw ℓ B L → nodalWorth Q θ J f-ε ≤ L+B/(θ*m) := by
  classical
  obtain ⟨K,hK,hs⟩ := good_sum (Q := Q) hJ θ f
  have hJ' : (0:ℝ) < J+1 := by positivity
  let γ := ε/2/((K+1)*(J+1))
  have hγ : 0 < γ := by positivity
  obtain ⟨V,hV⟩ := exists_narrow Q hγ
  have herr : K*((J+1)*γ) ≤ ε/2 := by
    have : (K+1)*((J+1)*γ) = ε/2 := by simp only [γ]; field_simp
    nlinarith [mul_pos hJ' hγ]
  have hne : (V.bins 0 1).Nonempty := by
    by_contra h0
    have h2 := V.fold_diff (fun x => x) 0 1
    rw [PTree.fold_bins _ zero_lt_one,Finset.not_nonempty_iff_eq_empty.mp h0,
      Finset.sum_empty] at h2
    linarith
  obtain ⟨e0,he0,hmin⟩ := Finset.exists_min_image _ (fun e : ℝ × ℝ => e.2-e.1) hne
  have hw0 : 0 < e0.2-e0.1 := sub_pos.mpr (V.proper he0).2.1
  refine ⟨(e0.2-e0.1)/2,by linarith,?_⟩
  have hl := tendsto_finsetSum Finset.univ fun (e : {e // e ∈ goods V J f}) _ =>
    worth_limit hd hθ hb e
  rw [Finset.sum_coe_sort (goods V J f)
    fun e => ∫ x in e.1..e.2, steps J (cellValue Q θ J f) x] at hl
  filter_upwards [eventually_ge_atTop 1,hl.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))]
    with m hm hlim
  intro U _ _ _ ℓ B L hℓ hT hf
  have hm0 : 0 < m := by linarith
  have h := block_lower (Q := Q) (x := xx m) hℓ (good_blocks V J f hm) (mul_pos hθ hm0)
    (fun e => by
      have := hb _ (idx_spec e).1
      unfold qq; rwa [show θ*m*(level2 J f (idx e)/m) = θ*level2 J f (idx e) by field_simp])
    (fun t => ?_) hf
  · linarith [(abs_le.mp (hs V γ hγ.le hV)).2]
  obtain ⟨T,h1,h2⟩ := hT t
  obtain ⟨c,hc⟩ := split_over V zero_lt_one
    (fun e he => by linarith [hmin e he]) T h1
  refine ⟨fun e => c e.1.1 e.1.2,fun ω => le_trans ?_ (h2 ω)⟩
  rw [Patterns.cost,hc,V.fold_bins zero_lt_one]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (Good J f) _) fun e he _ => cost_nonneg _ _ _ _ (V.proper he).2.1)
  refine Eq.trans ?_ (Finset.sum_coe_sort (goods V J f) fun e => Patterns.cost (nodal J f)
    (fun x => whiteProcess (nodalNoise J f) m x ω) m (c e.1 e.2) e.1 e.2)
  exact Finset.sum_congr rfl fun e _ => (block_cost hm e _ _).symm

/-! ### The upper half -/

/-- One tree with bins of width about d. -/
theorem tree_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → ℝ} {A g F : ℝ → ℝ} {η d l r : ℝ} (h : Fine (one Q) η) (hf : SobolevSignal F g)
    (hx : GaussianClock μ X A) (m : ℝ) (hd : 0 < d) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hw : η*d ≤ r-l) : ∃ T : PTree (one Q), Integrable (fun ω => Patterns.cost F (fun x => X x ω) m T l r) μ ∧
      ∫ ω, Patterns.cost F (fun x => X x ω) m T l r ∂μ ≤ treeEnergy g m d l r+(A r-A l)/(η*d) := by
  obtain ⟨T,-,h1,h2,-⟩ := h.refine () hd le_rfl hl hr .leaf hlr (PTree.leaf_wide.mpr hw)
  obtain ⟨V,hv,hb,hF⟩ := T.embed hlr
  obtain ⟨hi,he⟩ := fixed_mean (m := m) (b := d) hf hx hv (mul_pos h.pos hd)
    (by rw [hb]; exact fun e he => ⟨h1 e he,h2 e he⟩)
  exact ⟨T,hi.congr (Eventually.of_forall fun ω => hF _),
    (integral_congr_ae (Eventually.of_forall fun ω => (hF _).symm)).trans_le he⟩

/-- Without slope or without noise a fixed tree costs almost nothing. -/
theorem silent_mean (hJ : 0 < J) {e : ℝ × ℝ} (h0 : 0 ≤ e.1) (h : e.1 < e.2) (h1 : e.2 ≤ 1)
    (hc : ¬ Cross J e) (hg : ¬ Good J f e) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∃ T : PTree (one Q),
      Integrable (fun ω => Patterns.cost (nodal J f) (fun x => whiteProcess (nodalNoise J f) m x ω) m
        T e.1 e.2) whiteLaw ∧
      ∫ ω, Patterns.cost (nodal J f) (fun x => whiteProcess (nodalNoise J f) m x ω) m T e.1 e.2 ∂whiteLaw ≤ ε := by
  obtain ⟨η,hη1,hS⟩ := exists_fine (one Q)
  have hη := hS.pos
  have hw := sub_pos.mpr h
  obtain ⟨i,hi,h2,h3,h4⟩ := silent_cell hJ h0 h h1 hc hg
  have hstep (m : ℝ) := clock_diff hi h.le h2 h3 h0 h1 f m
  rcases h4 with h4|h4
  · have hl : Tendsto (fun m : ℝ => side J (amp f) i^2/m*(e.2-e.1)/(η*(e.2-e.1))) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := side J (amp f) i^2)).div_atTop
        (tendsto_id (α := ℝ))).mul_const (e.2-e.1)
      simpa using this.div_const (η*(e.2-e.1))
    filter_upwards [eventually_ge_atTop 1,hl.eventually (ge_mem_nhds hε)] with m hm hlim
    obtain ⟨T,hT,hT'⟩ := tree_mean hS (nodal_signal f J) (nodal_clock J f m hm) m hw h0 h h1
      (mul_le_of_le_one_left hw.le hη1)
    refine ⟨T,hT,hT'.trans ?_⟩
    rw [treeEnergy,energy_on hi h.le h2 h3,h4,hstep]
    simpa using hlim
  · set E := ∫ x in e.1..e.2, deriv (nodal J f) x^2
    have ht : Tendsto (fun m : ℝ => 1/m^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have hl := ht.mul_const E
    rw [zero_mul] at hl
    filter_upwards [eventually_ge_atTop 1,hl.eventually (ge_mem_nhds hε),
      ht.eventually (ge_mem_nhds hw)] with m hm hlim hd
    have hm0 : 0 < m := by linarith
    obtain ⟨T,hT,hT'⟩ := tree_mean (d := 1/m^2) hS (nodal_signal f J) (nodal_clock J f m hm) m
      (by positivity) h0 h h1 ((mul_le_of_le_one_left (by positivity) hη1).trans hd)
    refine ⟨T,hT,hT'.trans ?_⟩
    rw [hstep,h4]
    refine le_trans (le_of_eq ?_) hlim
    unfold treeEnergy
    simp only [E]
    field_simp
    ring

/-- In every bin some fixed tree costs at most a constant times the length. -/
theorem cross_mean (J : ℕ) (f : ℝ → ℝ) : ∃ K, 0 ≤ K ∧ ∀ e : ℝ × ℝ, 0 ≤ e.1 → e.1 < e.2 → e.2 ≤ 1 →
    ∀ᶠ m in atTop, ∃ T : PTree (one Q),
      Integrable (fun ω => Patterns.cost (nodal J f) (fun x => whiteProcess (nodalNoise J f) m x ω) m
        T e.1 e.2) whiteLaw ∧
      ∫ ω, Patterns.cost (nodal J f) (fun x => whiteProcess (nodalNoise J f) m x ω) m T e.1 e.2 ∂whiteLaw ≤
        K*(e.2-e.1) := by
  obtain ⟨η,hη1,hS⟩ := exists_fine (one Q)
  have hη := hS.pos
  obtain ⟨L,hL,hl⟩ := nodal_bound J f
  obtain ⟨N,hN,hn⟩ := nodal_bound J (amp f)
  refine ⟨L+N/η,by positivity,fun e h0 h h1 => ?_⟩
  have hw := sub_pos.mpr h
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (1/(e.2-e.1))] with m hm hm'
  have hm0 : 0 < m := by linarith
  have hd : 1/m ≤ e.2-e.1 := (one_div_le hm0 hw).mpr hm'
  obtain ⟨T,hT,hT'⟩ := tree_mean (d := 1/m) hS (nodal_signal f J) (nodal_clock J f m hm) m
    (by positivity) h0 h h1 ((mul_le_of_le_one_left (by positivity) hη1).trans hd)
  refine ⟨T,hT,hT'.trans ?_⟩
  rw [clock_step h.le h0 h1]
  have h3 : treeEnergy (deriv (nodal J f)) m (1/m) e.1 e.2 ≤ L*(e.2-e.1) := by
    refine le_trans (le_of_eq ?_) (hl _ _ h.le)
    unfold treeEnergy; field_simp
  have h4 : (∫ x in e.1..e.2, deriv (nodal J (amp f)) x^2)/m/(η*(1/m)) ≤ N/η*(e.2-e.1) := by
    refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right (hn _ _ h.le) hη.le).trans_eq
      (by ring : N*(e.2-e.1)/η = N/η*(e.2-e.1)))
    field_simp
  rw [add_mul]
  exact add_le_add h3 h4

/-- **Upper half.** Some rule pays almost `nodalWorth`. -/
theorem nodal_upper (hd : DenseCut Q) (hJ : 0 < J) (hθ : 0 < θ)
    (hb : ∀ i < J, θ*level2 J f i ≤ 1/8) (hs : ∀ i < J, Sep Q (θ*level2 J f i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Type) (_ : Fintype E), ∀ᶠ m in atTop,
      ∃ (φ : (E → PTree (one Q)) → PTree (one Q)) (B L : ℝ),
        Fit whiteLaw (fun c ω => Patterns.cost (nodal J f)
          (fun x => whiteProcess (nodalNoise J f) m x ω) m (φ c) 0 1) B L ∧
        L+B/(θ*m) ≤ nodalWorth Q θ J f+ε := by
  classical
  obtain ⟨K,hK,hsum⟩ := good_sum (Q := Q) hJ θ f
  obtain ⟨K',hK',hcr⟩ := cross_mean (Q := Q) J f
  have hJ' : (0:ℝ) < J+1 := by positivity
  let γ := ε/4/((K+K'+1)*(J+1))
  have hγ : 0 < γ := by positivity
  obtain ⟨V,hV⟩ := exists_narrow Q hγ
  have herr : (K+K')*((J+1)*γ) ≤ ε/4 := by
    have : (K+K'+1)*((J+1)*γ) = ε/4 := by simp only [γ]; field_simp
    nlinarith [mul_pos hJ' hγ]
  let bads := (V.bins 0 1).filter fun e => ¬ Good J f e
  let δ := ε/4/((V.bins 0 1).card+1)
  have hδ : 0 < δ := by positivity
  let cap := fun e : ℝ × ℝ => if Cross J e then K'*(e.2-e.1) else δ
  have hbad : ∀ e ∈ bads, ∀ᶠ m in atTop, ∃ T : PTree (one Q),
      Integrable (fun ω => Patterns.cost (nodal J f) (fun x => whiteProcess (nodalNoise J f) m x ω) m
        T e.1 e.2) whiteLaw ∧
      ∫ ω, Patterns.cost (nodal J f) (fun x => whiteProcess (nodalNoise J f) m x ω) m T e.1 e.2 ∂whiteLaw ≤
        cap e := by
    intro e he
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp he
    obtain ⟨h3,h4,h5⟩ := V.proper h1
    by_cases hc : Cross J e
    · simpa only [cap,ite_eq_left hc] using hcr e h3 h4 h5
    · simpa only [cap,ite_eq_right hc] using silent_mean (Q := Q) hJ h3 h4 h5 hc h2 hδ
  have hcap : ∑ e ∈ bads, cap e ≤ K'*((J+1)*γ)+ε/4 := by
    have h1 : ∀ e ∈ V.bins 0 1, 0 ≤ cap e := fun e he => by
      simp only [cap]; split_ifs
      · exact mul_nonneg hK' (sub_nonneg.mpr (V.proper he).2.1.le)
      · exact hδ.le
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun e he _ => h1 e he).trans ?_
    have h2 : ∑ e ∈ V.bins 0 1, cap e ≤
        ∑ e ∈ V.bins 0 1, ((if Cross J e then K'*(e.2-e.1) else 0)+δ) :=
      Finset.sum_le_sum fun e _ => by simp only [cap]; split_ifs <;> linarith
    refine h2.trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_filter,← Finset.mul_sum]
    have hw : ∑ e ∈ V.bins 0 1 with Cross J e, (e.2-e.1) ≤
        ((Finset.range (J+1)).image (fun i : ℕ => (i:ℝ)/J)).card*γ := by
      convert bad_width V.free ((Finset.range (J+1)).image (fun i : ℕ => (i:ℝ)/J)) hγ.le hV using 3
      exact Iff.rfl
    have hc : (((Finset.range (J+1)).image (fun i : ℕ => (i:ℝ)/J)).card:ℝ) ≤ J+1 := by
      exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)
    refine add_le_add (mul_le_mul_of_nonneg_left
      (hw.trans (mul_le_mul_of_nonneg_right hc hγ.le)) hK') ?_
    have : ((V.bins 0 1).card+1:ℝ)*δ = ε/4 := by simp only [δ]; field_simp
    linarith
  have hl := tendsto_finsetSum Finset.univ fun (e : {e // e ∈ goods V J f}) _ =>
    worth_limit hd hθ hb e
  rw [Finset.sum_coe_sort (goods V J f)
    fun e => ∫ x in e.1..e.2, steps J (cellValue Q θ J f) x] at hl
  refine ⟨{e // e ∈ goods V J f},inferInstance,?_⟩
  filter_upwards [eventually_ge_atTop 1,(Finset.eventually_all bads).mpr hbad,
    hl.eventually (gt_mem_nhds (lt_add_of_pos_right _ (by linarith : 0 < ε/4)))]
    with m hm hT hlim
  have hm0 : 0 < m := by linarith
  choose! t ht ht' using hT
  have e1 (e : {e // e ∈ goods V J f}) : θ*m*qq m e = θ*level2 J f (idx e) := by
    unfold qq; field_simp
  obtain ⟨B,L,hf,hBL⟩ := block_upper (Q := Q) (good_blocks V J f hm) (mul_pos hθ hm0)
    (fun e => by rw [e1]; exact hb _ (idx_spec e).1)
    (fun e => by rw [e1]; exact hs _ (idx_spec e).1) (xx m)
  let g := fun ω => ∑ e ∈ bads, Patterns.cost (nodal J f)
    (fun x => whiteProcess (nodalNoise J f) m x ω) m (t e) e.1 e.2
  have hg : Integrable g whiteLaw := integrable_finsetSum _ ht
  have hg' : ∫ ω, g ω ∂whiteLaw ≤ K'*((J+1)*γ)+ε/4 := by
    simp only [g]
    rw [integral_finsetSum _ ht]
    exact (Finset.sum_le_sum ht').trans hcap
  let G := fun (c : {e // e ∈ goods V J f} → PTree (one Q)) (x y : ℝ) =>
    if h : (x,y) ∈ goods V J f then c ⟨(x,y),h⟩ else t (x,y)
  refine ⟨fun c => V.graft (G c) 0 1,B,L+∫ ω, g ω ∂whiteLaw,?_,?_⟩
  · have h := hf.shift hg
    convert h using 3 with c ω
    rw [Patterns.cost,graft_fold,V.fold_bins zero_lt_one,← Finset.sum_filter_add_sum_filter_not _ (Good J f)]
    congr 1
    · refine Eq.trans (Finset.sum_coe_sort (goods V J f) fun e => Patterns.cost (nodal J f)
        (fun x => whiteProcess (nodalNoise J f) m x ω) m (G c e.1 e.2) e.1 e.2).symm ?_
      refine Finset.sum_congr rfl fun e _ => (block_cost hm e _ _).trans ?_
      have : G c e.1.1 e.1.2 = c e := by simp only [G]; exact dite_eq_left e.2
      rw [this]; rfl
    · refine Finset.sum_congr rfl fun e he => ?_
      have hn : (e.1,e.2) ∉ goods V J f := fun h =>
        (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp h).2
      have : G c e.1 e.2 = t e := by simp only [G]; exact dite_eq_right hn
      rw [this]; rfl
  · have := (abs_le.mp (hsum V γ hγ.le hV)).1
    have h2 : L+B/(θ*m) < _ := hBL.trans_lt hlim
    nlinarith

end OracleCount.OneCut
