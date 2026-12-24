module
public import Patterns.Field
public import Patterns.Layout
public import HaarRisk.GaussianLimit
import Mathlib.Tactic

/-! # The risk in white noise

On a cell of the nodal approximation the slope and the noise rate are constant, and the oracle
is exactly a rescaled copy of the recursion on the unit interval. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Patterns
open HaarRisk SharpRisk GeneralPilot HaarRisk.NodalGrid

variable {ι : Type*} {S : ι → Pattern} {f g P B : ℝ → ℝ} {l r m c a x K q η : ℝ}

theorem local_rel (T : PTree S) (hf : Continuous f) (hlr : l < r)
    (ha : ∀ u ∈ Icc l r, f u = c+a*u) (hq : 0 < q) (hb : m^2*a^2*(r-l)^3 = K*exp (2*x))
    (hz : K*exp (-x) = q) : cost f B m T l r = K*rel T x (zoom q l r B) := by
  induction T generalizing l r K x with
  | leaf =>
    change treeCost f B m l r = _
    rw [treeCost,affine_bias hf hlr ha,zoom_value B hq hlr,rel,← hz]
    linear_combination hb/12
  | node i d ih =>
    rw [cost_node,rel,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp := (S i).pos j
    have hw := (S i).knot_lt hlr j
    have hd := (S i).knot_diff j (l := l) (r := r)
    have he : zoom q ((S i).knot l r j) ((S i).knot l r (j+1)) B = child (S i) j (zoom q l r B) := by
      rw [child,zoom_nested B ((S i).cut_nonneg j) ((S i).cut_lt j) ((S i).cut_le j.isLt)]
      unfold Pattern.knot
      rw [mul_comm (r-l),mul_comm (r-l)]
    rw [ih j (K := K*(S i).p j) (x := x+log ((S i).p j)) hw (fun u hu => ha u
      ⟨((S i).le_knot hlr.le _).trans hu.1,hu.2.trans ((S i).knot_le hlr.le j.isLt)⟩) ?_ ?_,he,
      mul_assoc]
    · rw [hd,mul_pow,mul_add,exp_add,two_mul (log _),exp_add,exp_log hp]
      linear_combination (S i).p j^3 * hb
    · rw [← hz,neg_add,exp_add,exp_neg (log _),exp_log hp]
      field_simp

theorem local_value (S : ι → Pattern) (hf : Continuous f) (hlr : l < r)
    (ha : ∀ u ∈ Icc l r, f u = c+a*u) (hq : 0 < q) (hb : m^2*a^2*(r-l)^3 = K*exp (2*x))
    (hz : K*exp (-x) = q) (hK : 0 ≤ K) :
    value S f B m l r = K*best S x (zoom q l r B) := by
  unfold value best
  rw [Real.mul_iInf_of_nonneg hK]
  exact iInf_congr fun T => local_rel T hf hlr ha hq hb hz

theorem reach_log (T : PTree S) (hlr : l < r) {e : ℝ × ℝ} (he : e ∈ T.bins l r) :
    log (e.2-e.1) - log (r-l) ∈ AddSubgroup.closure (logSteps S) := by
  induction T generalizing l r with
  | leaf =>
    rw [PTree.bins,Finset.mem_singleton] at he
    subst he
    simp
  | node i d ih =>
    rw [PTree.bins] at he
    obtain ⟨j,_,he⟩ := Finset.mem_biUnion.mp he
    have h := ih j ((S i).knot_lt hlr j) he
    rw [(S i).knot_diff,log_mul ((S i).pos j).ne' (sub_pos.mpr hlr).ne'] at h
    have h' := sub_mem h (AddSubgroup.subset_closure (⟨i,j,rfl⟩ : -log ((S i).p j) ∈ logSteps S))
    convert h' using 1
    ring

/-- What the limit needs to know about the profile. -/
structure Profile (S : ι → Pattern) (P : ℝ → ℝ) : Prop where
  cont : Continuous P
  periods : ∀ a ∈ AddSubgroup.closure (logSteps S), Function.Periodic P a
  limit : Tendsto (fun x => ∫ w, |best S x w-P x| ∂pathLaw) atTop (𝓝 0)

variable [Finite ι] [Nonempty ι]

theorem exists_profile (S : ι → Pattern) : ∃ P, Profile S P ∧
    (Dense (AddSubgroup.closure (logSteps S) : Set ℝ) → ∃ L, 0 ≤ L ∧ P = fun _ => L) := by
  obtain ⟨P,hc,hp,ht,hd⟩ := risk_profile S
  exact ⟨P,⟨hc,hp,self_average S hp ht⟩,hd⟩

omit [Finite ι] in
theorem Profile.period (h : Profile S P) : ∃ s, 0 < s ∧ Function.Periodic P s := by
  have i := Classical.arbitrary ι
  exact ⟨_,neg_pos.mpr (log_neg ((S i).pos ⟨0,(S i).kpos⟩) ((S i).p_lt _)),
    h.periods _ (AddSubgroup.subset_closure ⟨i,⟨0,(S i).kpos⟩,rfl⟩)⟩

omit [Finite ι] in
theorem Profile.bound (h : Profile S P) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |P x| ≤ C := by
  obtain ⟨s,hs,hp⟩ := h.period
  obtain ⟨C,hC⟩ := (hp.isBounded_of_continuous hs.ne' h.cont).exists_norm_le
  exact ⟨C,(norm_nonneg _).trans (hC _ (mem_range_self 0)),fun x => hC _ (mem_range_self x)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → ℝ → Ω → ℝ} {A R : ℝ → ℝ → ℝ} {e : ℝ × ℝ}

omit [Nonempty ι] [IsProbabilityMeasure μ] in
/-- Constant slope a ≠ 0 and constant noise rate b/m. -/
theorem local_good {b : ℝ} (hP : Profile S P) (he : Reach S e) (hf : Continuous f) (ha : a ≠ 0)
    (hb : 0 < b) (hs : ∀ u ∈ Icc e.1 e.2, f u = c+a*u)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m))
    (hA : ∀ m, 1 ≤ m → ∀ u v, e.1 ≤ u → u ≤ v → v ≤ e.2 → A m v-A m u = b/m*(v-u))
    (hR : ∀ m, R m e.2-R m e.1 = (e.2-e.1)*price P m a b) :
    Tendsto (fun m => ∫ ω, |blockCost S f X m e ω - (R m e.2-R m e.1)| ∂μ) atTop (𝓝 0) := by
  have hw := he.proper.2.1
  have hw' := sub_pos.mpr hw
  let K := (e.2-e.1)*weight a b
  let y := fun m => log m+log (e.2-e.1)+log (a^2/b)/3
  have hK : 0 ≤ K := mul_nonneg hw'.le (rpow_nonneg (by positivity) _)
  have htop : Tendsto y atTop atTop := tendsto_atTop_add_const_right _ _
    (tendsto_atTop_add_const_right _ _ tendsto_log_atTop)
  have hl := (hP.limit.comp htop).const_mul K
  rw [mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm
  have hm' := zero_lt_one.trans_le hm
  have hmap := zoom_law (hx m hm) (div_pos hb hm') hw (hA m hm)
  obtain ⟨T,hT⟩ := he
  have hper : P (y m) = P (log m+log (a^2/b)/3) := by
    have h := hP.periods _ (reach_log T zero_lt_one hT) (log m+log (a^2/b)/3)
    rw [sub_zero,log_one,sub_zero] at h
    rw [← h]
    congr 1
    unfold y
    ring
  have hmeas : Measurable fun w => |best S (y m) w-P (y m)| :=
    measurable_norm.comp ((best_measurable S _).sub_const _)
  have hint := integral_map (μ := μ) hmap.measurable.aemeasurable
    (f := fun w => |best S (y m) w-P (y m)|) hmeas.aestronglyMeasurable
  rw [hmap.map_eq] at hint
  simp only [Function.comp_apply]
  rw [hint,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hv : blockCost S f X m e ω = K*best S (y m) (zoom (b/m) e.1 e.2 fun t => X m t ω) :=
    local_value S hf hw hs (div_pos hb hm') (piece_bias ha hb hw' hm') (piece_noise ha hb hw' hm') hK
  dsimp only
  rw [hv,hR,price,← hper,← mul_assoc,← mul_sub,abs_mul,abs_of_nonneg hK]

/-- No slope or no noise. The mean cost of the block vanishes. -/
theorem local_silent (he : Reach S e) (hf : SobolevSignal f g)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (A m))
    (h : (∫ x in e.1..e.2, g x ^ 2) = 0 ∨ ∀ m, 1 ≤ m → A m e.2 = A m e.1)
    (hA : Tendsto (fun m => A m e.2-A m e.1) atTop (𝓝 0)) (hR : ∀ m, R m e.2-R m e.1 = 0) :
    Tendsto (fun m => ∫ ω, |blockCost S f X m e ω - (R m e.2-R m e.1)| ∂μ) atTop (𝓝 0) := by
  obtain ⟨η,h1,hS⟩ := exists_fine S
  have hη := hS.pos
  obtain ⟨h0,hw,hr⟩ := he.proper
  have hw' := sub_pos.mpr hw
  have hn (m ω) : 0 ≤ blockCost S f X m e ω := value_nonneg _ _ _ _ hw
  simp_rw [hR,sub_zero,abs_of_nonneg (hn _ _)]
  rcases h with h | h
  · have hl := hA.div_const (η*(e.2-e.1))
    rw [zero_div] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun m => integral_nonneg (hn m)) ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm
    refine (hS.block_mean hf (hx m hm) (d := e.2-e.1) hw' h0 hw hr
      (mul_le_of_le_one_left hw'.le h1)).trans_eq ?_
    unfold treeEnergy
    rw [h,mul_zero,zero_add]
  · have ht : Tendsto (fun m : ℝ => 1/m^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have hl := ht.mul_const (∫ x in e.1..e.2, g x ^ 2)
    rw [zero_mul] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun m => integral_nonneg (hn m)) ?_
    filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (ge_mem_nhds hw')] with m hm hd
    have hm' := zero_lt_one.trans_le hm
    refine (hS.block_mean hf (hx m hm) (d := 1/m^2) (by positivity) h0 hw hr
      ((mul_le_of_le_one_left (by positivity) h1).trans hd)).trans_eq ?_
    rw [h m hm,sub_self,zero_div,add_zero]
    unfold treeEnergy
    field_simp

/-- The nodal approximation has the block limits that localization needs. -/
theorem nodal_blocks (hP : Profile S P) {J : ℕ} (hJ : 0 < J)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (nodalClock J f m)) :
    ∃ B K, BlockLimit μ S (nodal J f) X (nodalTarget J f P) B K := by
  obtain ⟨η,h1,hS⟩ := exists_fine S
  have hη := hS.pos
  obtain ⟨C,hC,hp⟩ := hP.bound
  obtain ⟨L,hL,hl⟩ := nodal_bound J f
  obtain ⟨N,hN,hn⟩ := nodal_bound J (amp f)
  obtain ⟨M,hM,ht⟩ := target_bound hC hp J f
  have hinc {e : ℝ × ℝ} (he : Reach S e) (m : ℝ) (hm : 0 < m) :
      nodalClock J f m e.2 - nodalClock J f m e.1 ≤ N*(e.2-e.1)/m := by
    obtain ⟨hu,huv,hv⟩ := he.proper
    rw [clock_step huv.le hu hv]
    exact div_le_div_of_nonneg_right (hn _ _ huv.le) hm.le
  have hNη : 0 ≤ N/η := div_nonneg hN hη.le
  refine ⟨(Finset.range (J+1)).image (fun i : ℕ => (i:ℝ)/J),M+(L+N/η),by positivity,?_,?_,?_⟩
  · intro m _ e he
    have hw := he.proper.2.1.le
    exact (ht m _ _ hw).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (sub_nonneg.mpr hw))
  · intro e he hgood
    obtain ⟨hu,huv,hv⟩ := he.proper
    obtain ⟨i,hi,h2,h3⟩ := one_cell hJ hu huv hv hgood
    obtain ⟨c,hf⟩ := nodal_affine hi h2 h3 f
    have hr (m : ℝ) := target_diff hi huv.le h2 h3 f P m
    have hc (m : ℝ) (x y : ℝ) (hx : e.1 ≤ x) (hxy : x ≤ y) (hy : y ≤ e.2) :=
      clock_diff hi hxy (h2.trans hx) (hy.trans h3) (hu.trans hx) (hy.trans hv) f m
    by_cases h : side J f i ≠ 0 ∧ 0 < side J (amp f) i ^ 2
    · exact local_good hP he (nodal_signal f J).cont h.1 h.2 hf hx (fun m _ => hc m) hr
    have hz : side J f i = 0 ∨ side J (amp f) i = 0 := by
      by_contra! hz
      exact h ⟨hz.1,by have := hz.2; positivity⟩
    refine local_silent he (nodal_signal f J) hx ?_ ?_ fun m => ?_
    · rcases hz with hz | hz
      · left
        rw [energy_on hi huv.le h2 h3,hz]
        ring
      · right
        intro m _
        have := hc m _ _ le_rfl huv.le le_rfl
        rw [hz] at this
        exact sub_eq_zero.mp (this.trans (by ring))
    · have h := ((tendsto_const_nhds (x := side J (amp f) i ^ 2)).div_atTop
        (tendsto_id (α := ℝ))).mul_const (e.2-e.1)
      rw [zero_mul] at h
      exact h.congr fun m => (hc m _ _ le_rfl huv.le le_rfl).symm
    · rw [hr]
      rcases hz with hz | hz <;>
        simp [price,weight,hz,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
  · intro e he _
    obtain ⟨hu,huv,hv⟩ := he.proper
    have hw := sub_pos.mpr huv
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/(e.2-e.1))] with m hm hm'
    have hm0 := zero_lt_one.trans_le hm
    have hd : 1/m ≤ e.2-e.1 := (one_div_le hm0 hw).mpr hm'
    refine (hS.block_mean (nodal_signal f J) (hx m hm) (d := 1/m) (by positivity) hu huv hv
      ((mul_le_of_le_one_left (by positivity) h1).trans hd)).trans ?_
    have h2 := div_le_div_of_nonneg_right (hinc he m hm0) (by positivity : 0 ≤ η*(1/m))
    have h3 : N*(e.2-e.1)/m/(η*(1/m)) = N/η*(e.2-e.1) := by field_simp
    have h4 : treeEnergy (deriv (nodal J f)) m (1/m) e.1 e.2 =
        ∫ x in e.1..e.2, deriv (nodal J f) x ^ 2 := by
      unfold treeEnergy
      field_simp
    rw [h4]
    have := hl _ _ huv.le
    nlinarith [mul_nonneg hM hw.le]

/-! ### All densities with a square-integrable derivative -/

/-- Mean normalized cost of the oracle for the menu S in Gaussian noise. -/
def whiteRisk (S : ι → Pattern) (f : ℝ → ℝ) (m : ℝ) :=
  meanCost whiteLaw S (ext f) (whiteProcess (densityAmp f) m) m

theorem white_phase_limit (hf : H1Density f) (hP : Profile S P) :
    Tendsto (fun m => whiteRisk S f m - phaseIntegral P f m) atTop (𝓝 0) := by
  obtain ⟨s,hs,hper⟩ := hP.period
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h : 0 < ε/3 := by positivity
  have ht := uniform_phase (D := fun J m =>
    (nodalTarget J f P m 1 - nodalTarget J f P m 0) - phaseIntegral P f m)
      (nodal_price hf hP.cont hs hper) h
  obtain ⟨J,hJ,h₁,h₂⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((nodal_mean whiteLaw hf S h).and ht)).exists
  obtain ⟨B,K,hB⟩ := nodal_blocks hP hJ (nodal_clock J f)
  have hA : Tendsto (fun m => nodalClock J f m 1-nodalClock J f m 0) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := ∫ x in (0:ℝ)..1, deriv (nodal J (amp f)) x ^ 2)).div_atTop
      tendsto_id).congr fun m => (clock_step zero_le_one le_rfl le_rfl J f m).symm
  have hl := hB.mean_limit (nodal_clock J f) (nodal_signal f J) hA
  filter_upwards [eventually_ge_atTop (1:ℝ),Metric.tendsto_nhds.mp hl _ h] with m hm hb
  rw [Real.dist_eq,sub_zero] at hb ⊢
  have ha := abs_le.mp (h₁ m hm _ _ _ _ _ (density_clock hf m hm) (nodal_clock J f m hm)
    (diff_clock hf J m hm) (white_mass hf m).le (whiteClock_increment _ m).le)
  have hc := abs_lt.mp (h₂ m)
  unfold whiteRisk
  rw [abs_lt] at hb ⊢
  constructor <;> linarith only [ha,hb,hc]

end OracleCount.Patterns
