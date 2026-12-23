module

public import Intrinsic.DyadicCuts
import Mathlib.Tactic

/-! Transfer from finite cell strings to the original iid observations.
Half-open cells agree with the empirical histogram convention. -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Dyadic
open GeneralPilot SharpRisk SharpCount Layout

variable {n : ℕ} {f : ℝ → ℝ}

theorem compactLaw (h : H1Density f) :
    Density (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) where
  cont := h.dens.cont
  pos x _ := h.dens.nonneg x
  mass := h.dens.mass
  deriv := (memLp_two_iff_integrable_sq
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (h.dens.int 0 1)).1).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (h.dens.sq 0 1))
  ftc l x _ _ _ := h.dens.ftc l x

def interval (a : Fin (cells n)) :=
  Ico (cut (cells n) a.val) (cut (cells n) (a.val+1))

def box (x : Sample n) := Set.pi univ fun i => interval (x i)

theorem box_meas (x : Sample n) : MeasurableSet (box x) :=
  MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico

theorem box_unique {X : Fin n → ℝ} {x y : Sample n} (hx : X ∈ box x) (hy : X ∈ box y) :
    x = y := by
  funext i
  have hu (a b : Fin (cells n)) (ha : X i ∈ interval a) (hb : X i ∈ interval b) : b ≤ a := by
    by_contra! h
    exact (not_lt.mpr (((cut_inc (cells_pos n)).monotone h).trans hb.1)) ha.2
  exact le_antisymm (hu _ _ (hy i (mem_univ _)) (hx i (mem_univ _)))
    (hu _ _ (hx i (mem_univ _)) (hy i (mem_univ _)))

theorem box_weight (h : H1Density f) (x : Sample n) :
    (sampleLaw f n).real (box x) = ((compactLaw h).law n).weight x := by
  have := h.dens.prob
  rw [sampleLaw,← h.law_ext,measureReal_def,iidLaw,box,Measure.pi_pi,ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp := cells_pos n
  have hl : 0 ≤ cut (cells n) (x i).val := by unfold cut; positivity
  have hr := ((cut_inc hp).monotone (x i).isLt).trans_eq (cut_last hp)
  exact (densLaw_Ico h.dens hl ((cut_inc hp) (Nat.lt_succ_self _)).le hr).trans
    (prim_sub h.dens.cont _ _)

theorem box_ae (h : H1Density f) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∃ x : Sample n, X ∈ box x := by
  have := sampleLaw_prob h n
  have hd : Pairwise (Function.onFun Disjoint (box (n := n))) :=
    fun _ _ hne => Set.disjoint_left.mpr fun _ hx hy => hne (box_unique hx hy)
  have h1 : (sampleLaw f n).real (⋃ x : Sample n, box x) = 1 := by
    rw [measureReal_iUnion_fintype hd box_meas]
    simpa only [CellLaw.expect,mul_one,box_weight h] using
      ((compactLaw h).law n).expect_const (n := n) 1
  have h0 : (sampleLaw f n) (⋃ x : Sample n, box x)ᶜ = 0 := by
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    rw [measureReal_compl (MeasurableSet.iUnion box_meas),probReal_univ,h1,sub_self]
  exact (ae_iff.mpr h0 : ∀ᵐ X ∂sampleLaw f n, X ∈ ⋃ x : Sample n, box x).mono
    fun _ hx => mem_iUnion.mp hx

open Classical in
def indices (X : Fin n → ℝ) : Sample n :=
  if h : ∃ x, X ∈ box x then h.choose else fun _ => ⟨0,cells_pos n⟩

theorem indices_eq {X : Fin n → ℝ} {x : Sample n} (hx : X ∈ box x) : indices X = x := by
  have h : ∃ y, X ∈ box y := ⟨x,hx⟩
  simp only [indices,h,↓reduceDIte]
  exact box_unique h.choose_spec hx

/-- Exact expectation identity for every statistic on the finite sample. -/
theorem integral_indices (h : H1Density f) (F : Sample n → ℝ) :
    Integrable (fun X => F (indices X)) (sampleLaw f n) ∧
    (∫ X, F (indices X) ∂sampleLaw f n) = ((compactLaw h).law n).expect F := by
  classical
  have := sampleLaw_prob h n
  have he : (fun X => F (indices X)) =ᵐ[sampleLaw f n]
      fun X => ∑ x : Sample n, (box x).indicator (fun _ => F x) X := by
    filter_upwards [box_ae h n] with X hx
    obtain ⟨x,hx⟩ := hx
    rw [indices_eq hx,Finset.sum_eq_single x]
    · rw [indicator_of_mem hx]
    · exact fun y _ hy => indicator_of_notMem (fun h' => hy (box_unique h' hx)) _
    · simp
  have hi (x : Sample n) (_ : x ∈ Finset.univ) :
      Integrable ((box x).indicator (fun _ => F x)) (sampleLaw f n) :=
    (integrable_const _).indicator (box_meas x)
  refine ⟨(integrable_finsetSum _ hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator (box_meas x),setIntegral_const,box_weight h,smul_eq_mul]

variable (s : ∀ n, Sample n → Scale n) (hs : ∀ n, Wins (s n))

def chosen : Cuts.Selector := fun n X => s n (indices X)

include hs in
theorem chosen_limits (h : H1Density f) :
    Tendsto (fun n => (∫ X, dim (chosen s n X) ∂sampleLaw f n) / K n) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ X, angle (chosen s n X)^2 ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨hd,ha⟩ := geometry_limits (compactLaw h) s hs
  exact ⟨hd.congr fun n => congrArg (· / K n)
    (integral_indices h (fun x => dim (s n x))).2.symm,
    ha.congr fun n => (integral_indices h (fun x => angle (s n x)^2)).2.symm⟩

include hs in
theorem few_chosen (h : H1Density f) : Cuts.Few f (chosen s) := by
  intro c hc δ hd
  apply Mostly.of_bad
  filter_upwards [(chosen_limits s hs h).1.eventually_lt_const
    (show 0 < δ*c/2 by positivity),eventually_ge_atTop 2] with n hu hn
  rw [div_lt_iff₀ (Kpos n)] at hu
  let T := (n:ℝ)^(1/3:ℝ)
  have hn0 : 0 < n := by omega
  have hT : 0 < T := by unfold T; positivity
  have hk : K n ≤ 2*T := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow,show T^3 = (n:ℝ) from root_cube n]
    norm_num
    exact cube_upper hn
  have hi : (∫ X, dim (chosen s n X) ∂sampleLaw f n) ≤ δ*c*T := by
    refine hu.le.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ δ*c by positivity)]
  have hh := markov_scale (ae_of_all _ fun X => show 0 ≤ dim (chosen s n X) by
    unfold dim; positivity) (integral_indices h (fun x => dim (s n x))).1 hi hT hc
  rw [mul_div_cancel_right₀ _ hc.ne'] at hh
  have := sampleLaw_prob h n
  exact (measureReal_mono fun X hX => (not_le.mp hX).le).trans hh

include hs in
theorem repairs_of_rounded (h : H1Density f) (hr : Cuts.Rounded f) :
    Repairs f (Cuts.mandatoryMenu (chosen s)) :=
  hr.repairs h (few_chosen s hs h)

end OracleCount.Intrinsic.Dyadic
