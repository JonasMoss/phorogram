module

public import IntrinsicBudget
public import Intrinsic.Blocks
import Mathlib.Tactic

open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Dyadic
open GeneralPilot Layout

variable {N S n : ℕ}

def tile (N j : ℕ) := Ico (cut N j) (cut N (j+1))

def line (N : ℕ) (A B : ℕ → ℝ) (x : ℝ) :=
  ∑ j ∈ Finset.range N, (tile N j).indicator (fun t => A j + B j*t) x

theorem on_tile (hN : 0 < N) (A B : ℕ → ℝ) {j : ℕ} (hj : j < N)
    {x : ℝ} (hx : x ∈ tile N j) : line N A B x = A j + B j*x := by
  unfold line
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj), indicator_of_mem hx]
  intro i _ hi
  apply indicator_of_notMem
  intro he
  rcases lt_or_gt_of_ne hi with h | h
  · exact he.2.not_ge ((cut_inc hN).monotone h |>.trans hx.1)
  · exact hx.2.not_ge ((cut_inc hN).monotone h |>.trans he.1)

theorem line_mem (N : ℕ) (A B : ℕ → ℝ) : MemLp (line N A B) 2 unitVol := by
  apply memLp_finsetSum
  intro j _
  refine MemLp.indicator (s := tile N j) measurableSet_Ico.nullMeasurableSet ?_
  have hc : Continuous (fun t : ℝ => A j + B j*t) := by fun_prop
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc 0 1))
  refine MemLp.of_bound hc.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hM x (Ioc_subset_Icc_self hx)

def lin (N : ℕ) (A B : ℕ → ℝ) : Space := (line_mem N A B).toLp _

def pad (a : Fin N → ℝ) (j : ℕ) := if h : j < N then a ⟨j,h⟩ else 0

def synthesis (N : ℕ) (d : ℝ) : ((Fin N → ℝ) × (Fin N → ℝ)) →ₗ[ℝ] Space where
  toFun c := lin N (pad c.1) (fun j => d * pad c.2 j)
  map_add' a b := by
    unfold lin
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    apply Filter.EventuallyEq.of_eq
    funext x
    simp only [Pi.add_apply,line,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hx : x ∈ tile N j
    · simp [hx,pad,Finset.mem_range.mp hj]; ring
    · simp [hx]
  map_smul' c a := by
    unfold lin
    simp only [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    apply Filter.EventuallyEq.of_eq
    funext x
    simp only [Pi.smul_apply,line,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hx : x ∈ tile N j
    · simp [hx,pad,Finset.mem_range.mp hj]; ring
    · simp [hx]

def trends (N : ℕ) (d : ℝ) := (synthesis N d).range

instance (N : ℕ) (d : ℝ) : (trends N d).HasOrthogonalProjection := by
  let : FiniteDimensional ℝ (trends N d) := Module.Finite.range (synthesis N d)
  let := FiniteDimensional.completeSpace ℝ (trends N d)
  infer_instance

theorem in_trends (N : ℕ) (d : ℝ) (A B : ℕ → ℝ) :
    lin N A (fun j => d * B j) ∈ trends N d := by
  refine ⟨(fun j => A j,fun j => B j),?_⟩
  change lin _ _ _ = _
  apply MemLp.toLp_congr
  apply Filter.EventuallyEq.of_eq
  funext x
  exact Finset.sum_congr rfl fun j hj => by simp [pad,Finset.mem_range.mp hj]

theorem best {P : Submodule ℝ Space} [P.HasOrthogonalProjection] {y : Space}
    (hy : y ∈ P) (u : Space) : ‖Pᗮ.starProjection u‖ ≤ ‖u-y‖ := by
  have hz : Pᗮ.starProjection y = 0 := by
    rw [Submodule.starProjection_orthogonal_val, P.starProjection_eq_self_iff.mpr hy,sub_self]
  simpa [map_sub,hz] using Pᗮ.norm_starProjection_apply_le (u-y)

theorem tiles_int (hN : 0 < N) {F : ℝ → ℝ} (hf : Integrable F unitVol)
    (g : ℕ → ℝ → ℝ) (he : ∀ j < N, EqOn F (g j) (tile N j)) :
    (∫ x in (0:ℝ)..1, F x) =
      ∑ j ∈ Finset.range N, ∫ x in cut N j..cut N (j+1), g j x := by
  have hi (j : ℕ) (hj : j < N) : IntervalIntegrable F volume (cut N j) (cut N (j+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (cut_inc hN (Nat.lt_succ_self j)).le]
    apply IntegrableOn.mono_set (show IntegrableOn F (Ioc (0:ℝ) 1) volume from hf)
    exact Ioc_subset_Ioc (by unfold cut; positivity)
      (((cut_inc hN).monotone hj).trans_eq (cut_last hN))
  have h0 : cut N 0 = 0 := by simp [cut]
  have hh := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [h0,cut_last hN] at hh
  rw [← hh]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hl := (cut_inc hN (Nat.lt_succ_self j)).le
  rw [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl,
    ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico (he j (Finset.mem_range.mp hj))

theorem sq_int {u v : ℝ → ℝ} (hu : MemLp u 2 unitVol) (hv : MemLp v 2 unitVol) :
    Integrable (fun x => (u x-v x)^2) unitVol := (hu.sub hv).integrable_sq

theorem edge_cut (i : Scale n) (j : ℕ) : (layout i).edge j = cut (2^i.val) j := by
  have he := (layout i).last
  unfold edge at *
  unfold cut
  congr 1
  apply (eq_div_iff (by positivity : ((2^i.val:ℕ):ℝ) ≠ 0)).mpr
  rw [mul_comm]
  exact he

theorem bias {f : ℝ → ℝ} (h : H1Density f) (i : Scale n) (A B : ℕ → ℝ) :
    ‖(trends (2^i.val) 1)ᗮ.starProjection ((h1_memLp h).toLp f)‖ ≤
      √((layout i).lineLoss (ext f) A B) := by
  have hm := in_trends (2^i.val) 1 A B
  simp only [one_mul] at hm
  refine (best hm _).trans ?_
  unfold lin
  rw [← sqrt_sqDist]
  apply Real.sqrt_le_sqrt
  apply le_of_eq
  unfold Layout.lineLoss sqDist
  simp only [edge_cut]
  have hp : 0 < 2^i.val := by positivity
  apply tiles_int hp (sq_int (h1_memLp h) (line_mem _ _ _))
  intro j hj x hx
  have hx' := cut_inside hp ⟨j,hj⟩ (Ico_subset_Icc_self hx)
  simp only [on_tile hp A B hj hx,ext_eq hx']

theorem norm_int {u : ℝ → ℝ} (hu : MemLp u 2 unitVol) :
    ‖hu.toLp u‖^2 = ∫ x in (0:ℝ)..1, (u x)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  simp [hx,sq]

theorem line_norm (hN : 0 < N) (A B : ℕ → ℝ) :
    ‖lin N A B‖^2 =
      ∑ j ∈ Finset.range N, ∫ x in cut N j..cut N (j+1), (A j+B j*x)^2 := by
  rw [lin,norm_int]
  apply tiles_int hN (line_mem N A B).integrable_sq
  intro j hj x hx
  simp only [on_tile hN A B hj hx]

theorem chunks (N S : ℕ) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.range (N*S), F j =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range S, F (i*S+j) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

theorem cut_sub (hN : 0 < N) (hS : 0 < S) (i j : ℕ) :
    cut (N*S) (i*S+j) = cut N i + j * ((cut N (i+1)-cut N i)/S) := by
  unfold cut
  push_cast
  field_simp
  ring

theorem cut_mul (hN : 0 < N) (hS : 0 < S) (i : ℕ) :
    cut (N*S) (i*S) = cut N i := by simpa using cut_sub hN hS i 0

theorem approx (hN : 0 < N) (hS : 0 < S) :
    Resolves (trends N 1) (trends (N*S) 0) (1/(S:ℝ)) := by
  rintro _ ⟨⟨A',B'⟩,rfl⟩
  let A := pad A'
  let B := pad B'
  change ‖(trends (N*S) 0)ᗮ.starProjection (lin N A (fun j => 1 * B j))‖ ≤ _ * ‖lin N A (fun j => 1 * B j)‖
  simp only [one_mul]
  let e (i j : ℕ) := cut N i + j * ((cut N (i+1)-cut N i)/S)
  let avg (i j : ℕ) := (∫ x in e i j..e i (j+1), A i+B i*x)/(e i (j+1)-e i j)
  let C := fun a : ℕ => avg (a/S) (a%S)
  have hm := in_trends (N*S) 0 C 0
  simp only [zero_mul] at hm
  refine (best hm _).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,line_norm hN,Finset.mul_sum]
  unfold lin
  rw [← sqrt_sqDist,Real.sq_sqrt (by
    unfold sqDist
    exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _)]
  have hp := Nat.mul_pos hN hS
  unfold sqDist
  rw [tiles_int hp (sq_int (line_mem N A B) (line_mem (N*S) C (fun _ => 0)))
    (fun j x => (A (j/S)+B (j/S)*x-C j)^2) ?_,chunks]
  · refine Finset.sum_le_sum fun i _ => ?_
    have ha := affine_subdivision hS (cut_inc hN (Nat.lt_succ_self i)) (A i) (B i)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) ha
    have hj' := Finset.mem_range.mp hj
    have hd : (i*S+j)/S = i := by rw [Nat.mul_comm,Nat.mul_add_div hS,Nat.div_eq_of_lt hj',add_zero]
    have hr : (i*S+j)%S = j := by rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hj']
    simp only [C,hd,hr,Nat.add_assoc,cut_sub hN hS]
    rfl
  · intro j hj x hx
    have hi := (Nat.div_lt_iff_lt_mul hS).mpr hj
    have hx' : x ∈ tile N (j/S) := by
      unfold tile
      rw [← cut_mul hN hS,← cut_mul hN hS (j/S+1)]
      exact ⟨le_trans ((cut_inc hp).monotone (Nat.div_mul_le_self j S)) hx.1,
        hx.2.trans_le ((cut_inc hp).monotone ((Nat.div_lt_iff_lt_mul hS).mp (Nat.lt_succ_self _)))⟩
    simp only [on_tile hN A B hi hx',on_tile hp C _ hj hx,zero_mul,add_zero]

end OracleCount.Intrinsic.Dyadic
