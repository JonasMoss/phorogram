module

public import IntrinsicBudget.Trends
import SharpRisk.BlockLimit
import Mathlib.Tactic

open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Dyadic
open GeneralPilot Layout

variable {n N D H : ℕ} {f : ℝ → ℝ} {P : Bins}

/-- A mandatory cell is a union of complete fitted bins. The identity holds
even when observations coincide with endpoints or lie outside the unit interval. -/
theorem pinned_mass (X : Samples n) (hp : FreePartition P) {l r : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r)
    (pins : ∀ e ∈ P, (¬ (e.1 < l ∧ l < e.2)) ∧ (¬ (e.1 < r ∧ r < e.2))) :
    (∫ x in l..r, histogram X P x) = sampleMass X l r := by
  let F := P.filter fun e => e.1 ∈ Ico l r
  have sub : F ⊆ P := Finset.filter_subset _ _
  have hu : (⋃ e ∈ F, Ico e.1 e.2) = Ico l r := by
    apply Subset.antisymm
    · refine iUnion₂_subset fun e he => ?_
      obtain ⟨he',h1,h2⟩ := Finset.mem_filter.mp he
      exact Ico_subset_Ico h1 (le_of_not_gt fun h => (pins e he').2 ⟨h2,h⟩)
    · intro x hx
      obtain ⟨e,he,hx'⟩ := hp.covers x (Ico_subset_Ico hl hr hx)
      refine mem_iUnion₂.mpr ⟨e,Finset.mem_filter.mpr ⟨he,?_,hx'.1.trans_lt hx.2⟩,hx'⟩
      exact le_of_not_gt fun h => (pins e he).1 ⟨h,hx.1.trans_lt hx'.2⟩
  have hd : (↑F : Set (ℝ × ℝ)).PairwiseDisjoint (fun e => Ico e.1 e.2) :=
    fun _ he _ hg => hp.disjoint (sub he) (sub hg)
  have heq (e) (he : e ∈ F) : EqOn (histogram X P)
      (fun _ => sampleHeight X e.1 e.2) (Ico e.1 e.2) :=
    fun _ hx => hp.histogram_eq X (sub he) hx
  have hi (e) (he : e ∈ F) : IntegrableOn (histogram X P) (Ico e.1 e.2) volume := by
    rw [integrableOn_congr_fun (heq e he) measurableSet_Ico,
      integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact continuous_const.intervalIntegrable _ _ |>.1
  rw [intervalIntegral.integral_of_le hlr.le,← integral_Ico_eq_integral_Ioc,← hu,
    integral_biUnion_finset F (fun _ _ => measurableSet_Ico) hd hi]
  trans ∑ e ∈ F, sampleMass X e.1 e.2
  · refine Finset.sum_congr rfl fun e he => ?_
    have h := (hp.proper e (sub he)).2.1
    rw [setIntegral_congr_fun measurableSet_Ico (heq e he),integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h.le,intervalIntegral.integral_const,smul_eq_mul,
      sampleHeight,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]
  · unfold sampleMass
    rw [← Finset.sum_div,Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hx
    · obtain ⟨e,he,hx'⟩ := mem_iUnion₂.mp (hu.symm ▸ (show X i ∈ Ico l r from hx) :
        X i ∈ ⋃ e ∈ F, Ico e.1 e.2)
      rw [Finset.sum_eq_single_of_mem e he,ite_eq_left (mem_Ico.mp hx')]
      intro g hg hne
      exact ite_eq_right fun h => disjoint_left.mp (hd hg he hne) h hx'
    · exact Finset.sum_eq_zero fun e he => ite_eq_right fun h =>
        hx (show X i ∈ Ico l r by rw [← hu]; exact mem_iUnion₂.mpr ⟨e,he,h⟩)

theorem dyadic_mass (X : Samples n) (hp : FreePartition P) {k : ℕ}
    (hc : Cuts.Pinned (Cuts.points k) P) (j : ℕ) (hj : j < 2^k) :
    (∫ x in cut (2^k) j..cut (2^k) (j+1), histogram X P x) =
      sampleMass X (cut (2^k) j) (cut (2^k) (j+1)) := by
  have hN : 0 < 2^k := by positivity
  have hm (a : ℕ) (ha : a < 2^k) : cut (2^k) a ∈ Cuts.points k :=
    Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr ha,by simp [cut,div_eq_mul_inv]⟩
  apply pinned_mass X hp (by unfold cut; positivity)
    (((cut_inc hN).monotone hj).trans_eq (cut_last hN)) (cut_inc hN (Nat.lt_succ_self _))
  intro e he
  refine ⟨hc _ (hm _ hj) e he,?_⟩
  rcases eq_or_lt_of_le (show j+1 ≤ 2^k from hj) with heq | hlt
  · change j.succ = 2^k at heq
    rw [heq,cut_last hN]
    exact fun h => h.2.not_ge (hp.proper e he).2.2
  exact hc _ (hm _ hlt) e he

def delta (f : ℝ → ℝ) (X : Samples n) (D j : ℕ) :=
  massErr (ext f) X (cut D j) (cut D (j+1))

theorem step_inner (h : H1Density f) (X : Samples n) (hp : FreePartition P) {k : ℕ}
    (hc : Cuts.Pinned (Cuts.points k) P) (C : ℕ → ℝ) :
    ⟪vector X P - (h1_memLp h).toLp f,lin (2^k) C 0⟫ =
      ∑ j ∈ Finset.range (2^k), C j * delta f X (2^k) j := by
  let F := fun x => line (2^k) C 0 x * (histogram X P x - f x)
  have hi : Integrable F unitVol :=
    (line_mem _ C 0).integrable_mul ((histogram_memLp X P).sub (h1_memLp h))
  have hN : 0 < 2^k := by positivity
  rw [vector,lin,← MemLp.toLp_sub,L2.inner_def]
  trans ∫ x in (0:ℝ)..1, F x
  · rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [((histogram_memLp X P).sub (h1_memLp h)).coeFn_toLp,
      (line_mem (2^k) C 0).coeFn_toLp] with x hx hy
    simp [hx,hy,F]
  rw [tiles_int hN hi (fun j x => C j * (histogram X P x - ext f x)) ?_]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hs := cut_inside hN ⟨j,hj'⟩
    have hl := (cut_inc hN (Nat.lt_succ_self j)).le
    have hh : IntervalIntegrable (histogram X P) volume (cut (2^k) j) (cut (2^k) (j+1)) :=
      (hp.histogram_integrable X).mono_set (by
        rw [uIcc_of_le hl,uIcc_of_le zero_le_one]; exact hs)
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hh
      (h.dens.cont.intervalIntegrable _ _),dyadic_mass X hp hc j hj',delta,massErr,
      prim_sub h.dens.cont]
  intro j hj x hx
  have hx' := cut_inside hN ⟨j,hj⟩ (Ico_subset_Icc_self hx)
  simp [F,on_tile hN C 0 hj hx,ext_eq hx']

theorem step_bound (h : H1Density f) (X : Samples n) (hp : FreePartition P) {k : ℕ}
    (hc : Cuts.Pinned (Cuts.points k) P) :
    ‖(trends (2^k) 0).starProjection (vector X P - (h1_memLp h).toLp f)‖^2 ≤
      ((2^k:ℕ):ℝ) * ∑ j ∈ Finset.range (2^k), (delta f X (2^k) j)^2 := by
  let Q := trends (2^k) 0
  let x := vector X P - (h1_memLp h).toLp f
  let y := Q.starProjection x
  have hy : y ∈ Q := Q.starProjection_apply_mem x
  have hz := Q.starProjection_inner_eq_zero x y hy
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hz
  have he : ⟪x,y⟫ = ‖y‖^2 := sub_eq_zero.mp hz
  change ‖y‖^2 ≤ _
  obtain ⟨⟨a,b⟩,ha⟩ := hy
  change lin _ (pad a) (fun j => 0 * pad b j) = y at ha
  simp only [zero_mul] at ha
  rw [← ha] at he ⊢
  rw [show (fun _ : ℕ => (0:ℝ)) = 0 from rfl,step_inner h X hp hc] at he
  have hN : 0 < 2^k := by positivity
  have hn : ∑ j ∈ Finset.range (2^k), pad a j ^ 2 =
      ‖lin (2^k) (pad a) 0‖^2 * ((2^k:ℕ):ℝ) := by
    rw [line_norm hN,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.zero_apply,zero_mul,add_zero,intervalIntegral.integral_const,smul_eq_mul,cut]
    push_cast
    field_simp
    ring
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2^k)) (pad a) (delta f X (2^k))
  rw [he,hn,mul_assoc,pow_two] at hs
  rcases (sq_nonneg ‖lin (2^k) (pad a) 0‖).eq_or_lt with h0|hpos
  · change ‖lin _ _ 0‖^2 ≤ _
    rw [← h0]
    positivity
  exact le_of_mul_le_mul_left hs hpos

theorem group_delta (X : Samples n) (f : ℝ → ℝ) (hd : 0 < D) (hh : 0 < H)
    (hw : D*H = N) {b : ℕ} (hb : b < D) :
    (∑ a ∈ Finset.range N, if a/H = b then delta f X N a else 0) = delta f X D b := by
  subst N
  rw [chunks,Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr hb)]
  · have he := SharpRisk.massErr_sum (ext f) X (cut_inc (Nat.mul_pos hd hh)).monotone
      (show b*H < (b+1)*H by rw [Nat.succ_mul]; omega)
    rw [cut_mul hd hh,cut_mul hd hh,Finset.sum_Ico_eq_sum_range,Nat.succ_mul,
      Nat.add_sub_cancel_left] at he
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) he
    have h : (b*H+j)/H = b := by
      rw [Nat.mul_comm,Nat.mul_add_div hh,Nat.div_eq_of_lt (Finset.mem_range.mp hj),add_zero]
    rw [ite_eq_left h]
    rfl
  intro i _ hne
  refine Finset.sum_eq_zero fun j hj => ?_
  have h : (i*H+j)/H = i := by
    rw [Nat.mul_comm,Nat.mul_add_div hh,Nat.div_eq_of_lt (Finset.mem_range.mp hj),add_zero]
  rw [h,ite_eq_right hne]

def centered (h : H1Density f) (X : Samples n) (i : Scale n) (b : ℕ) :=
  let Z := fun a => if (label (pin i) a).val = b then (1:ℝ) else 0
  (∑ a, counts X a * Z a) - n * ((compactLaw h).law n).avg Z

theorem centered_eq (h : H1Density f) (X : Samples n) (i : Scale n)
    (b : ℕ) (hb : b < 2^depth i) :
    centered h X i b = n * delta f X (2^depth i) b := by
  let H := 2^(level n + extra n - depth i)
  have hw : 2^depth i * H = cells n := label_width (pin i)
  rw [← group_delta X f (by positivity) (show 0 < H by unfold H; positivity) hw hb,
    ← Fin.sum_univ_eq_sum_range (fun a => if a/H = b then delta f X (cells n) a else 0)]
  simp only [centered,CellLaw.avg,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : ((compactLaw h).law n).p a =
      ∫ x in cut (cells n) a.val..cut (cells n) (a.val+1), ext f x := rfl
  rw [he,counts,delta,massErr,prim_sub h.dens.cont]
  change _ * (if a.val/H = b then (1:ℝ) else 0) - _ * (_ *
    (if a.val/H = b then (1:ℝ) else 0)) = _
  split_ifs <;> ring

theorem fluctuation_bound (h : H1Density f) (hn : 0 < n) (X : Samples n) :
    let D : ℕ := 2^depth (rule n X)
    (D:ℝ) * ∑ j ∈ Finset.range D, (delta f X D j)^2 ≤ (fluctuation h (counts X))^2 := by
  let i := rule n X
  let D : ℕ := 2^depth i
  have hd : D ≤ cells n := by
    rw [← label_width (pin i)]
    exact Nat.le_mul_of_pos_right D (by positivity)
  have he : fluctuation h (counts X) =
      √((D:ℝ)/(n:ℝ)^2 * ∑ b ∈ Finset.range (cells n), (centered h X i b)^2) := by
    rw [← Fin.sum_univ_eq_sum_range (fun b => (centered h X i b)^2)]
    simp only [fluctuation,centered,CellLaw.cell,Fin.ext_iff,D,dim,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  rw [he,Real.sq_sqrt (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hd) (fun _ _ _ => sq_nonneg (centered h X i _))) (by positivity))
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [centered_eq h X i j (Finset.mem_range.mp hj),mul_pow]
  change (D:ℝ) * delta f X D j ^ 2 ≤ (D:ℝ) / (n:ℝ)^2 * ((n:ℝ)^2 * delta f X D j ^ 2)
  field_simp
  exact le_rfl

end OracleCount.Intrinsic.Dyadic
