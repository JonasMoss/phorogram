module
public import Patterns.Field
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The renewal theorem for one pattern, with its constant

A pattern Q cuts an interval into pieces with relative lengths p₁,…,pₖ, again and again. Let a node
of length exp x contribute z x per unit of its length. Then the total contribution v x of all nodes
of an interval of length exp x, per unit of length, satisfies v x = z x + ∑ pⱼ v (x + log pⱼ).

`renewal_limit`: if z is continuous with compact support and the numbers log pⱼ generate a dense
group, then v x tends to (∫ z)/μ, where μ = -∑ pⱼ log pⱼ. The value comes from the function
∑ pⱼ ∫ v over [x + log pⱼ, x], whose derivative is z.

`nodeSum` is the sum over the nodes, level by level, and `nodeSum_limit` is its limit. -/
open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Patterns

/-- The entropy of the pattern, the mean step of the walk to the piece of a uniform point. -/
def mu (Q : Pattern) : ℝ := ∑ j, Q.p j * -log (Q.p j)

/-- The pattern as a menu. -/
abbrev one (Q : Pattern) : Unit → Pattern := fun _ => Q

/-- The logarithms of the pieces generate a dense group. -/
def DenseCut (Q : Pattern) : Prop :=
  Dense (AddSubgroup.closure (logSteps (one Q)) : Set ℝ)

variable {Q : Pattern}

theorem log_p_neg (Q : Pattern) (j : Fin Q.k) : log (Q.p j) < 0 :=
  log_neg (Q.pos j) (Q.p_lt j)

theorem mu_pos (Q : Pattern) : 0 < mu Q :=
  Finset.sum_pos (fun j _ => mul_pos (Q.pos j) (neg_pos.mpr (log_p_neg Q j)))
    ⟨⟨0,Q.kpos⟩,Finset.mem_univ _⟩

theorem mean_const (Q : Pattern) (c : ℝ) : ∑ j, Q.p j * c = c := by
  rw [← Finset.sum_mul,Q.sum,one_mul]

/-- Raise a function to the constant c to the left of X. -/
def raise (X c : ℝ) (D : ℝ → ℝ) (x : ℝ) : ℝ := if x < X then c else D x

theorem raise_renewal {X c : ℝ} {D : ℝ → ℝ} (h0 : ∀ x < X, D x ≤ c)
    (hD : ∀ x ≥ X, D x ≤ ∑ j, Q.p j * D (x+log (Q.p j))) :
    Renewal (logSteps (one Q)) (raise X c D) := by
  obtain ⟨η,_,h⟩ := exists_fine (one Q)
  refine h.renewal fun x _ => ?_
  have le (y) : D y ≤ raise X c D y := by
    unfold raise; split_ifs with hy
    · exact h0 y hy
    · exact le_rfl
  by_cases hx : x < X
  · have e (j : Fin Q.k) : raise X c D (x+log (Q.p j)) = c :=
      ite_eq_left (by linarith [log_p_neg Q j])
    change raise X c D x ≤ ∑ j, Q.p j * raise X c D (x+log (Q.p j))
    simp only [e,mean_const]
    exact (ite_eq_left hx).le
  · change raise X c D x ≤ ∑ j, Q.p j * raise X c D (x+log (Q.p j))
    rw [show raise X c D x = D x from ite_eq_right hx]
    exact (hD x (not_lt.mp hx)).trans
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le _) (Q.pos j).le)

/-- The maximum principle. -/
theorem max_principle {X c : ℝ} {D : ℝ → ℝ} (h0 : ∀ x < X, D x ≤ c)
    (hD : ∀ x ≥ X, D x ≤ ∑ j, Q.p j * D (x+log (Q.p j))) (x : ℝ) : D x ≤ c := by
  obtain ⟨W,_,hp⟩ := (raise_renewal h0 hD).persist
  by_cases hx : x < X
  · exact h0 x hx
  have := hp (X-W-1) c (fun y hy => (ite_eq_left (by linarith [hy.2])).le) x (by linarith)
  rwa [raise,ite_eq_right hx] at this

/-- The renewal equation with a source z that lives between a and X. -/
structure Source (Q : Pattern) (a X : ℝ) (z v : ℝ → ℝ) : Prop where
  zcont : Continuous z
  zleft : ∀ x ≤ a, z x = 0
  zright : ∀ x ≥ X, z x = 0
  vcont : Continuous v
  vleft : ∀ x ≤ a, v x = 0
  eq : ∀ x, v x = z x + ∑ j, Q.p j * v (x+log (Q.p j))

namespace Source
variable {a X : ℝ} {z v : ℝ → ℝ} (h : Source Q a X z v)
include h

theorem harmonic {x : ℝ} (hx : X ≤ x) : v x = ∑ j, Q.p j * v (x+log (Q.p j)) := by
  rw [h.eq x,h.zright x hx,zero_add]

theorem bounded : ∃ B, 0 ≤ B ∧ ∀ x, |v x| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := a) (b := X)).bddAbove_image h.vcont.abs.continuousOn
  refine ⟨max B 0,le_max_right _ _,max_principle (Q := Q) (X := X) (fun x hx => ?_) fun x hx => ?_⟩
  · rcases le_total x a with h1|h1
    · rw [h.vleft x h1,abs_zero]; exact le_max_right _ _
    · exact (hB (mem_image_of_mem _ ⟨h1,hx.le⟩)).trans (le_max_left _ _)
  · rw [h.harmonic hx]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [abs_mul,abs_of_pos (Q.pos j)]

theorem uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → ∀ x, |v (x+t)-v x| ≤ ε := by
  have hu := (isCompact_Icc (a := a-1) (b := X+1)).uniformContinuousOn_of_continuous
    h.vcont.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min δ 1,lt_min hδ one_pos,fun t ht htd => ?_⟩
  have h1 := htd.trans_le (min_le_left _ _)
  have h2 := htd.trans_le (min_le_right _ _)
  refine max_principle (Q := Q) (X := X) (fun x hx => ?_) fun x hx => ?_
  · rcases le_total x (a-1) with h3|h3
    · rw [h.vleft x (by linarith),h.vleft (x+t) (by linarith),sub_zero,abs_zero]; exact hε.le
    · have := hd (x+t) ⟨by linarith,by linarith⟩ x ⟨h3,by linarith⟩
        (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg ht]; exact h1)
      rw [Real.dist_eq] at this
      exact this.le
  · rw [h.harmonic hx,h.harmonic (show X ≤ x+t by linarith),← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [← mul_sub,abs_mul,abs_of_pos (Q.pos j),add_right_comm]

theorem converges (hd : DenseCut Q) : ∃ L, Tendsto v atTop (𝓝 L) := by
  obtain ⟨B,_,hB⟩ := h.bounded
  have hr := raise_renewal (Q := Q) (X := X) (c := B) (D := v)
    (fun x _ => (le_abs_self _).trans (hB x)) fun x hx => (h.harmonic hx).le
  have hev : ∀ᶠ x in atTop, raise X B v x = v x := by
    filter_upwards [eventually_ge_atTop X] with x hx using ite_eq_right (not_lt.mpr hx)
  have hu : IsBoundedUnder (· ≤ ·) atTop v :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun x => (le_abs_self _).trans (hB x))
  have hl : IsCoboundedUnder (· ≤ ·) atTop v :=
    (isBoundedUnder_of_eventually_ge (a := -B)
      (Eventually.of_forall fun x => (abs_le.mp (hB x)).1)).isCoboundedUnder_le
  refine ⟨limsup v atTop,tendsto_order.2 ⟨fun c hc => ?_,
    fun b hL => eventually_lt_of_limsup_lt hL hu⟩⟩
  by_contra hbad
  obtain ⟨d,hcd,hdL⟩ := exists_between hc
  obtain ⟨δ,hδ,hδ'⟩ := h.uniform (sub_pos.mpr hcd)
  obtain ⟨s,hs,hs0,hsd⟩ := dense_iff_exists_between.mp hd 0 δ hδ
  refine hr.no_dip (L := limsup v atTop) (c := d) (fun e he => ?_) (fun e he => ?_) hdL hs hs0 ?_
  · filter_upwards [hev,eventually_lt_of_limsup_lt he hu] with x h1 h2
    rw [h1]; exact h2.le
  · refine ((frequently_lt_of_lt_limsup hl he).and_eventually hev).mono fun x hx => ?_
    rw [hx.2]; exact hx.1
  · refine ((not_eventually.mp hbad).and_eventually (eventually_ge_atTop X)).mono fun x hx y hy => ?_
    rw [raise,ite_eq_right (not_lt.mpr (hx.2.trans hy.1))]
    have := hδ' (y-x) (sub_nonneg.mpr hy.1) (by linarith [hy.2]) x
    rw [add_sub_cancel] at this
    linarith [(abs_le.mp this).2,not_lt.mp hx.1]

/-- The integral of the source up to x is a weighted integral of v over the last step. -/
theorem conserved (x : ℝ) :
    ∑ j, Q.p j * ∫ t in log (Q.p j)..0, v (x+t) = ∫ t in a..x, z t := by
  have hi (c d : ℝ) : IntervalIntegrable v volume c d := h.vcont.intervalIntegrable _ _
  have e (x : ℝ) (j : Fin Q.k) : (∫ t in log (Q.p j)..0, v (x+t)) =
      (∫ t in a..x, v t) - ∫ t in a..(x+log (Q.p j)), v t := by
    rw [intervalIntegral.integral_comp_add_left (fun t => v t),add_zero,
      intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
  have der (x : ℝ) : HasDerivAt
      (fun x => ∑ j, Q.p j * ((∫ t in a..x, v t) - ∫ t in a..(x+log (Q.p j)), v t)) (z x) x := by
    have h1 (y : ℝ) : HasDerivAt (fun x => ∫ t in a..x, v t) (v y) y :=
      intervalIntegral.integral_hasDerivAt_right (hi _ _)
        h.vcont.stronglyMeasurable.stronglyMeasurableAtFilter h.vcont.continuousAt
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun (j : Fin Q.k) _ =>
      ((h1 x).sub ((h1 (x+log (Q.p j))).comp_add_const x (log (Q.p j)))).const_mul (Q.p j)
    convert h2 using 1
    simp only [mul_sub,Finset.sum_sub_distrib,mean_const]
    linarith [h.eq x]
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := x)
    (fun y _ => der y) (h.zcont.intervalIntegrable _ _)
  have z0 : ∑ j, Q.p j * ((∫ t in a..a, v t) - ∫ t in a..(a+log (Q.p j)), v t) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have : (∫ t in a..(a+log (Q.p j)), v t) = ∫ t in a..(a+log (Q.p j)), (0:ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_ge (by linarith [log_p_neg Q j])] at ht
        exact h.vleft t ht.2
    rw [this]; simp
  rw [z0,sub_zero] at ftc
  simp only [e]
  exact ftc.symm

theorem full_integral {x : ℝ} (hx : X ≤ x) (hax : a ≤ x) : ∫ t in a..x, z t = ∫ t, z t := by
  rw [intervalIntegral.integral_of_le hax]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  rw [mem_Ioc,not_and_or,not_lt,not_le] at ht
  exact ht.elim (h.zleft t) fun h1 => h.zright t (hx.trans h1.le)

/-- **The renewal theorem with its constant.** -/
theorem renewal_limit (hd : DenseCut Q) : Tendsto v atTop (𝓝 ((∫ t, z t)/mu Q)) := by
  obtain ⟨L,hL⟩ := h.converges hd
  obtain ⟨B,_,hB⟩ := h.bounded
  have lim (j : Fin Q.k) : Tendsto (fun x => ∫ t in log (Q.p j)..0, v (x+t)) atTop
      (𝓝 (∫ t in log (Q.p j)..0, L)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun x => (h.vcont.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun x => Eventually.of_forall fun t _ => hB _)
      intervalIntegrable_const (Eventually.of_forall fun t _ => ?_)
    exact hL.comp (tendsto_atTop_add_const_right _ t tendsto_id)
  have l1 := tendsto_finsetSum Finset.univ fun (j : Fin Q.k) _ => (lim j).const_mul (Q.p j)
  have l2 : Tendsto (fun x => ∑ j, Q.p j * ∫ t in log (Q.p j)..0, v (x+t)) atTop
      (𝓝 (∫ t, z t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop X,eventually_ge_atTop a] with x h1 h2
    rw [h.conserved,h.full_integral h1 h2]
  have e : (∫ t, z t) = L*mu Q := by
    rw [tendsto_nhds_unique l2 l1,mu,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  rwa [e,mul_div_cancel_right₀ _ (mu_pos Q).ne']

end Source

/-- Contribution of the nodes of level n, per unit of length. -/
def level (Q : Pattern) (z : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => z x
  | n+1, x => ∑ j, Q.p j * level Q z n (x+log (Q.p j))

/-- Contribution of all nodes, per unit of length. -/
def nodeSum (Q : Pattern) (z : ℝ → ℝ) (x : ℝ) : ℝ := ∑' n, level Q z n x

theorem level_cont {z : ℝ → ℝ} (hz : Continuous z) (n : ℕ) : Continuous (level Q z n) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    exact continuous_finsetSum _ fun j _ => (ih.comp (by fun_prop)).const_mul _

theorem exists_step (Q : Pattern) : ∃ u > 0, ∀ j, log (Q.p j) ≤ -u := by
  have : Nonempty (Fin Q.k) := ⟨⟨0,Q.kpos⟩⟩
  obtain ⟨b,hb⟩ := Finite.exists_max fun j => log (Q.p j)
  exact ⟨-log (Q.p b),neg_pos.mpr (log_p_neg Q b),fun j => by linarith [hb j]⟩

theorem level_zero {z : ℝ → ℝ} {a u : ℝ} (hz : ∀ x ≤ a, z x = 0) (hu : ∀ j, log (Q.p j) ≤ -u)
    (n : ℕ) : ∀ x ≤ a+n*u, level Q z n x = 0 := by
  induction n with
  | zero => intro x hx; exact hz x (by simpa using hx)
  | succ n ih =>
    intro x hx
    push_cast at hx
    exact Finset.sum_eq_zero fun j _ => by rw [ih _ (by linarith [hu j]),mul_zero]

/-- The sum over the nodes satisfies the renewal equation. -/
theorem nodeSum_source {z : ℝ → ℝ} {a X : ℝ} (hz : Continuous z) (h0 : ∀ x ≤ a, z x = 0)
    (h1 : ∀ x ≥ X, z x = 0) : Source Q a X z (nodeSum Q z) := by
  obtain ⟨u,hu,hs⟩ := exists_step Q
  have fin (N : ℕ) (x : ℝ) (hx : x ≤ a+N*u) (n : ℕ) (hn : n ∉ Finset.range N) :
      level Q z n x = 0 := by
    refine level_zero h0 hs n x (hx.trans ?_)
    have : (N:ℝ) ≤ n := by exact_mod_cast not_lt.mp (fun h => hn (Finset.mem_range.mpr h))
    nlinarith
  have get (x : ℝ) : ∃ N : ℕ, x < a+N*u := by
    obtain ⟨N,hN⟩ := exists_nat_gt ((x-a)/u)
    exact ⟨N,by linarith [(div_lt_iff₀ hu).mp hN]⟩
  have summ (x : ℝ) : Summable fun n => level Q z n x := by
    obtain ⟨N,hN⟩ := get x
    exact summable_of_ne_finset_zero (s := Finset.range N) (fin N x hN.le)
  refine ⟨hz,h0,h1,?_,fun x hx => ?_,fun x => ?_⟩
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨N,hN⟩ := get x
    have hc : Continuous fun y => ∑ n ∈ Finset.range N, level Q z n y :=
      continuous_finsetSum _ fun n _ => level_cont hz n
    refine hc.continuousAt.congr ?_
    filter_upwards [gt_mem_nhds hN] with y hy
    exact (tsum_eq_sum (fin N y hy.le)).symm
  · exact (tsum_congr fun n => level_zero h0 hs n x
      (hx.trans (le_add_of_nonneg_right (by positivity)))).trans tsum_zero
  · unfold nodeSum
    rw [(summ x).tsum_eq_zero_add]
    simp only [level]
    rw [Summable.tsum_finsetSum fun j _ => (summ _).mul_left _]
    simp only [tsum_mul_left]

/-- **The node count.** Per unit of length the nodes of a long interval contribute (∫ z)/μ. -/
theorem nodeSum_limit (hd : DenseCut Q) {z : ℝ → ℝ} {a X : ℝ} (hz : Continuous z)
    (h0 : ∀ x ≤ a, z x = 0) (h1 : ∀ x ≥ X, z x = 0) :
    Tendsto (nodeSum Q z) atTop (𝓝 ((∫ t, z t)/mu Q)) :=
  (nodeSum_source hz h0 h1).renewal_limit hd

end OracleCount.OneCut
