module
public import OneCut.Attain
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The cost of the best fixed tree on a long interval

Without information the best tree cuts every node longer than t⋆ and no shorter node. Its mean cost
per unit of length obeys the renewal equation above t⋆, and below t⋆ it is the cost of a leaf. So
`fixed_limit`: it tends to `fixedRate Q`, which is 3(k-1)/(2 μ t⋆). -/
open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Patterns

variable {Q : Pattern}

/-- Mean cost of the best fixed tree on a long interval, per unit of length. -/
def fixedRate (Q : Pattern) : ℝ := 3*dof Q/(2*mu Q*tie Q)

/-- Mean cost of a leaf of length exp x, per unit of length. -/
def leafCost (x : ℝ) : ℝ := exp (2*x)/12+exp (-x)

theorem bias_tie (Q : Pattern) : bias Q (logTie Q) = dof Q := by
  rw [bias,bias_eq]; simp

theorem level_count (hu : 0 < u) (Q : Pattern) (x : ℝ) :
    ∃ N : ℕ, bias Q (x-N*u) ≤ dof Q := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((x-logTie Q)/u)
  have := (div_le_iff₀ hu).mp hN
  exact ⟨N,(bias_mono Q (by linarith)).trans_eq (bias_tie Q)⟩

theorem fixedCost_low {x : ℝ} (hx : bias Q x ≤ dof Q) : fixedCost Q x = leafCost x := by
  obtain ⟨u,_,hs⟩ := exists_step Q
  rw [fixedCost_eq hs 0 (by simpa using hx),fixed,leafCost]
  have : exp (-x)*exp (3*x) = exp (2*x) := by rw [← exp_add]; ring_nf
  linear_combination this/12

theorem fixedCost_renewal {x : ℝ} (hx : dof Q ≤ bias Q x) :
    fixedCost Q x = ∑ j, Q.p j*fixedCost Q (x+log (Q.p j)) := by
  obtain ⟨u,hu,hs⟩ := exists_step Q
  obtain ⟨N,hN⟩ := level_count hu Q x
  have hN' : bias Q (x-(N+1 : ℕ)*u) ≤ dof Q :=
    (bias_mono Q (by push_cast; linarith)).trans hN
  have hc (j : Fin Q.k) : bias Q (x+log (Q.p j)-N*u) ≤ dof Q :=
    (bias_mono Q (by linarith [log_p_neg Q j])).trans hN
  have e (j : Fin Q.k) : Q.p j*exp (-(x+log (Q.p j))) = exp (-x) := by
    rw [neg_add,exp_add,exp_neg (log _),exp_log (Q.pos j)]
    field_simp [(Q.pos j).ne']
  rw [fixedCost_eq hs (N+1) hN',fixed,min_eq_left hx]
  simp only [fun j => fixedCost_eq hs N (hc j),← mul_assoc,e]
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have hk : (dof Q:ℝ)+1 = Q.k := by
    have := Q.two
    unfold dof; push_cast [Nat.cast_sub (show 1 ≤ Q.k by omega)]; ring
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [← hk]; ring

theorem fixed_cont (N : ℕ) : Continuous (fixed Q N) := by
  induction N with
  | zero => exact (by fun_prop : Continuous fun x : ℝ => exp (3*x)/12)
  | succ N ih =>
    have hb : Continuous (bias Q) := by unfold bias; fun_prop
    exact (continuous_const.min hb).add
      (continuous_finsetSum _ fun j _ => ih.comp (by fun_prop))

theorem fixedCost_cont (Q : Pattern) : Continuous (fixedCost Q) := by
  obtain ⟨u,hu,hs⟩ := exists_step Q
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨N,hN⟩ := level_count hu Q (x+1)
  have hc : Continuous fun y => exp (-y)*(fixed Q N y+1) := by
    have := fixed_cont (Q := Q) N
    fun_prop
  refine hc.continuousAt.congr ?_
  filter_upwards [gt_mem_nhds (lt_add_one x)] with y hy
  exact (fixedCost_eq hs N ((bias_mono Q (by linarith)).trans hN)).symm

theorem leaf_integral (s : ℝ) {p : ℝ} (hp : 0 < p) :
    ∫ t in log p..0, leafCost (s+t) = exp (2*s)*(1-p^2)/24+exp (-s)*(1/p-1) := by
  have d (t : ℝ) : HasDerivAt (fun t => exp (2*(s+t))/24-exp (-(s+t))) (leafCost (s+t)) t := by
    have h1 : HasDerivAt (fun t => s+t) 1 t := (hasDerivAt_id t).const_add s
    have h2 := ((h1.const_mul 2).exp.div_const 24).sub h1.neg.exp
    convert h2 using 1
    change _ = _-exp (-(s+t))*(-1)
    rw [leafCost]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (Continuous.intervalIntegrable (by unfold leafCost; fun_prop) _ _)]
  have e1 : exp (2*(s+log p)) = exp (2*s)*p^2 := by
    rw [mul_add,exp_add,two_mul (log p),exp_add,exp_log hp]; ring
  have e2 : exp (-(s+log p)) = exp (-s)/p := by
    rw [neg_add,exp_add,exp_neg (log p),exp_log hp]; ring
  rw [e1,e2,add_zero]; ring

/-- **The best fixed tree on a long interval.** -/
theorem fixed_limit (hd : DenseCut Q) : Tendsto (fixedCost Q) atTop (𝓝 (fixedRate Q)) := by
  have : Nonempty (Fin Q.k) := ⟨⟨0,Q.kpos⟩⟩
  obtain ⟨b,hb⟩ := Finite.exists_min fun j => log (Q.p j)
  set D := log (Q.p b)
  have hD : D < 0 := log_p_neg Q b
  set s := logTie Q
  let χ := fun x : ℝ => max 0 (min 1 (x-(s+D)+1))
  have χ1 {x : ℝ} (h : s+D ≤ x) : χ x = 1 := by
    simp only [χ]; rw [min_eq_left (by linarith)]; simp
  have χ0 {x : ℝ} (h : x ≤ s+D-1) : χ x = 0 := by
    simp only [χ]; exact max_eq_left ((min_le_right _ _).trans (by linarith))
  let v := fun x => fixedCost Q x*χ x
  let z := fun x => v x-∑ j, Q.p j*v (x+log (Q.p j))
  have vc : Continuous v := (fixedCost_cont Q).mul (by fun_prop)
  have zc : Continuous z := vc.sub
    (continuous_finsetSum _ fun j _ => continuous_const.mul (vc.comp (by fun_prop)))
  have v0 {x : ℝ} (h : x ≤ s+D-1) : v x = 0 := by simp only [v,χ0 h,mul_zero]
  have hs : Source Q (s+D-1) s z v := by
    refine ⟨zc,fun x hx => ?_,fun x hx => ?_,vc,fun x hx => v0 hx,fun x => by simp only [z]; ring⟩
    · simp only [z]
      rw [v0 hx,Finset.sum_eq_zero fun j _ => by
        rw [v0 (by linarith [log_p_neg Q j]),mul_zero],sub_zero]
    · simp only [z,v]
      rw [χ1 (by linarith),mul_one,
        fixedCost_renewal ((bias_tie Q).symm.trans_le (bias_mono Q hx)),sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [χ1 (by linarith [hb j]),mul_one]
  have total : ∫ t, z t = 3*dof Q/(2*tie Q) := by
    rw [← hs.full_integral le_rfl (by linarith),← hs.conserved s]
    have e (j : Fin Q.k) : ∫ t in log (Q.p j)..0, v (s+t) =
        exp (2*s)*(1-Q.p j^2)/24+exp (-s)*(1/Q.p j-1) := by
      rw [← leaf_integral s (Q.pos j)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (log_p_neg Q j).le] at ht
      simp only [v]
      rw [χ1 (by linarith [hb j,ht.1]),mul_one,
        fixedCost_low ((bias_mono Q (by linarith [ht.2])).trans_eq (bias_tie Q))]
    simp only [e]
    have e1 (j : Fin Q.k) : Q.p j*(exp (2*s)*(1-Q.p j^2)/24+exp (-s)*(1/Q.p j-1)) =
        exp (2*s)/24*(Q.p j-Q.p j^3)+exp (-s)*(1-Q.p j) := by
      field_simp [(Q.pos j).ne']
    simp only [e1]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib,
      Finset.sum_sub_distrib,Q.sum]
    have hk : ∑ _j : Fin Q.k, (1:ℝ) = dof Q+1 := by
      have := Q.two
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      unfold dof; push_cast [Nat.cast_sub (show 1 ≤ Q.k by omega)]; ring
    have h3 := bias_tie Q
    rw [bias,beta] at h3
    have h4 : exp (3*logTie Q) = exp (2*s)*exp s := by
      rw [← exp_add]; exact congrArg exp (by simp only [s]; ring)
    have h5 : exp (-s)*exp s = 1 := by rw [← exp_add]; simp
    rw [hk,tie_eq,eq_div_iff (by positivity)]
    rw [h4] at h3
    change _*(2*exp s) = _
    linear_combination h3+2*(dof Q:ℝ)*h5
  have lim := hs.renewal_limit hd
  have e : (∫ t, z t)/mu Q = fixedRate Q := by
    rw [total,fixedRate,div_div]; exact congrArg _ (by ring)
  rw [e] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop (s+D)] with x hx
  simp only [v,χ1 hx,mul_one]

theorem fixedRate_pos (Q : Pattern) : 0 < fixedRate Q := by
  have h1 : (0:ℝ) < dof Q := Nat.cast_pos.mpr (dof_pos Q)
  have h2 := mu_pos Q
  have h3 : 0 < tie Q := by rw [tie_eq]; positivity
  unfold fixedRate; positivity

end OracleCount.OneCut
