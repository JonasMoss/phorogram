module

public import PseudoRegular.StageC
public import Budget.PriceBlock
import Mathlib.Tactic

/-! The run-priced optimum on a sample block. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {N m n T k J : ℕ} {f g : ℝ → ℝ} {t x : ℝ}

def blockU (t : ℝ) (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (N m J : ℕ) : ℝ :=
  SharpRisk.opt (fun i j => runEdge (blockCost f X N m J) i j + t) m

theorem runEdge_lift {α : Type*} {c : α → ℕ → ℕ → ℝ} {i j : ℕ} (h : i < j)
    (P : (α → ℝ) → Prop) (hinf : ∀ u v, P u → P v → P (fun x => min (u x) (v x)))
    (hf : ∀ w q : ℕ, 0 < w → 0 < q → i+q*w = j → P (fun x => stretch (c x) i w q)) :
    P (fun x => runEdge (c x) i j) := by
  simp only [runEdge,dite_eq_left h]
  suffices ∀ S : Finset (ℕ × ℕ), ∀ hs : S.Nonempty, S ⊆ strides i j →
      P (fun x => S.inf' hs (fun p => stretch (c x) i p.1 p.2)) from
    this _ (strides_nonempty h) (Finset.Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S _ ih =>
    intro hs hsub
    obtain ⟨hw,hq,he⟩ := mem_strides.mp (hsub (Finset.mem_insert_self p S))
    by_cases hh : S.Nonempty
    · simp only [Finset.inf'_insert hh]
      exact hinf _ _ (hf _ _ hw hq he) (ih hh (Finset.insert_subset_iff.mp hsub).2)
    · have hS := Finset.not_nonempty_iff_eq_empty.mp hh
      subst S
      exact hf _ _ hw hq he

theorem edge_nonneg {c : ℕ → ℕ → ℝ} (hc : ∀ i j, i < j → 0 ≤ c i j)
    {i j : ℕ} (h : i < j) : 0 ≤ runEdge c i j := by
  obtain ⟨w,q,hw,_,_,he⟩ := runEdge_eq c h
  rw [he,stretch]
  refine Finset.sum_nonneg fun k _ => hc _ _ ?_
  rw [Nat.succ_mul]
  omega

theorem blockU_nonneg (ht : 0 ≤ t) (f : ℝ → ℝ) (X : Fin n → ℝ) (N m J : ℕ) :
    0 ≤ blockU t f X N m J :=
  opt_nonneg (fun _ _ h => add_nonneg (edge_nonneg (fun _ _ h' => blockCost_nonneg f X N m J h'.le) h) ht) m

theorem measurable_blockU (t : ℝ) (hf : Continuous f) (n : ℕ) (hN : 0 < N) (hm : 0 < m) (J : ℕ) :
    Measurable fun X : Fin n → ℝ => blockU t f X N m J := by
  refine measurable_opt_of fun i j hij _ => Measurable.add_const ?_ t
  refine runEdge_lift (c := fun X => blockCost f X N m J) hij Measurable (fun _ _ => Measurable.inf) ?_
  intro w q hw _ _
  unfold stretch
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  have h : i+k*w < i+(k+1)*w := by rw [Nat.succ_mul]; omega
  simp only [blockCost, binLossOf_bias hf _ (node_strict hN hm J h)]
  exact (((((measurable_massErr_left f n _ _).pow_const 2).div_const _).const_add _).const_mul
    _)

/-- One bin on the block. -/
theorem blockU_le (t : ℝ) (X : Fin n → ℝ) (N J : ℕ) (hm : 0 < m) :
    blockU t f X N m J ≤ blockOpt f X N 1 J + t := by
  have h1 : blockOpt f X N 1 J = blockCost f X N 1 J 0 1 := by
    obtain ⟨i, hi, he⟩ := opt_eq (blockCost f X N 1 J) one_pos
    obtain rfl : i = 0 := by omega
    rw [blockOpt, he, opt_zero, zero_add]
  have h := (opt_le_one (fun i j => runEdge (blockCost f X N m J) i j + t) hm).trans
    (add_le_add (runEdge_single _ hm) le_rfl)
  refine h.trans_eq ?_
  rw [h1]
  simp only [blockCost, node_first, node_end N J hm, node_end N J one_pos]

theorem integrable_blockU (ht : 0 ≤ t) (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) (hJ : J < N) :
    Integrable (fun X => blockU t f X N m J) (iidLaw (densLaw f) n) := by
  have := hD.prob
  refine ((integrable_blockOpt hD hn one_pos hJ).add (integrable_const t)).mono'
    (measurable_blockU t hD.cont n ((Nat.zero_le J).trans_lt hJ) hm J).aestronglyMeasurable
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (blockU_nonneg ht f X N m J)]
  exact blockU_le t X N J hm

theorem integral_blockU_le (ht : 0 ≤ t) (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) (hJ : J < N) :
    ∫ X, blockU t f X N m J ∂iidLaw (densLaw f) n ≤ oneBin f g N n J + t := by
  have := hD.prob
  have h1 := integrable_blockOpt hD hn one_pos hJ
  have h2 := integral_mono (integrable_blockU ht hD hn hm hJ) (h1.add (integrable_const t))
    fun X => blockU_le t X N J hm
  have h3 := integral_add h1 (integrable_const t)
  simp only [integral_const, probReal_univ, one_smul] at h3
  exact (h2.trans_eq h3).trans (add_le_add (integral_blockOpt_le hD hn one_pos hJ) le_rfl)


end OracleCount.PseudoRegular
