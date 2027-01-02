module

public import SharpRisk.Main
import Mathlib.Tactic

/-! One transition buys any positive number of equal bins for a single price. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk
def stretch (c : ℕ → ℕ → ℝ) (i w q : ℕ) : ℝ :=
  ∑ k ∈ Finset.range q, c (i+k*w) (i+(k+1)*w)

def strides (i j : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (j+1) ×ˢ Finset.range (j+1)).filter fun p =>
    0 < p.1 ∧ 0 < p.2 ∧ i+p.2*p.1 = j

theorem mem_strides {i j w q : ℕ} :
    (w,q) ∈ strides i j ↔ 0 < w ∧ 0 < q ∧ i+q*w = j := by
  simp only [strides,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have := Nat.le_mul_of_pos_left w h.2.1
  have := Nat.le_mul_of_pos_right q h.1
  omega

theorem strides_nonempty {i j : ℕ} (h : i < j) : (strides i j).Nonempty :=
  ⟨(j-i,1),mem_strides.mpr ⟨by omega,one_pos,by rw [one_mul]; omega⟩⟩

def runEdge (c : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if h : i < j then (strides i j).inf' (strides_nonempty h)
    (fun p => stretch c i p.1 p.2) else 0

theorem runEdge_le (c : ℕ → ℕ → ℝ) {i j w q : ℕ} (hw : 0 < w) (hq : 0 < q) (he : i+q*w = j) :
    runEdge c i j ≤ stretch c i w q := by
  have hij : i < j := he ▸ Nat.lt_add_of_pos_right (Nat.mul_pos hq hw)
  rw [runEdge,dite_eq_left hij]
  exact Finset.inf'_le _ (mem_strides.mpr ⟨hw,hq,he⟩)

theorem runEdge_eq (c : ℕ → ℕ → ℝ) {i j : ℕ} (h : i < j) :
    ∃ w q : ℕ, 0 < w ∧ 0 < q ∧ i+q*w = j ∧ runEdge c i j = stretch c i w q := by
  rw [runEdge,dite_eq_left h]
  obtain ⟨⟨w,q⟩,hp,he⟩ := Finset.exists_mem_eq_inf' (strides_nonempty h)
    (fun p => stretch c i p.1 p.2)
  exact ⟨w,q,(mem_strides.mp hp).1,(mem_strides.mp hp).2.1,(mem_strides.mp hp).2.2,he⟩

def costU (s a b δ : ℝ) (g : ℕ → ℝ) (i j : ℕ) := runEdge (modelCost a b δ g) i j + s
def runRisk (s a b δ : ℝ) (m : ℕ) := ∫ g, SharpRisk.opt (costU s a b δ g) m ∂gaussLaw
def priceU (s : ℝ) : ℝ :=
  ⨅ p : {p : ℕ × ℝ // 0 < p.1 ∧ 0 < p.2}, runRisk s 1 1 p.1.2 p.1.1 / (p.1.1 * p.1.2)

theorem runRisk_def (s a b δ : ℝ) (m : ℕ) : runRisk s a b δ m = ∫ g, SharpRisk.opt (costU s a b δ g) m ∂gaussLaw := rfl
theorem runRisk_nil (s a b δ : ℝ) : runRisk s a b δ 0 = 0 := by simp [runRisk,opt_zero]


private theorem edge_moments (a b δ : ℝ) (i j : ℕ) :
    Measurable (fun g => runEdge (modelCost a b δ g) i j) ∧
    Integrable (fun g => runEdge (modelCost a b δ g) i j) gaussLaw := by
  let F (p : ℕ × ℕ) (g : ℕ → ℝ) := stretch (modelCost a b δ g) i p.1 p.2
  have hf (p) : Measurable (F p) ∧ Integrable (F p) gaussLaw := by
    unfold F stretch
    exact ⟨Finset.measurable_fun_sum _ fun _ _ => modelCost_measurable _ _ _ _ _,
      integrable_finsetSum _ fun _ _ => modelCost_integrable _ _ _ _ _⟩
  by_cases h : i < j
  swap
  · simp only [runEdge,dite_eq_right h]
    exact ⟨measurable_const,integrable_const _⟩
  simp only [runEdge,dite_eq_left h]
  suffices ∀ S : Finset (ℕ × ℕ), ∀ hs : S.Nonempty,
      Measurable (fun g => S.inf' hs (fun p => F p g)) ∧
      Integrable (fun g => S.inf' hs (fun p => F p g)) gaussLaw from
    this _ (strides_nonempty h)
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S _ ih =>
    intro hs
    by_cases hh : S.Nonempty
    · simp only [Finset.inf'_insert hh]
      exact ⟨(hf p).1.inf (ih hh).1,(hf p).2.inf (ih hh).2⟩
    · have hS := Finset.not_nonempty_iff_eq_empty.mp hh
      subst S
      exact hf p

theorem optU_measurable (s a b δ : ℝ) (m : ℕ) : Measurable fun g => SharpRisk.opt (costU s a b δ g) m :=
  opt_measurable (fun i j => (edge_moments a b δ i j).1.add_const s) m

theorem optU_integrable (s a b δ : ℝ) (m : ℕ) : Integrable (fun g => SharpRisk.opt (costU s a b δ g) m) gaussLaw := by
  refine (integrable_finsetSum (Finset.range (m+1) ×ˢ Finset.range (m+1)) fun p _ =>
    ((edge_moments a b δ p.1 p.2).2.add (integrable_const s)).abs).mono'
    (optU_measurable s a b δ m).aestronglyMeasurable (ae_of_all _ fun g => ?_)
  simpa [opt_zero_cost,costU] using opt_lip (costU s a b δ g) (fun _ _ => 0) m


theorem runRisk_nonneg {s : ℝ} (hs : 0 ≤ s) (a : ℝ) {b δ : ℝ} (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) (m : ℕ) : 0 ≤ runRisk s a b δ m := by
  refine integral_nonneg fun g => opt_nonneg (fun i j hij => ?_) m
  obtain ⟨w,q,hw,_,_,he⟩ := runEdge_eq (modelCost a b δ g) hij
  rw [costU,he,stretch]
  refine add_nonneg (Finset.sum_nonneg fun k _ => modelCost_nonneg hb hδ g ?_) hs
  rw [Nat.succ_mul]
  omega

theorem priceU_bdd {s : ℝ} (hs : 0 ≤ s) : BddBelow (range fun p : {p : ℕ × ℝ // 0 < p.1 ∧ 0 < p.2} =>
    runRisk s 1 1 p.1.2 p.1.1 / (p.1.1 * p.1.2)) :=
  ⟨0,forall_mem_range.mpr fun p => div_nonneg (runRisk_nonneg hs _ zero_le_one p.2.2.le _)
    (mul_nonneg (Nat.cast_nonneg _) p.2.2.le)⟩

theorem priceU_mul_le {s : ℝ} (hs : 0 ≤ s) {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 0 < m) : priceU s * (m*δ) ≤ runRisk s 1 1 δ m := by
  rw [← le_div_iff₀ (by positivity)]
  exact ciInf_le (priceU_bdd hs) ⟨(m,δ),hm,hδ⟩

end OracleCount.PseudoRegular
