import LinearTime.Choice
import GridGeneral.Fits

/-! A deterministic shortest path. The last minimizer search is in increasing
predecessor order in every row. -/
open MeasureTheory Set OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk
  OracleCount.GridGeneral
open scoped Classical
noncomputable section
namespace LinearTime

abbrev Cost := ℕ → ℕ → ℝ
variable {n G : ℕ} {Ω : Type} [MeasurableSpace Ω]

def parent (c : Cost) (m : ℕ) := best (m := m) fun i => opt c i + c i (m+1)

theorem step (c : Cost) (m : ℕ) :
    opt c (m+1) = opt c (parent c m) + c (parent c m) (m+1) := by
  apply le_antisymm (opt_le c (parent c m).isLt)
  obtain ⟨i,hi,he⟩ := opt_eq c (Nat.succ_pos m)
  rw [he]
  exact best_le (m := m) (fun a => opt c a + c a (m+1)) ⟨i,hi⟩

def path (G : ℕ) (c : Cost) : ℕ → Bins
  | 0 => ∅
  | m+1 => path G c (parent c m) ∪ {(gp G (parent c m),gp G (m+1))}
termination_by j => j
decreasing_by exact (parent c m).isLt

theorem path_meas {C : Ω → Cost} (h : ∀ i j, Measurable fun x => C x i j)
    (G j : ℕ) (φ : Bins → Ω → ℝ) (hm : ∀ b, Measurable (φ b)) :
    Measurable (fun x => φ (path G (C x) j) x) := by
  induction j using Nat.strong_induction_on generalizing φ with
  | _ j ih =>
    cases j with
    | zero => simp only [path]; exact hm _
    | succ m =>
      have hp : Measurable (fun x => parent (C x) m) :=
        best_meas (F := fun x (i : Fin (m+1)) => opt (C x) i + C x i (m+1))
          fun i => (opt_measurable h i).add (h _ _)
      simp only [path]
      refine measurable_select (s := fun x => parent (C x) m)
        (fun j => hp (measurableSet_singleton j))
        (φ := fun i x => φ (path G (C x) i ∪ {(gp G i,gp G (m+1))}) x) ?_
      intro i
      exact ih i i.isLt (fun b => φ (b ∪ {(gp G i,gp G (m+1))})) (fun _ => hm _)

def edge (G : ℕ) (q : ℝ → ℝ) (X : Fin n → ℝ) : Cost :=
  fun i j => binLossOf q X (gp G i) (gp G j)

theorem path_patch (hG : 0 < G) (q : ℝ → ℝ) (X : Fin n → ℝ) {j : ℕ} (hj : j ≤ G) :
    Patch (OnGrid G) 0 (gp G j) (path G (edge G q X) j) ∧
    lossOf q X (path G (edge G q X) j) = opt (edge G q X) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero =>
      rw [path,opt_zero]
      constructor
      · constructor <;> simp [gp]
      · simp [lossOf]
    | succ m =>
      let i := parent (edge G q X) m
      obtain ⟨hp,he⟩ := ih i i.isLt (i.isLt.le.trans hj)
      have hlt := (gp_lt hG).mpr i.isLt
      have hs := Patch.singleton (allowed := OnGrid G) hlt
        ⟨i,i.isLt.le.trans hj,rfl⟩ ⟨m+1,hj,rfl⟩
      rw [path]
      refine ⟨hp.append hs (gp_nonneg _ _) hlt.le,?_⟩
      rw [hp.lossOf_append hs,he,step]
      simp only [lossOf,Finset.sum_singleton,edge,i]

/-- Comparing with every grid partition, including ones with empty bins. -/
theorem optimal_prefix (hG : 0 < G) {q : ℝ → ℝ} (hq : Continuous q)
    (X : Fin n → ℝ) {B : Bins} (hp : PartitionOn (OnGrid G) B)
    {j : ℕ} (hj : j ≤ G) (hk : OracleCount.IsKnot B (gp G j)) :
    opt (edge G q X) j ≤ sqErr q X B 0 (gp G j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl|h
    · simp [opt_zero,sqErr,gp]
    obtain ⟨i,hi,he⟩ := bin_before hG hp hk h hj
    have hh := ih i hi (hi.le.trans hj) (knot_left hp he)
    rw [← sqErr_add hq hp.free le_rfl (gp_nonneg G i) ((gp_lt hG).mpr hi).le
      ((gp_le_one hG).mpr hj),sqErr_bin hp he]
    exact (opt_le (edge G q X) hi).trans (add_le_add hh le_rfl)

theorem path_fit (hG : 0 < G) {q : ℝ → ℝ} (hq : Continuous q) (X : Fin n → ℝ) :
    GridFit q X G (path G (edge G q X) G) := by
  obtain ⟨hp,he⟩ := path_patch hG q X le_rfl
  have h1 : gp G G = 1 := div_self (by positivity)
  rw [h1] at hp
  have h : PartitionOn (OnGrid G) (path G (edge G q X) G) :=
    ⟨hp.proper,hp.knots,hp.sep,hp.covers⟩
  refine ⟨h,?_⟩
  intro C hC
  rw [h.histLoss_cont X hq,he]
  have hk : OracleCount.IsKnot C (gp G G) := by
    rw [h1]; exact fun e he _ => (hC.proper e he).2.2
  have hl := optimal_prefix hG hq X hC le_rfl hk
  rw [h1] at hl
  exact hl

end LinearTime
