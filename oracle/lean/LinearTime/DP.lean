import LinearTime.Path

/-! Bottom-up implementation, one scan of each predecessor set.
The abstract array operations are lookup and point update. -/
open OracleCount OracleCount.SharpRisk OracleCount.GridGeneral
open scoped Classical
noncomputable section
namespace LinearTime

variable {m G : ℕ}

abbrev Table := ℕ → ℝ × ℕ

def fill (c : Cost) : ℕ → Table × ℕ
  | 0 => (fun _ => (0,0),0)
  | m+1 =>
    let prev := fill c m
    let row := fun i : Fin (m+1) => (prev.1 i).1 + c i (m+1)
    let p := best row
    (Function.update prev.1 (m+1) (row p,p.val),prev.2 + (m+1))

def scanned (G : ℕ) := ∑ j ∈ Finset.range G, (j+1)

theorem fill_count (c : Cost) (G : ℕ) : (fill c G).2 = scanned G := by
  unfold scanned
  induction G with
  | zero => simp [fill]
  | succ j ih => rw [fill,Finset.sum_range_succ,← ih]

theorem table_ok (c : Cost) (m : ℕ) :
    (∀ i ≤ m, ((fill c m).1 i).1 = opt c i) ∧
    (∀ j < m, ((fill c m).1 (j+1)).2 = (parent c j).val) := by
  induction m with
  | zero =>
    constructor
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp [fill,opt_zero]
    · omega
  | succ m ih =>
    have hr : (fun i : Fin (m+1) => ((fill c m).1 i).1 + c i (m+1)) =
        (fun i : Fin (m+1) => opt c i + c i (m+1)) :=
      funext fun i => by rw [ih.1 i (Nat.le_of_lt_succ i.isLt)]
    have hu : (fill c (m+1)).1 =
        Function.update (fill c m).1 (m+1) (opt c (m+1),(parent c m).val) := by
      rw [fill,step c m]
      dsimp only
      rw [hr,ih.1 _ (Nat.le_of_lt_succ (best _).isLt)]
      rfl
    rw [hu]
    constructor
    · intro i hi
      rcases hi.eq_or_lt with rfl|h
      · simp
      · rw [Function.update_of_ne h.ne]
        exact ih.1 i (by omega)
    · intro j hj
      by_cases he : j = m
      · subst j; simp
      rw [Function.update_of_ne (by omega : j+1 ≠ m+1)]
      exact ih.2 j (by omega)

/-- One parent lookup per output bin. -/
def recover (G : ℕ) (T : Table) : ℕ → Bins × ℕ
  | 0 => (∅,0)
  | m+1 =>
    let i := min m (T (m+1)).2
    let prev := recover G T i
    (prev.1 ∪ {(gp G i,gp G (m+1))},prev.2+1)
termination_by j => j
decreasing_by omega

theorem recover_ok (c : Cost) (G j : ℕ) (hj : j ≤ G) :
    (recover G (fill c G).1 j).1 = path G c j ∧
    (recover G (fill c G).1 j).2 ≤ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp [recover,path]
    | succ j =>
      have hl := (parent c j).isLt
      obtain ⟨he,hn⟩ := ih _ hl (hl.le.trans hj)
      rw [recover,path]
      simp only [(table_ok c G).2 j hj,min_eq_right (Nat.le_of_lt_succ hl),he]
      exact ⟨trivial, Nat.succ_le_succ (hn.trans (Nat.le_of_lt_succ hl))⟩

def optimize (G : ℕ) (c : Cost) : Bins × ℕ :=
  let t := fill c G
  let b := recover G t.1 G
  (b.1,t.2+b.2)

theorem optimize_ok (G : ℕ) (c : Cost) :
    (optimize G c).1 = path G c G ∧ (optimize G c).2 ≤ scanned G + G := by
  obtain ⟨he,hn⟩ := recover_ok c G G le_rfl
  exact ⟨he,add_le_add (fill_count c G).le hn⟩

end LinearTime
