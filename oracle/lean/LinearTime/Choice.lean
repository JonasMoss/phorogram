import SharpRisk.FewBins

/-! Deterministic tie breaking for both cross validation and shortest paths. -/
open MeasureTheory Set OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk
open scoped Classical
noncomputable section
namespace LinearTime

variable {m n : ℕ} {Ω : Type} [MeasurableSpace Ω]

private theorem finite_min (u : Fin (m+1) → ℝ) :
    ∃ i : ℕ, ∃ h : i < m+1, ∀ j, u ⟨i,h⟩ ≤ u j := by
  obtain ⟨i,hi⟩ := Finite.exists_min u
  exact ⟨i,i.isLt,hi⟩

/-- Take the first minimum in natural order. -/
def best (u : Fin (m+1) → ℝ) : Fin (m+1) :=
  ⟨Nat.find (finite_min u), (Nat.find_spec (finite_min u)).choose⟩

theorem best_le (u : Fin (m+1) → ℝ) (j) : u (best u) ≤ u j :=
  (Nat.find_spec (finite_min u)).choose_spec j

theorem best_meas {F : Ω → Fin (m+1) → ℝ} (h : ∀ i, Measurable fun x => F x i) :
    Measurable fun x => best (F x) := by
  have hm : Measurable (fun x => Nat.find (finite_min (F x))) := by
    refine measurable_find (fun x => finite_min (F x)) ?_
    intro i
    simp only [Set.ofPred_exists, Set.ofPred_forall]
    exact MeasurableSet.iUnion fun hi => MeasurableSet.iInter fun j =>
      measurableSet_le (h ⟨i,hi⟩) (h j)
  let toFin := fun k : ℕ => (⟨min k m, by omega⟩ : Fin (m+1))
  have he : (fun x => best (F x)) = fun x => toFin (Nat.find (finite_min (F x))) := by
    funext x
    apply Fin.ext
    exact (min_eq_left (Nat.le_of_lt_succ (best (F x)).isLt)).symm
  rw [he]
  exact (measurable_of_countable toFin).comp hm

def select (n : ℕ) (X : Fin n → ℝ) : Fin (top n+1) :=
  best fun j => cvScore (cand n j) X

theorem select_min (n : ℕ) (X : Fin n → ℝ) (j) :
    cvScore (cand n (select n X)) X ≤ cvScore (cand n j) X :=
  best_le (fun j => cvScore (cand n j) X) j

theorem select_meas (n : ℕ) (j) : MeasurableSet {X | select n X = j} := by
  have hm : Measurable (select n) :=
    best_meas (F := fun X i => cvScore (cand n i) X) fun i =>
      cvScore_meas (hatKernel_cont _).measurable
  exact hm (measurableSet_singleton j)

def pilot (n : ℕ) := cvSpline n (select n)

theorem pilot_cont (X : Fin n → ℝ) : Continuous (pilot n X) := hatSum_cont _ _

theorem pilot_joint (n : ℕ) : Measurable (Function.uncurry (pilot n)) :=
  (l2Pilot_hatSum (J := 2^top n) (fun _ => cvSpline_coef (select_meas n) _)).meas

theorem risk {f : ℝ → ℝ} (hf : H1Density f) : PilotRisk f pilot :=
  cvSpline_risk hf select_meas select_min

theorem best_first (u : Fin (m+1) → ℝ) {j} (hj : j < best u) :
    u (best u) < u j := by
  refine (best_le u j).lt_of_ne ?_
  intro he
  exact Nat.find_min (finite_min u) hj ⟨j.isLt,fun i => he.ge.trans (best_le u i)⟩

/-- Scan from left to right and only replace on strict improvement. -/
def scanMin (v : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let p := scanMin v k
    if v (k+1) < v p then k+1 else p

theorem scan_spec (v : ℕ → ℝ) (k : ℕ) :
    scanMin v k ≤ k ∧ (∀ i ≤ k, v (scanMin v k) ≤ v i) ∧
    (∀ i < scanMin v k, v (scanMin v k) < v i) := by
  induction k with
  | zero => simp [scanMin]
  | succ k ih =>
    rw [scanMin]
    dsimp only
    split
    · next h =>
      refine ⟨le_rfl,?_,fun i hi => h.trans_le (ih.2.1 i (by omega))⟩
      intro i hi
      rcases hi.eq_or_lt with rfl|ht
      · exact le_rfl
      · exact h.le.trans (ih.2.1 i (by omega))
    · next h =>
      refine ⟨ih.1.trans (Nat.le_succ _),?_,ih.2.2⟩
      intro i hi
      rcases hi.eq_or_lt with rfl|ht
      · exact le_of_not_gt h
      · exact ih.2.1 i (by omega)

theorem scan_best (u : Fin (m+1) → ℝ) (v : ℕ → ℝ) (he : ∀ i : Fin (m+1), u i = v i) :
    scanMin v m = (best u).val := by
  obtain ⟨h₁,h₂,h₃⟩ := scan_spec v m
  let j : Fin (m+1) := ⟨scanMin v m,by omega⟩
  have h := best_le u j
  rw [he,he] at h
  rcases lt_trichotomy j (best u) with hl|hl|hl
  · have h' := best_first u hl
    rw [he,he] at h'
    exact (h'.not_ge (h₂ _ (Nat.le_of_lt_succ (best u).isLt))).elim
  · exact congrArg Fin.val hl
  · exact ((h₃ _ hl).not_ge h).elim

end LinearTime
