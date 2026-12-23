import LinearTime.Solve
import LinearTime.Score

/-! Count kernel queries in a three-point quadrature and both sweeps of each
inverse row. Tables are tabulated once and read by index thereafter. -/
open Set OracleCount.GeneralPilot
noncomputable section
namespace LinearTime

variable {M J n : ℕ}

/-- One weighted sum of three entries per occupied or unoccupied cell.
The second coordinate counts the queries made by the supplied function. -/
def integrate3 (M : ℕ) (W : Summary) (F : ℝ → ℝ × ℕ) : ℝ × ℕ :=
  ∑ i ∈ Finset.range M,
    let a := F (point M i 0)
    let b := F (point M i (1/2))
    let c := F (point M i 1)
    (apply3 (W i) a.1 b.1 c.1, a.2 + b.2 + c.2)

theorem integrate3_eq {F : ℝ → ℝ × ℕ} {g : ℝ → ℝ} {w : ℕ}
    (W : Summary) (h : ∀ x ∈ Icc (0:ℝ) 1, F x = (g x,w)) :
    integrate3 M W F = (evaluate M W g,3*M*w) := by
  have hpt (i : ℕ) (hi : i ∈ Finset.range M) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      point M i t ∈ Icc (0:ℝ) 1 := by
    have h₁ : (i:ℝ)+1 ≤ M := by exact_mod_cast Finset.mem_range.mp hi
    have h₂ : 0 < (M:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
    exact ⟨div_nonneg (add_nonneg (by positivity) ht.1) h₂.le,
      (div_le_one h₂).mpr (by linarith [ht.2])⟩
  have he : integrate3 M W F =
      ∑ i ∈ Finset.range M, (apply3 (W i) (g (point M i 0))
        (g (point M i (1/2))) (g (point M i 1)), w+w+w) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [h _ (hpt i hi 0 (by simp)),h _ (hpt i hi (1/2) (by constructor <;> norm_num)),
      h _ (hpt i hi 1 (by simp))]
  rw [he]
  apply Prod.ext
  · simp only [Prod.fst_sum,evaluate]
  · simp only [Prod.snd_sum,Finset.sum_const,Finset.card_range,smul_eq_mul]
    ring

/-- A row has J forward eliminations and J+1 reverse steps. -/
def sweeps (J : ℕ) := (J+1)*(J+(J+1))

def level (n M J : ℕ) (W : Summary) : ℝ × ℕ :=
  let t := integrate3 M W fun x => integrate3 M W fun z => (query J x z,1)
  let u := integrate3 M W fun x => (query J x x,1)
  (t.1 / n / n - 2 / ((n:ℝ)*(n-1)) * (t.1-u.1), sweeps J + t.2 + u.2 + 1)

def levelWork (M J : ℕ) := sweeps J + 3*M*(3*M) + 3*M + 1

theorem level_eq (n M : ℕ) (hJ : 0 < J) (W : Summary) :
    level n M J W = (score n M J W,levelWork M J) := by
  have hcol (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      integrate3 M W (fun z => (query J x z,1)) =
      (evaluate M W (hatKernel J x),3*M) := by
    simpa only [mul_one] using integrate3_eq (M := M) (g := hatKernel J x)
      (F := fun z => (query J x z,1)) (w := 1) W (fun z hz => by rw [query_eq hJ hx hz])
  have ht := integrate3_eq (M := M) (g := fun x => evaluate M W (hatKernel J x))
    (F := fun x => integrate3 M W fun z => (query J x z,1)) W hcol
  have hu := integrate3_eq (M := M) (g := fun x => hatKernel J x x)
    (F := fun x => (query J x x,1)) (w := 1) W (fun x hx => by rw [query_eq hJ hx hx])
  simp only [level,ht,hu,score,levelWork,mul_one]

def chosen (n : ℕ) (W : Summary) :=
  scanMin (fun j => (level n (finest n) (2^j) W).1) (top n)

theorem chosen_eq (n : ℕ) (W : Summary) : chosen n W = (fastLevel n W).val := by
  apply scan_best (fun j : Fin (top n+1) => score n (finest n) (2^j.val) W)
  intro j
  rw [level_eq n _ (by positivity)]

def coef (n : ℕ) (W : Summary) (k : ℕ) : ℝ × ℕ :=
  let M := finest n
  let J := 2^(chosen n W)
  let a := integrate3 M W fun x => (query J (k/M) x,1)
  (a.1 / n,a.2)

theorem coef_eq (n : ℕ) (W : Summary) {k : ℕ} (hk : k ≤ finest n) :
    coef n W k = (fastNodes n W k,3*finest n) := by
  let M := finest n
  let J := 2^(fastLevel n W).val
  have hp : 0 < (M:ℝ) := by exact_mod_cast finest_pos n
  have hx : (k:ℝ)/M ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast hk)⟩
  have he := integrate3_eq (M := M) (g := hatKernel J (k/M))
    (F := fun x => (query J (k/M) x,1)) (w := 1) W (fun x h => by
      rw [query_eq (by unfold J; positivity) hx h])
  unfold coef
  rw [chosen_eq]
  unfold M J at he
  simp only [he,mul_one]
  rfl

def tablePilot (n : ℕ) (W : Summary) :=
  hatSum (finest n) fun k => (coef n W k).1

theorem tablePilot_eq (n : ℕ) (W : Summary) :
    tablePilot n W = hatSum (finest n) (fastNodes n W) := by
  funext x
  unfold tablePilot hatSum
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only
  rw [coef_eq n W (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

end LinearTime
