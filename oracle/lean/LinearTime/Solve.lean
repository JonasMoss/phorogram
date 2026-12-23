import LinearTime.Gram
import LinearTime.Compression

/-! Tabulate each inverse row in two sweeps. A kernel query then takes
four entries and three affine interpolations. -/
open OracleCount.GeneralPilot Set
noncomputable section
namespace LinearTime
variable {J i k : ℕ}

/-- Forward elimination, giving the relation x[k] = b[k] - a[k] x[k+1]. -/
def forward (J i : ℕ) : ℕ → ℝ × ℝ
  | 0 => (1/2, rhs J i 0 / 2)
  | k+1 =>
    let p := forward J i k
    (1 / (4-p.1), (rhs J i (k+1)-p.2) / (4-p.1))

theorem pivot (J i k : ℕ) :
    0 < (forward J i k).1 ∧ (forward J i k).1 ≤ 1 := by
  induction k with
  | zero => norm_num [forward]
  | succ k ih =>
    have hp : 0 < 4-(forward J i k).1 := by linarith [ih.2]
    rw [forward]
    exact ⟨one_div_pos.mpr hp,(div_le_one hp).mpr (by linarith [ih.2])⟩

theorem eliminated (hi : i ≤ J) (hk : k < J) :
    hatInv J i k = (forward J i k).2 - (forward J i k).1 * hatInv J i (k+1) := by
  have hJ : 0 < J := by omega
  induction k with
  | zero =>
    have h := local_eq hJ hi (Nat.zero_le J)
    simp only [hJ,ite_true,lt_self_iff_false,ite_false,add_zero] at h
    simp only [forward]
    linarith only [h]
  | succ k ih =>
    have h := local_eq hJ hi hk.le
    simp only [hk,ite_true,Nat.succ_pos,Nat.add_sub_cancel] at h
    have hd : 0 < 4-(forward J i k).1 := by linarith [(pivot J i k).2]
    rw [forward]
    dsimp only
    field_simp
    linarith only [h,ih (by omega)]

/-- Reverse substitution, from index J down to zero. -/
def inverseRow (J i : ℕ) (k : ℕ) : ℝ :=
  if h : k < J then
    let p := forward J i k
    p.2 - p.1 * inverseRow J i (k+1)
  else
    let p := forward J i (J-1)
    (rhs J i J - p.2)/(2-p.1)
termination_by J-k

theorem inverse_eq (hJ : 0 < J) (hi : i ≤ J) (hk : k ≤ J) :
    inverseRow J i k = hatInv J i k := by
  induction hk using Nat.decreasingInduction with
  | self =>
    have h := local_eq hJ hi le_rfl
    simp only [lt_self_iff_false,ite_false,zero_add,hJ,ite_true] at h
    have he := eliminated hi (show J-1 < J by omega)
    rw [Nat.sub_add_cancel hJ] at he
    have hp : 0 < 2-(forward J i (J-1)).1 := by linarith [(pivot J i (J-1)).2]
    rw [inverseRow,dite_eq_right (lt_irrefl J)]
    dsimp only
    field_simp
    linarith only [h,he]
  | of_succ k hk ih =>
    rw [inverseRow,dite_eq_left hk]
    dsimp only
    rw [ih,← eliminated hi hk]

def interp (J : ℕ) (u : ℕ → ℝ) (x : ℝ) :=
  let k := bucket J x
  u k + (u (k+1)-u k)*(J*x-k)

theorem interp_eq (hJ : 0 < J) (u : ℕ → ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    interp J u x = hatSum J u x := by
  obtain ⟨hk,hl,hr⟩ := bucket_spec hJ hx
  exact (hatSum_cell hk u hl hr).symm

def query (J : ℕ) (x t : ℝ) :=
  interp J (fun i => interp J (inverseRow J i) t) x

theorem query_eq (hJ : 0 < J) {x t : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    query J x t = hatKernel J x t := by
  have h (i : ℕ) (hi : i ≤ J) : interp J (inverseRow J i) t = hatSum J (hatInv J i) t := by
    rw [← interp_eq hJ _ ht]
    have hk := (bucket_spec hJ ht).1
    simp only [interp,inverse_eq hJ hi hk.le,inverse_eq hJ hi (show bucket J t + 1 ≤ J from hk)]
  rw [query,interp_eq hJ _ hx,hatKernel]
  unfold hatSum
  exact Finset.sum_congr rfl fun i hi => congrArg (· * hat J i x)
    (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

end LinearTime
