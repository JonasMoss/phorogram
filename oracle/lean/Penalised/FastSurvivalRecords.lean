module
public import Penalised.FastSurvivalLaw
import Mathlib.Tactic

/-! A jump followed by survival raises the minimum at every subsequent block boundary. Count successful starts by the range of the drifted path. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalRecords
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalEvents SurvivalLaw
open scoped Classical

variable {h D u b : ℝ} {k n l : ℕ}

/-- Each positive charge is covered by the increase to every later sample. -/
theorem records (Y C : ℕ → ℝ) (L : ℝ) (lo : ∀ i ≤ k, L ≤ Y i)
    (step : ∀ i j, i < j → j ≤ k → C i ≠ 0 → Y i + C i ≤ Y j) :
    L + ∑ i ∈ Finset.range k, C i ≤ Y k := by
  suffices ∀ m : ℕ, ∀ j, m ≤ j → j ≤ k → L + ∑ i ∈ Finset.range m, C i ≤ Y j from
    this k k le_rfl le_rfl
  intro m
  induction m with
  | zero => simpa using fun j (_ : 0 ≤ j) (hj : j ≤ k) => lo j hj
  | succ i ih =>
    intro j hij hj
    rw [Finset.sum_range_succ,← add_assoc]
    by_cases hc : C i = 0
    · rw [hc,add_zero]
      exact ih j (by omega) hj
    exact (add_le_add_left (ih i le_rfl (by omega)) _).trans (step i j hij hj hc)

def trial (D h : ℝ) (n : ℕ) (u b : ℝ) (i : ℕ) :=
  jump (i*D) D ∩ right (i*D+D) h n u b

theorem trial_meas (hd : 0 < D) (hh : 0 < h) (i : ℕ) :
    MeasurableSet (trial D h n u b i) :=
  (span_jump hd.le).meas.inter (span_right hh.le).meas

theorem trial_prob (hd : 0 < D) (hh : 0 < h) (i : ℕ) :
    wiener.real (trial D h n u b i) = chance * wiener.real (right 0 h n u b) := by
  unfold trial
  rw [SurvivalEvents.split (span_jump hd.le) (span_right hh.le) (by positivity)
    (by positivity) le_rfl,jump_law (by positivity) hd,right_law (by positivity) hh.le]

def Y (D b : ℝ) (W : Path) (i : ℕ) := W (i*D) - W 0 + b*(i*D)

theorem gain (hu : u ≤ √D) (hb : 0 ≤ b) (hd : 0 < D) (e : D = l*h)
    (hn : k*l ≤ n) {W : Path} {i j : ℕ} (hi : i < j) (hj : j ≤ k)
    (hw : W ∈ trial D h n u b i) : Y D b W i + √D ≤ Y D b W j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hmn : m*l ≤ n := (Nat.mul_le_mul_right _ (by omega : m ≤ k)).trans hn
  have h₁ : 2 * √D ≤ W (i*D+D) - W (i*D) := hw.1
  have h₂ := hw.2 (m*l) hmn
  have et : ((i+1+m:ℕ):ℝ)*D = i*D+D + (↑(m*l:ℕ):ℝ)*h := by
    rw [e]
    push_cast
    ring
  change Y D b W i + √D ≤ Y D b W (i+1+m)
  unfold Y
  rw [et]
  linarith [mul_nonneg hb hd.le]

def bound (T : ℝ) (W : Path) := √T * osc (ScanRescale.scale T⁻¹ W)

theorem abs_le_bound {T y : ℝ} (W : Path) (ht : 0 < T) (hy : y ∈ Icc 0 T) :
    |W y - W 0| ≤ bound T W := by
  let X := ScanRescale.scale T⁻¹ W
  let z : Icc (0:ℝ) 1 := ⟨y/T,div_nonneg hy.1 ht.le,(div_le_one ht).mpr hy.2⟩
  have hf : BddAbove (range (fun v : Icc (0:ℝ) 1 => |X v - X 0|)) :=
    (isCompact_range (show Continuous (fun v : Icc (0:ℝ) 1 => |X v - X 0|) by fun_prop)).bddAbove
  have h : |X z - X 0| ≤ osc X := le_ciSup hf z
  have e : |X z - X 0| = |W y - W 0| / √T := by
    simp [X,ScanRescale.scale, max_eq_left z.2.1, show (z:ℝ) * T = y by
      change y / T * T = y
      field_simp, sqrt_inv,abs_div,abs_of_pos (sqrt_pos.mpr ht),inv_mul_eq_div]
  rw [e,div_le_iff₀ (by positivity),mul_comm] at h
  exact h

def charge (D h : ℝ) (n : ℕ) (u b : ℝ) (i : ℕ) :=
  (trial D h n u b i).indicator (fun _ => √D)

theorem total (hu : u ≤ √D) (hb : 0 ≤ b) (hd : 0 < D) (e : D = l*h)
    (hk : 0 < k) (hn : k*l ≤ n) (W : Path) :
    (∑ i ∈ Finset.range k, charge D h n u b i W) ≤ 2*bound (k*D) W + b*(k*D) := by
  have hh (i : ℕ) (hi : i ≤ k) := abs_le_bound (y := i*D) (T := k*D) W
    (by positivity) ⟨by positivity,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hd.le⟩
  have lo (i : ℕ) (hi : i ≤ k) : -bound (k*D) W ≤ Y D b W i :=
    (abs_le.mp (hh i hi)).1.trans (le_add_of_nonneg_right (by positivity))
  have he := records (Y D b W) (fun i => charge D h n u b i W) _ lo (by
    intro i j hij hj hc
    by_cases hw : W ∈ trial D h n u b i
    · rw [charge,Set.indicator_of_mem hw]
      exact gain hu hb hd e hn hij hj hw
    simp [charge,hw] at hc)
  unfold Y at he
  linarith [(abs_le.mp (hh k le_rfl)).2]

end OracleCount.Penalised.Extreme.Fast.SurvivalRecords
