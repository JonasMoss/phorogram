module

public import Count.Active
public import Count.Dyadic
public import Count.Powers

/-! The list length is the actual number of terminal cells hit by
a nonzero test difference on the observed path. -/

open MeasureTheory Real Set OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

def liveCells (u H : ℝ → ℝ) (j d : ℕ) : Finset ℕ := by
  classical
  exact (cells u j d).filter fun i => ∃ t ∈ Ico (left d i) (right d i), H t ≠ 0

def liveList (u H : ℝ → ℝ) (j : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (2*j+5)).sigma (liveCells u H j)

variable {u H Z : ℝ → ℝ} {j d i : ℕ} {B L y Q D : ℝ}

theorem mem_liveCells : i ∈ liveCells u H j d ↔
    Leaf u j d i ∧ ∃ t ∈ Ico (left d i) (right d i), H t ≠ 0 := by
  classical
  simp [liveCells, mem_cells]

theorem mem_liveList {p : Σ _ : ℕ, ℕ} (hu : HasEnergyOn u 0 1 1) :
    p ∈ liveList u H j ↔ Leaf u j p.1 p.2 ∧
      ∃ t ∈ Ico (left p.1 p.2) (right p.1 p.2), H t ≠ 0 := by
  rw [liveList, Finset.mem_sigma, mem_liveCells]
  exact ⟨And.right, fun h => ⟨Finset.mem_range.mpr (h.1.depth hu).2, h⟩⟩

theorem live_energy (hu : HasEnergyOn u 0 1 1) (hL : 64 ≤ L) (H : ℝ → ℝ) (j d : ℕ) :
    ((liveCells u H j d).card : ℝ) ≤ L * width d / width j ^ 2 := by
  classical
  have hs : liveCells u H j d ⊆ cells u j d := Finset.filter_subset _ _
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ((cells_card hu j d).trans ?_)
  have := width_pos d
  gcongr

/-- At level zero take the entire partition if necessary. No tube
information can enter the base term of the bootstrap. -/
theorem live_base_budget (hu : HasEnergyOn u 0 1 1) (hL : 64 ≤ L)
    (hy : 1 ≤ y) (H : ℝ → ℝ) : CellBudget L y 1 0 (liveList u H 0).card := by
  refine ⟨fun d => (liveCells u H 0 d).card, Finset.card_sigma _ _, fun d _ =>
    ⟨width d, width_pos d, live_energy hu hL H 0 d, ?_⟩⟩
  have hw : width d ≤ 1 := width_anti.antitone (Nat.zero_le d) |>.trans_eq (by simp [width])
  have hn := (width_pos d).le
  have h0 : 0 ≤ L := by linarith
  refine (live_energy hu hL H 0 d).trans ?_
  simp only [show width 0 = 1 by simp [width], one_pow, div_one, mul_one, Nat.cast_zero, add_zero]
  rw [le_div_iff₀ (sqrt_pos_of_pos (width_pos d))]
  exact (mul_le_of_le_one_right (by positivity : 0 ≤ L * width d)
    (Real.sqrt_le_one.mpr hw)).trans (mul_le_mul_of_nonneg_left (hw.trans hy) h0)

/-- Active-cell estimate, simultaneous for all curves once the deterministic
window oscillation bound holds. -/
theorem live_budget (hu : HasEnergyOn u 0 1 1)
    (hH : SupportedDiff Z u (width j) B H) (ht : TimeTube Z u (width j) Q)
    (hL : 64 ≤ L) (hB : 1 ≤ B) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hy : 1 ≤ y)
    (hlarge : 6*B + 1 + D ≤ L)
    (hz : ∀ d < 2*j+5, ∀ k < 2^d,
      ∀ x ∈ Icc (left d k) (right d k), ∀ t ∈ Icc (left d k) (right d k),
        |Z t - Z x| ≤ D*y*((j:ℝ)+1)*√(width d)) :
    CellBudget L y Q j (liveList u H j).card := by
  refine ⟨fun d => (liveCells u H j d).card, Finset.card_sigma _ _, fun d hd =>
    ⟨width d, width_pos d, live_energy hu hL H j d, ?_⟩⟩
  let S := liveCells u H j d
  have leaf (i : ↥S) := (mem_liveCells.mp i.property).1
  have valid (k : ℕ) (hk : k ∈ S) := (mem_liveCells.mp hk).1.valid
  have hw : width j ^ 2 / 32 ≤ width d := by
    rw [← width_depth]
    exact (width_anti hd).le
  have h := ht.active_count hH hu (width_pos j).le hB hQ hD hy (width_pos d) hw
    (level_intervals S valid) (fun i => right_sub_left _ _)
    (fun i => hz d hd i (leaf i).valid) (by
      intro i
      obtain ⟨x, hx, hn⟩ := (mem_liveCells.mp i.property).2
      exact ⟨x, Ico_subset_Icc_self hx, hn⟩)
  rw [Fintype.card_coe] at h
  refine h.trans ?_
  rw [add_comm 1]
  have : 0 ≤ y := by linarith
  gcongr

end OracleCount
