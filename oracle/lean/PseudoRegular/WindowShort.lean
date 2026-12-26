module

public import PseudoRegular.WindowRowFour
public import PseudoRegular.WindowResidual
public import PseudoRegular.WindowMaximal
public import PseudoRegular.WindowWalk
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk


variable {m j : ℕ}

theorem ScanRun.centered_le (r : ScanRun m j) {δ : ℝ} (hd : 0 < δ)
    {L : ℝ} (hl : r.len δ ≤ 2*L) (B : (ℕ → ℝ) → ℕ → ℝ) (g : ℕ → ℝ)
    {U : ℝ} (hu : ∀ k, j - ⌊2*L/δ⌋₊ ≤ k → k ≤ j - ⌊2*L/δ⌋₊ + 2*⌊2*L/δ⌋₊ →
      |B g k - B g (j-⌊2*L/δ⌋₊)| ≤ U) :
    r.gain δ B g ≤ 2*regularK*L + 2*U := by
  have hn : r.q*r.w ≤ ⌊2*L/δ⌋₊ := Nat.le_floor ((le_div_iff₀ hd).mpr hl)
  have hj := r.left
  have hk := r.right
  have u1 := (abs_le.mp (hu r.i (by omega) (by omega))).2
  have u2 := (abs_le.mp (hu (r.i+r.q*r.w) (by omega) (by omega))).1
  have hh : 0 ≤ stretch (modelCost 1 1 δ g) r.i r.w r.q := by
    unfold stretch
    refine Finset.sum_nonneg fun a _ => modelCost_nonneg zero_le_one hd.le g ?_
    have := r.hw
    rw [Nat.succ_mul]
    omega
  unfold gain
  linarith [mul_le_mul_of_nonneg_left hl regularK_pos.le]


theorem window_lift {U : (ℕ → ℝ) → ℝ} (b : ℝ)
    (hi : Integrable (fun g => U g ^ 4) gaussLaw) :
    ∃ W : (ℕ → ℝ) → ℝ, Integrable (fun g => W g ^ 4) gaussLaw ∧
      (∫ g, W g ^ 4 ∂gaussLaw) = 256*((∫ g, U g ^ 4 ∂gaussLaw) + b^4) ∧
      ∀ g, 2*b + 2*U g ≤ W g := by
  let V := fun g => √(√(U g ^ 4 + b^4))
  have he : (fun g => (4*V g)^4) = fun g => 256*(U g ^ 4 + b^4) := by
    ext g
    unfold V
    rw [mul_pow,show 4 = 2*2 by rfl,pow_mul (√_),sq_sqrt (sqrt_nonneg _),sq_sqrt (show 0 ≤ U g ^ 4 + b^4 by positivity)]
    norm_num
  refine ⟨fun g => 4*V g,?_,?_,?_⟩
  · rw [he]
    exact (hi.add (integrable_const _)).const_mul _
  · rw [he,integral_const_mul,integral_add hi (integrable_const _),integral_const,probReal_univ,
      one_smul]
  intro g
  have h1 : b ≤ V g := by
    apply le_sqrt_of_sq_le
    apply le_sqrt_of_sq_le
    rw [← pow_mul]
    exact le_add_of_nonneg_left (by positivity)
  have h2 : U g ≤ V g := by
    apply le_sqrt_of_sq_le
    apply le_sqrt_of_sq_le
    rw [← pow_mul]
    exact le_add_of_nonneg_right (by positivity)
  linarith


/-- A single bound handles all runs of length at most 2L through a point.
For bounded L its fourth moment is O(L²), uniformly down to a single atom. -/
theorem window_short (m j : ℕ) {δ L : ℝ} (hd : 0 < δ) (hl : 0 < L) :
    ∃ W : (ℕ → ℝ) → ℝ, Integrable (fun g => W g ^ 4) gaussLaw ∧
      (∫ g, W g ^ 4 ∂gaussLaw) ≤ L^2*(256*(10^8*100*100000*(4*binRate)^2 + regularK^4*L^2)) ∧
      ∀ g, ∀ r : ScanRun m j, r.len δ ≤ 2*L →
        r.gain δ (windowB (scanWidth δ)) g ≤ W g := by
  have hv := binRate_pos
  let x := scanWidth δ
  have hx : 0 < x := by unfold x scanWidth; positivity
  have hu : x ≤ 2 := min_le_right _ _
  have hh := window_walk (show 0 ≤ 100000*x^2 by positivity) (lagForm_four hx hu)
  let N := ⌊2*L/δ⌋₊
  obtain ⟨U,hi,he,ha⟩ := window_maximal (fun k g => windowB x g k)
    (show 0 ≤ 100*(100000*x^2) by positivity)
    (fun i n => (hh i n).1) (fun i n => (hh i n).2) (j-N) (2*N)
  obtain ⟨W,hw,hw',hw''⟩ := window_lift (regularK*L) hi
  refine ⟨W,hw,?_,?_⟩
  · have hn : (↑(2*N):ℝ)*x ≤ 4*binRate*L := by
      have hf : (N:ℝ) ≤ 2*L/δ := Nat.floor_le (by positivity)
      have hs : x ≤ binRate*δ := min_le_left _ _
      push_cast
      calc
        _ ≤ 2*(2*L/δ)*(binRate*δ) := by gcongr
        _ = _ := by field_simp; norm_num
    rw [hw']
    have h2 := pow_le_pow_left₀ (by positivity) hn 2
    linarith only [he,h2]
  intro g r hr
  exact (r.centered_le hd hr _ g (ha g)).trans (by linarith [hw'' g])

end OracleCount.PseudoRegular
