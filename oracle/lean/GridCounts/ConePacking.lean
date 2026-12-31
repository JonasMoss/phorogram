module
public import GridCounts.Cone
import Mathlib.Tactic

/-! # Placing independent trials in the test interval

For Lemma 1 of oracle/notes/ratio-one-general.md, the buffers and guards
fit in length 4R once R = √d ≥ 513. Ignoring unused space at the end
still leaves at least √d/8 trials.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem pack_trials (L : ℝ) {d : ℝ} (hd : 513^2 ≤ d) :
    ∃ (r : ℕ) (b : Fin r → ℝ), √d/8 ≤ r ∧ (r:ℝ) ≤ √d ∧
      (∀ i, L ≤ b i + (-256-√d) ∧ b i + (257+√d) ≤ L+d) ∧
      ∀ i j, i ≠ j → b i + (257+√d) ≤ b j + (-256-√d) ∨
        b j + (257+√d) ≤ b i + (-256-√d) := by
  let R := √d
  have hR : 513 ≤ R := by simpa [R] using Real.sqrt_le_sqrt hd
  have hp : 0 < R := by linarith
  have he : R^2 = d := Real.sq_sqrt (by linarith)
  let r := ⌊R/4⌋₊
  have hr : (r:ℝ) ≤ R/4 := Nat.floor_le (by positivity)
  have hr' : R/4 < (r:ℝ)+1 := Nat.lt_floor_add_one _
  let b := fun i : Fin r => L+256+R+4*R*i.val
  refine ⟨r,b,?_,?_,?_,?_⟩
  · change R/8 ≤ (r:ℝ)
    linarith
  · change (r:ℝ) ≤ R
    linarith
  · intro i
    have hi : (i.val:ℝ)+1 ≤ r := by exact_mod_cast (show i.val+1 ≤ r from i.isLt)
    have h₁ := mul_le_mul_of_nonneg_left (hi.trans hr) hp.le
    have h₂ := mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) i.val)
    change L ≤ L+256+R+4*R*i.val+(-256-R) ∧ L+256+R+4*R*i.val+(257+R) ≤ L+d
    constructor <;> linarith
  · have ord (i j : Fin r) (hij : i < j) :
        b i + (257+R) ≤ b j + (-256-R) := by
      have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
      unfold b
      linarith [mul_le_mul_of_nonneg_left hi hp.le]
    intro i j hij
    exact (lt_or_gt_of_ne hij).imp (ord _ _) (ord _ _)

/-- One pair of constants covers the long intervals and the intervals
too short to fit even a single pair of buffers. -/
theorem packed_rate {p : ℝ} (hp : 0 < p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {d m : ℝ}, m ≤ 1 →
    (513^2 ≤ d → ∃ r : ℕ, √d/8 ≤ r ∧ (r:ℝ) ≤ √d ∧
      m ≤ exp (-(r:ℝ)*p) + r * (4*exp (-(20+√d/2)))) →
    m ≤ C * exp (-c*√d) := by
  let c := min (1/8*p) (1/2*1/4)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  refine ⟨max 33 (exp (c*513)), c, by positivity, hc, ?_⟩
  intro d m hm h
  rcases le_total d (513^2) with hd|hd
  · refine hm.trans ((le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (exp_pos _).le)))
    rw [← exp_add, one_le_exp_iff]
    have hR : √d ≤ 513 := by simpa using sqrt_le_sqrt hd
    linarith [mul_le_mul_of_nonneg_left hR hc.le]
  obtain ⟨r,hr,hR,hb⟩ := h hd
  have h₁ : (1:ℝ)/8 * √d ≤ r := by linarith
  have h₂ : (r:ℝ) ≤ 1 * √d := by simpa
  have ht : exp (-(20+√d/2)) ≤ exp (-(1/2)*(31+√d/2)) :=
    exp_le_exp.mpr (by linarith [sqrt_nonneg d])
  have hr' := Trial.sqrt_rate (m := m) zero_le_one (by norm_num) zero_lt_one zero_lt_one hp
    (by norm_num : (0:ℝ) < 1/2) h₁ h₂ (show 1*√d ≤ √d by simp)
    (by rw [one_mul]; exact hb.trans (by gcongr))
  exact hr'.2.trans (mul_le_mul_of_nonneg_right
    (le_trans (by norm_num : (1:ℝ)*(1+16*1/(1/2)) ≤ 33) (le_max_left _ _)) (exp_pos _).le)

end OracleCount.GridCone
