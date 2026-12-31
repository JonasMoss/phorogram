module
public import HaarRisk.Transfer
import Mathlib.Tactic

/-! A balanced tree on a list of points with comparable gaps.
Each gap is then halved d times. Above the gaps no node lies in the band,
so the band score is the sum of the scores of the halved gaps. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {f : ℝ → ℝ} {l r m a b M w : ℝ} {n : ℕ} {X : Fin n → ℝ} {p : ℕ → ℝ}

/-- Split the list of K gaps after point i in the middle, until one gap is left. -/
def gridTree (p : ℕ → ℝ) (d : ℕ) : ℕ → ℕ → ℕ → Tree
  | 0, i, _ => bisect d (p i) (p (i+1))
  | F+1, i, K => if K ≤ 1 then bisect d (p i) (p (i+1)) else
      .split (p (i+K/2)) (gridTree p d F i (K/2)) (gridTree p d F (i+K/2) (K-K/2))

/-- The gaps after point i, K of them, have length between w and 2w. -/
def Gaps (p : ℕ → ℝ) (w : ℝ) (i K : ℕ) : Prop :=
  ∀ k, i ≤ k → k < i+K → w ≤ p (k+1) - p k ∧ p (k+1) - p k ≤ 2*w

theorem Gaps.width {i K : ℕ} (h : Gaps p w i K) :
    K*w ≤ p (i+K) - p i ∧ p (i+K) - p i ≤ 2*(K*w) := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨h1,h2⟩ := ih fun k hk hk' => h k hk (by omega)
    obtain ⟨h3,h4⟩ := h (i+K) (by omega) (by omega)
    rw [← add_assoc]
    push_cast
    constructor <;> linarith

theorem Gaps.left {i K : ℕ} (h : Gaps p w i K) : Gaps p w i (K/2) :=
  fun k hk hk' => h k hk (by omega)

theorem Gaps.right {i K : ℕ} (h : Gaps p w i K) : Gaps p w (i+K/2) (K-K/2) :=
  fun k hk hk' => h k (by omega) (by omega)

theorem bisect_valid (hlr : l < r) {η : ℝ} (hη : η ≤ 1/2) (d : ℕ) :
    (bisect d l r).Valid η l r :=
  complete_valid (T := .leaf) (show Tree.Valid η l r .leaf from hlr) hη d

theorem gridTree_valid (hw : 0 < w) (d F : ℕ) {i K : ℕ} (hK : 1 ≤ K) (hF : K ≤ F+1)
    (h : Gaps p w i K) : (gridTree p d F i K).Valid (1/5) (p i) (p (i+K)) := by
  induction F generalizing i K with
  | zero =>
    obtain rfl : K = 1 := by omega
    have := (h i le_rfl (by omega)).1
    exact bisect_valid (by linarith) (by norm_num) d
  | succ F ih =>
    rw [gridTree]
    split_ifs with h1
    · obtain rfl : K = 1 := by omega
      have := (h i le_rfl (by omega)).1
      exact bisect_valid (by linarith) (by norm_num) d
    have e : i + K/2 + (K-K/2) = i+K := by omega
    have hL := h.left.width
    have hR := h.right.width
    have hr := ih (i := i+K/2) (K := K-K/2) (by omega) (by omega) h.right
    rw [e] at hR hr
    have c1 : (1:ℝ) ≤ (K/2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ K/2)
    have c2 : (1:ℝ) ≤ (K-K/2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ K-K/2)
    have c3 : ((K-K/2 : ℕ):ℝ) ≤ 2*(K/2 : ℕ) := by exact_mod_cast (by omega : K-K/2 ≤ 2*(K/2))
    have c4 : ((K/2 : ℕ):ℝ) ≤ (K-K/2 : ℕ) := by exact_mod_cast (by omega : K/2 ≤ K-K/2)
    have k1 := mul_le_mul_of_nonneg_right c1 hw.le
    have k2 := mul_le_mul_of_nonneg_right c2 hw.le
    have k3 := mul_le_mul_of_nonneg_right c3 hw.le
    have k4 := mul_le_mul_of_nonneg_right c4 hw.le
    rw [Tree.Valid]
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      ih (by omega) (by omega) h.left, hr⟩

theorem gridTree_fine (hw : 0 < w) (hm : 0 < m) {d : ℕ} (hd : m*(2*w) ≤ 2^d*a) (F : ℕ)
    {i K : ℕ} (hK : 1 ≤ K) (hF : K ≤ F+1) (h : Gaps p w i K) :
    (gridTree p d F i K).Fine m a (p i) (p (i+K)) := by
  have base : ∀ {i}, Gaps p w i 1 → (bisect d (p i) (p (i+1))).Fine m a (p i) (p (i+1)) := by
    intro i h
    obtain ⟨h1,h2⟩ := h i le_rfl (by omega)
    exact complete_fine (T := .leaf) (η := 0) (show Tree.Valid 0 (p i) (p (i+1)) .leaf from
      by rw [Tree.Valid]; linarith) hm ((mul_le_mul_of_nonneg_left h2 hm.le).trans hd)
  induction F generalizing i K with
  | zero =>
    obtain rfl : K = 1 := by omega
    exact base h
  | succ F ih =>
    rw [gridTree]
    split_ifs with h1
    · obtain rfl : K = 1 := by omega
      exact base h
    have hr := ih (i := i+K/2) (K := K-K/2) (by omega) (by omega) h.right
    rw [show i + K/2 + (K-K/2) = i+K by omega] at hr
    rw [Tree.Fine]
    exact ⟨ih (by omega) (by omega) h.left, hr⟩

/-- Only the halved gaps contribute to the band score. -/
theorem gridTree_score (hw : 0 < w) (hm : 0 < m) (hb : b < m*(2*w)) (d F : ℕ)
    {i K : ℕ} (hK : 1 ≤ K) (hF : K ≤ F+1) (h : Gaps p w i K) :
    (gridTree p d F i K).score f m a b M X (p i) (p (i+K)) =
      ∑ k ∈ Finset.Ico i (i+K), (bisect d (p k) (p (k+1))).score f m a b M X (p k) (p (k+1)) := by
  induction F generalizing i K with
  | zero =>
    obtain rfl : K = 1 := by omega
    simp [gridTree]
  | succ F ih =>
    rw [gridTree]
    split_ifs with h1
    · obtain rfl : K = 1 := by omega
      simp
    have hr := ih (i := i+K/2) (K := K-K/2) (by omega) (by omega) h.right
    rw [show i + K/2 + (K-K/2) = i+K by omega] at hr
    have hwd := h.width.1
    have c : (2:ℝ) ≤ K := by exact_mod_cast (by omega : 2 ≤ K)
    have hout : ¬ (a ≤ m*(p (i+K)-p i) ∧ m*(p (i+K)-p i) ≤ b) := by
      rintro ⟨_,h2⟩
      have := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right c hw.le).trans hwd) hm.le
      linarith
    have hl := ih (by omega) (by omega) h.left
    unfold Tree.score at hl hr ⊢
    rw [Tree.fold, hl, hr, nodeScore, ite_eq_right hout, zero_add,
      Finset.sum_Ico_consecutive _ (by omega) (by omega)]

end OracleCount.HaarRisk
