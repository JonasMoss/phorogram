module

public import PhiFinite.LossDefs
public import SharpCount.Osc
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # The second moment of the error after the first passage

Stage 7 in `oracle/notes/phi-law-finite.md`. `passErr` is at most 1 + |x|/n plus the means of the
last k steps and of all n steps of g. The square of such a mean is at most 1 plus its fourth power,
and the fourth moment is a constant over k², which can be summed over k. So no property of the time
of the first passage is needed. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (fourth fourth_nonneg sum_fourth sum_fourth_integrable)

/-- The sum of the fourth powers of the means of the last k steps before n, for k = 1, …, n. -/
def tailFour (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (∑ l ∈ Finset.Ico (n-(i+1)) n, g l)^4 / ((i:ℝ)+1)^4

theorem tailFour_integrable (n : ℕ) : Integrable (tailFour n) gaussLaw :=
  integrable_finsetSum _ fun _ _ => (sum_fourth_integrable _).div_const _

theorem tailFour_mean (n : ℕ) :
    ∫ g, tailFour n g ∂gaussLaw ≤ fourth * ∑' i : ℕ, 1 / ((i:ℝ)+1)^2 := by
  have hs : Summable fun i : ℕ => 1 / ((i:ℝ)+1)^2 := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    simpa [one_div] using h
  unfold tailFour
  rw [integral_finsetSum _ fun _ _ => (sum_fourth_integrable _).div_const _]
  have h1 : ∀ i ∈ Finset.range n, ∫ g, (∑ l ∈ Finset.Ico (n-(i+1)) n, g l)^4 / ((i:ℝ)+1)^4
      ∂gaussLaw = fourth * (1 / ((i:ℝ)+1)^2) := fun i hi => by
    have h2 : n - (n-(i+1)) = i+1 := by have := Finset.mem_range.1 hi; omega
    have h3 : (0:ℝ) < (i:ℝ)+1 := by positivity
    rw [integral_div, sum_fourth, Nat.card_Ico, h2]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun _ _ => by positivity) fourth_nonneg

/-- The mean of the last k steps. -/
theorem tail_sq {n k : ℕ} (h0 : 0 < k) (hk : k ≤ n) (g : ℕ → ℝ) :
    ((psum g n - psum g (n-k)) / k)^2 ≤ 1 + tailFour n g := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h0
  have h1 : ((psum g n - psum g (n-(i+1))) / (i+1 : ℕ))^4 ≤ tailFour n g := by
    rw [psum_sub g (Nat.sub_le _ _), div_pow]
    push_cast
    exact Finset.single_le_sum (f := fun i : ℕ =>
      (∑ l ∈ Finset.Ico (n-(i+1)) n, g l)^4 / ((i:ℝ)+1)^4) (fun _ _ => by positivity)
      (Finset.mem_range.2 hk)
  nlinarith [sq_nonneg (((psum g n - psum g (n-(i+1))) / (i+1 : ℕ))^2 - 1),
    sq_nonneg (((psum g n - psum g (n-(i+1))) / (i+1 : ℕ))^2)]

theorem gapErr_le (k : ℕ) (y : ℝ) : gapErr k y ≤ 1 + |y| / (max k 1 : ℕ) := by
  have h1 : (1:ℝ) ≤ (max k 1 : ℕ) := by exact_mod_cast le_max_right k 1
  have h2 : 1 ≤ √((max k 1 : ℕ):ℝ) := Real.one_le_sqrt.2 h1
  rw [gapErr, add_div, div_div, Real.mul_self_sqrt (by linarith)]
  exact add_le_add ((div_le_one (by linarith)).2 h2) le_rfl

theorem gapErr_nonneg (k : ℕ) (y : ℝ) : 0 ≤ gapErr k y := by unfold gapErr; positivity

theorem passErr_nonneg (m x : ℝ) (n : ℕ) (g : ℕ → ℝ) : 0 ≤ passErr m x n g := by
  unfold passErr
  dsimp only
  split_ifs
  · exact gapErr_nonneg _ _
  · exact le_rfl

/-- The error at any time t ≤ n. -/
theorem gap_sq {n t : ℕ} (hn : 0 < n) (ht : t ≤ n) (x : ℝ) (g : ℕ → ℝ) :
    (gapErr (n-t) (x - psum (bridge n x g) t))^2 ≤
      3*(1 + |x|/n)^2 + 6*(1 + tailFour n g) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
  have hT : 0 ≤ tailFour n g := Finset.sum_nonneg fun _ _ => by positivity
  have hx : 0 ≤ |x|/n := by positivity
  -- the mean of all steps
  have h1 := tail_sq hn le_rfl g
  rw [Nat.sub_self, psum_zero, sub_zero] at h1
  -- the mean of the last n - t steps
  obtain ⟨a, ha0, ha, h2⟩ : ∃ a : ℝ, 0 ≤ a ∧ a^2 ≤ 1 + tailFour n g ∧
      gapErr (n-t) (x - psum (bridge n x g) t) ≤ 1 + (a + (|x|/n + |psum g n / n|)) := by
    have h3 := gapErr_le (n-t) (x - psum (bridge n x g) t)
    rcases ht.eq_or_lt with rfl | ht
    · refine ⟨0, le_rfl, by nlinarith, ?_⟩
      rw [bridge_end hn, sub_self, abs_zero, zero_div] at h3
      rw [bridge_end hn, sub_self]
      have := abs_nonneg (psum g t / t)
      linarith
    · have hk : 0 < n - t := by omega
      have hk' : (0:ℝ) < (n-t : ℕ) := Nat.cast_pos.2 hk
      have h4 := tail_sq hk (Nat.sub_le n t) g
      rw [Nat.sub_sub_self ht.le] at h4
      refine ⟨|(psum g n - psum g t) / (n-t : ℕ)|, abs_nonneg _, by rwa [sq_abs], ?_⟩
      rw [max_eq_left hk] at h3
      refine h3.trans (add_le_add le_rfl ?_)
      have h5 : (x - psum (bridge n x g) t) / (n-t : ℕ) =
          (psum g n - psum g t) / (n-t : ℕ) + (x/n - psum g n / n) := by
        rw [bridge_psum, div_add' _ _ _ hk'.ne', Nat.cast_sub ht.le]
        congr 1
        field_simp
        ring
      rw [← abs_of_pos hk', ← abs_div, abs_of_pos hk', h5]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sub _ _).trans ?_))
      rw [abs_div x, abs_of_pos hn']
  have h3 := gapErr_nonneg (n-t) (x - psum (bridge n x g) t)
  have h4 : |psum g n / n|^2 ≤ 1 + tailFour n g := by rwa [sq_abs]
  have h5 := pow_le_pow_left₀ h3 h2 2
  nlinarith [sq_nonneg (1 + |x|/n - a), sq_nonneg (1 + |x|/n - |psum g n / n|),
    sq_nonneg (a - |psum g n / n|)]

/-- The second moment of the error. Stage 9 uses it for the windows that are not calm. -/
theorem passErr_sq : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (x m : ℝ), 0 ≤ m →
    ∫ g, (passErr m x n g)^2 ∂gaussLaw ≤ K * (1 + |x| / n)^2 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = fourth * ∑' i : ℕ, 1 / ((i:ℝ)+1)^2 := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by
    rw [hZ]; exact mul_nonneg fourth_nonneg (tsum_nonneg fun _ => by positivity)
  refine ⟨9 + 6*Z, by positivity, fun n x m hm => ?_⟩
  have h1 (g : ℕ → ℝ) : (passErr m x n g)^2 ≤ 3*(1 + |x|/n)^2 + 6*(1 + tailFour n g) := by
    have h0 : 0 ≤ tailFour n g := Finset.sum_nonneg fun _ _ => by positivity
    unfold passErr
    dsimp only
    split_ifs with h
    · obtain ⟨j, hj, hj'⟩ := h
      have ht : firstUp m (bridge n x g) ≤ n := (Nat.sInf_le hj').trans hj
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain rfl : j = 0 := by omega
        rw [psum_zero] at hj'
        exact absurd hj' (not_lt.2 hm)
      · exact gap_sq hn ht x g
    · rw [zero_pow two_ne_zero]; positivity
  have i1 : Integrable (fun g => 6*(1 + tailFour n g)) gaussLaw :=
    ((integrable_const (1:ℝ)).add (tailFour_integrable n)).const_mul 6
  have h2 := integral_mono_of_nonneg (ae_of_all _ fun g => sq_nonneg (passErr m x n g))
    ((integrable_const (3*(1 + |x|/n)^2)).add i1) (ae_of_all _ h1)
  refine h2.trans ?_
  have e1 := integral_add (integrable_const (μ := gaussLaw) (3*(1 + |x|/n)^2)) i1
  have e2 := integral_add (integrable_const (μ := gaussLaw) (1:ℝ)) (tailFour_integrable n)
  have e3 := integral_const_mul (μ := gaussLaw) 6 fun g => 1 + tailFour n g
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at e1 e2
  simp only [Pi.add_apply]
  rw [e1, e3, e2]
  have h3 := tailFour_mean n
  rw [← hZ] at h3
  have hx : 0 ≤ |x|/n := by positivity
  have h4 : 1 ≤ (1 + |x|/n)^2 := one_le_pow₀ (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h4 hZ0]

end OracleCount.PhiFinite
