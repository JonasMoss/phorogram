import RandomCuts.Growth

/-! # The data almost always cut a long bin at the candidate nearest the middle

The difference to a tree that is forced to do so has a mean that tends to zero, even without
division by the length. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener)
open BrownianRange (Lin)
variable {m n : ℕ} {w : ℝ → ℝ} {l a c u A b : ℝ}

/-- The best pruning as a rule. -/
def pruneRule (m : ℕ) : Rule m where
  F := pruned
  meas := pruned_meas
  nonneg := pruned_nonneg
  le := pruned_le
  move := pruned_move

theorem prune_mean (m : ℕ) (l : ℝ) : (pruneRule m).mean l = pruneCost (m+1) l := rfl

/-- Some candidate other than the one nearest the middle has at least its gain. -/
def Bad (l : ℝ) (V : Tree (Fin (m+1) → ℝ)) (W : Path) : Prop :=
  ∃ i, Mid (V []) i ∧ ∃ j, j ≠ i ∧ gainOf W 0 l (place 0 l (V [] i)) ≤ gainOf W 0 l (place 0 l (V [] j))

theorem mid_cost {V : Tree (Fin (m+1) → ℝ)} (hV : Inside V) (hl : 0 < l) {i : Fin (m+1)} (hi : Mid (V []) i) :
    (pruneRule m).mid w V l = pruned w (below false V) 0 (place 0 l (V [] i)) + pruned w (below true V) (place 0 l (V [] i)) l ∧
    0 ≤ (pruneRule m).mid w V l ∧
    (pruneRule m).mid w V l ≤ cost w 0 l + bump w 0 l (place 0 l (V [] i)) - l^3*(V [] i*(1-V [] i))/4 := by
  have hp := place_mem hl (hV [] i)
  have e : (pruneRule m).mid w V l = pruned w (below false V) 0 (place 0 l (V [] i)) +
    pruned w (below true V) (place 0 l (V [] i)) l := atBest_mid hi _ _
  have h1 := pruned_le (w := w) (hV.below false) hp.1
  have h2 := pruned_le (w := w) (hV.below true) hp.2
  have h3 := after_eq (w := w) (a := 0) (c := l) (p := V [] i)
  unfold after at h3
  rw [sub_zero] at h3
  refine ⟨e, ?_, by rw [e]; linarith⟩
  rw [e]
  exact add_nonneg (pruned_nonneg (hV.below _) hp.1) (pruned_nonneg (hV.below _) hp.2)

/-- (b-A)⁺ is small when A is large. -/
theorem excess (hA : 0 < A) (hb : 0 ≤ b) : ENNReal.ofReal (b-A) ≤ ENNReal.ofReal ((1+b)^2) * spike A := by
  rcases le_total b A with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact zero_le
  rw [spike, ← ENNReal.ofReal_mul (by positivity), abs_of_pos hA]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb0 : 0 < b := by linarith
  have h1 : b^(3/4:ℝ) ≤ 1+b := by
    rcases le_total b 1 with h1 | h1
    · linarith [Real.rpow_le_one hb h1 (show (0:ℝ) ≤ 3/4 by norm_num)]
    · have := Real.rpow_le_rpow_of_exponent_le h1 (show (3/4:ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at this; linarith
  have h2 : 1 ≤ b^(3/4:ℝ)*A^(-(3/4):ℝ) := by
    rw [Real.rpow_neg hA.le, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact Real.rpow_le_rpow hA.le h (by norm_num)
  have h3 : 0 ≤ A^(-(3/4):ℝ) := by positivity
  calc b - A ≤ b*1 := by linarith
    _ ≤ b*(b^(3/4:ℝ)*A^(-(3/4):ℝ)) := by gcongr
    _ ≤ (1+b)*((1+b)*A^(-(3/4):ℝ)) := by gcongr; linarith
    _ = _ := by ring

theorem spike_len (hl : 1 ≤ l) (x : ℝ) : spike (l^3*x/4) ≤ ENNReal.ofReal (4*l^(-(9/8):ℝ)) * spike x := by
  have l0 : 0 < l := by linarith
  rw [show l^3*x/4 = (l^3/4)*x by ring, spike_mul]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [abs_of_pos (by positivity), Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast l 3, ← Real.rpow_mul l0.le,
    Real.rpow_neg (show (0:ℝ) ≤ 4 by norm_num), div_inv_eq_mul, mul_comm]
  have h1 : (4:ℝ)^(3/4:ℝ) ≤ 4 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num) (show (3/4:ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h2 : l^(((3:ℕ):ℝ)*(-(3/4))) ≤ l^(-(9/8):ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  gcongr

/-- Off the bad event the difference is small. -/
theorem good_le {V : Tree (Fin (m+1) → ℝ)} (hV : Inside V) (hl : 1 ≤ l) {i : Fin (m+1)} (hi : Mid (V []) i) {W : Path}
    (hB : ¬Bad l V W) : ENNReal.ofReal |pruned W V 0 l - (pruneRule m).mid W V l| ≤
      ENNReal.ofReal ((1+bump W 0 l (place 0 l (V [] i)))^2) * (ENNReal.ofReal (4*l^(-(9/8):ℝ)) * gaps (V []) i) := by
  have l0 : 0 < l := by linarith
  have hp := place_mem l0 (hV [] i)
  have hb := bump_nonneg (w := W) hp.1 hp.2
  obtain ⟨e1, -, e2⟩ := mid_cost (w := W) hV l0 hi
  have hx : 0 < V [] i*(1-V [] i) := mul_pos (hV [] i).1 (sub_pos.mpr (hV [] i).2)
  have hstep : pruned W V 0 l = min (cost W 0 l) ((pruneRule m).mid W V l) := by
    rw [pruned_step hV l0, e1]
    rcases atBest_cases (Top W 0 l (V [])) with ⟨j, hj, e⟩ | ⟨hn, _⟩
    · have : j = i := by
        by_contra h
        exact hB ⟨i, hi, j, h, hj i⟩
      rw [e, this]
    · obtain ⟨j, hj⟩ := exists_top (Nat.succ_pos m) W 0 l (V [])
      exact absurd hj (hn j)
  have h1 : |pruned W V 0 l - (pruneRule m).mid W V l| ≤
      max 0 (bump W 0 l (place 0 l (V [] i)) - l^3*(V [] i*(1-V [] i))/4) := by
    rw [hstep]
    rcases le_total (cost W 0 l) ((pruneRule m).mid W V l) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]
      exact le_max_of_le_right (by linarith)
    · rw [min_eq_right h, sub_self, abs_zero]; exact le_max_left _ _
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le]
  refine (excess (by positivity) hb).trans (mul_le_mul_right ((spike_len hl _).trans ?_) _)
  exact mul_le_mul_right le_self_add _

/-- On the bad event two candidates are close or the noise is large. -/
theorem bad_le {V : Tree (Fin (m+1) → ℝ)} (hV : Inside V) (hl : 1 ≤ l) {W : Path} (hB : Bad l V W) :
    1 ≤ ∑ i, ∑ j, ENNReal.ofReal (5+2*bump W 0 l (place 0 l (V [] i))+2*bump W 0 l (place 0 l (V [] j))) *
      (ENNReal.ofReal (l^(-(9/8):ℝ)) * gaps (V []) i) := by
  have l0 : 0 < l := by linarith
  obtain ⟨i, hi, j, hij, hg⟩ := hB
  have hpi := place_mem l0 (hV [] i)
  have hpj := place_mem l0 (hV [] j)
  refine le_trans ?_ ((Finset.single_le_sum (f := fun j => ENNReal.ofReal (5+2*bump W 0 l (place 0 l (V [] i))+
    2*bump W 0 l (place 0 l (V [] j))) * (ENNReal.ofReal (l^(-(9/8):ℝ)) * gaps (V []) i)) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ENNReal.ofReal (5+2*bump W 0 l (place 0 l (V [] i))+
    2*bump W 0 l (place 0 l (V [] j))) * (ENNReal.ofReal (l^(-(9/8):ℝ)) * gaps (V []) i)) (fun _ _ => zero_le)
    (Finset.mem_univ i)))
  have hG := gap_mid hi hij
  have hs : spike (gap (V [] i) (V [] j)) ≤ gaps (V []) i :=
    (Finset.single_le_sum (f := fun j => spike (gap (V [] i) (V [] j))) (fun _ _ => zero_le)
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)).trans le_add_self
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right hs _) _)
  rw [gain_eq hpi.1 hpi.2, gain_eq hpj.1 hpj.2, sq_le_sq] at hg
  rw [← zed_sq hpi.1 hpi.2, ← zed_sq hpj.1 hpj.2]
  generalize zed W 0 l (place 0 l (V [] i)) = y at *
  generalize zed W 0 l (place 0 l (V [] j)) = z at *
  set βi := V [] i*(1-V [] i)
  set βj := V [] j*(1-V [] j)
  have bi : 0 < βi := mul_pos (hV [] i).1 (sub_pos.mpr (hV [] i).2)
  have bj : 0 < βj := mul_pos (hV [] j).1 (sub_pos.mpr (hV [] j).2)
  have q (x : ℝ) : x*(1-x) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
  set g := gap (V [] i) (V [] j)
  have hgap : g = βi - βj := rfl
  have root (x : ℝ) (hx : 0 ≤ x*(1-x)) : √((place 0 l x-0)*(l-place 0 l x)*(l-0)) = √(l^3)*√(x*(1-x)) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; unfold place; ring
  rw [root _ bi.le, root _ bj.le] at hg
  -- the signal of the middle candidate is larger by a multiple of the gap
  have s1 : √βi ≤ 1/2 := (Real.sqrt_le_left (by norm_num)).mpr (by have := q (V [] i); norm_num; linarith)
  have s2 : √βj ≤ 1/2 := (Real.sqrt_le_left (by norm_num)).mpr (by have := q (V [] j); norm_num; linarith)
  have s3 : g ≤ √βi - √βj := by
    have e1 := Real.sq_sqrt bi.le
    have e2 := Real.sq_sqrt bj.le
    have p1 := Real.sqrt_nonneg βi
    have p2 := Real.sqrt_nonneg βj
    have h : √βj ≤ √βi := Real.sqrt_le_sqrt (by linarith)
    have : g = (√βi - √βj)*(√βi+√βj) := by rw [hgap]; linear_combination -e1 + e2
    rw [this]
    exact mul_le_of_le_one_right (by linarith) (by linarith)
  have L0 : 0 < √(l^3) := Real.sqrt_pos.mpr (by positivity)
  have key : √(l^3)*g ≤ 2*(|y|+|z|) := by
    have h1 : √(l^3)*√βi/2 - |y| ≤ |y - √(l^3)*√βi/2| := by
      have := neg_abs_le (y - √(l^3)*√βi/2); have := le_abs_self y; linarith
    have h2 : |z - √(l^3)*√βj/2| ≤ |z| + √(l^3)*√βj/2 := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_of_nonneg (show 0 ≤ √(l^3)*√βj/2 by positivity)]
    have h3 := mul_le_mul_of_nonneg_left s3 L0.le
    linarith
  rw [spike, abs_of_pos hG, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have K : 2*(|y|+|z|) ≤ 4+2*y^2+2*z^2 := by nlinarith [sq_nonneg (|y|-1), sq_nonneg (|z|-1), sq_abs y, sq_abs z]
  set T := 4+2*y^2+2*z^2
  have T1 : 1 ≤ T := by simp only [T]; nlinarith [sq_nonneg y, sq_nonneg z]
  have e : l^(-(9/8):ℝ) * g^(-(3/4):ℝ) = (√(l^3)*g)^(-(3/4):ℝ) := by
    rw [Real.mul_rpow L0.le hG.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast l 3, ← Real.rpow_mul l0.le, ← Real.rpow_mul l0.le]
    norm_num
  rw [e]
  have hpos : 0 < √(l^3)*g := by positivity
  have h1 : T^(-(3/4):ℝ) ≤ (√(l^3)*g)^(-(3/4):ℝ) := Real.rpow_le_rpow_of_nonpos hpos (key.trans K) (by norm_num)
  have h2 : 1 ≤ T*T^(-(3/4):ℝ) := by
    nth_rewrite 1 [← Real.rpow_one T]
    rw [← Real.rpow_add (by linarith)]
    exact Real.one_le_rpow T1 (by norm_num)
  have h3 : T ≤ 5+2*y^2+2*z^2 := by simp only [T]; linarith
  calc 1 ≤ T*T^(-(3/4):ℝ) := h2
    _ ≤ _ := by gcongr

end OracleCount.RandomCuts
