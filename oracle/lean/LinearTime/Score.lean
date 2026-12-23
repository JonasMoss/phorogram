import LinearTime.Compression
import LinearTime.Choice

/-! Exact compressed leave-one-out scores. All levels share the same summary. -/
open MeasureTheory Set OracleCount.GeneralPilot
noncomputable section
namespace LinearTime
variable {n M J : ℕ}

theorem column_integral (hJ : 0 < J) (X : Fin n → ℝ) (t : ℝ) :
    (∫ x in (0:ℝ)..1, hatKernel J x t * linPilot (hatKernel J) X x) =
      linPilot (hatKernel J) X t := by
  obtain ⟨c,he⟩ := linPilot_hat J X
  rw [he]
  simpa only [kerOp,hatKernel_symm J t] using kerOp_hatSum hJ c t

theorem pilot_norm (hJ : 0 < J) (X : Fin n → ℝ) :
    (∫ x in (0:ℝ)..1, linPilot (hatKernel J) X x ^ 2) =
      (∑ i, ∑ j, hatKernel J (X i) (X j)) / n / n := by
  let g := linPilot (hatKernel J) X
  have hg : Continuous g := by
    obtain ⟨c,he⟩ := linPilot_hat J X
    unfold g; rw [he]; exact hatSum_cont _ _
  have he (x : ℝ) : g x ^ 2 = (∑ i, hatKernel J x (X i) * g x) / n := by
    rw [← Finset.sum_mul,div_eq_mul_inv, sq]
    unfold g linPilot
    ring
  change (∫ x in (0:ℝ)..1, g x ^ 2) = _
  simp_rw [he,div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_finsetSum]
  · unfold g
    simp_rw [column_integral hJ,linPilot,div_eq_mul_inv]
    rw [← Finset.sum_mul]
  · intro i _
    exact ((hatSum_cont _ _).mul hg).intervalIntegrable _ _

theorem quad_sum {F : Fin n → ℝ → ℝ} (h : ∀ i, Quad M (F i)) :
    Quad M (fun x => ∑ i, F i x) := by
  intro i hi u hu
  simp only [apply3,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => h j i hi u hu

abbrev Summary := ℕ → ℝ × ℝ × ℝ

def score (n M J : ℕ) (W : Summary) : ℝ :=
  let total := evaluate M W fun x => evaluate M W (hatKernel J x)
  let diag := evaluate M W fun x => hatKernel J x x
  total / n / n - 2 / ((n:ℝ)*(n-1)) * (total - diag)

theorem score_eq (hJ : 0 < J) (hd : J ∣ M) (hM : 0 < M) {X : Fin n → ℝ}
    (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) :
    score n M J (sums M X) = cvScore (hatKernel J) X := by
  have hr (x : ℝ) := compressed_sum hM hx (row_quad hJ hd hM x)
  have ht := compressed_sum hM hx (quad_sum (F := fun j x => hatKernel J x (X j))
    fun j => column_quad hJ hd hM (X j))
  dsimp only [score,cvScore]
  simp_rw [hr]
  rw [ht,compressed_sum hM hx (diagonal_quad hJ hd hM),pilot_norm hJ,
    sum_pairs (fun i j => hatKernel J (X i) (X j)),add_sub_cancel_left]

def finest (n : ℕ) := 2 ^ top n

theorem finest_pos (n : ℕ) : 0 < finest n := by unfold finest; positivity

def fastLevel (n : ℕ) (W : Summary) : Fin (top n+1) :=
  best fun j => score n (finest n) (2^j.val) W

def fastNodes (n : ℕ) (W : Summary) (i : ℕ) : ℝ :=
  evaluate (finest n) W (cand n (fastLevel n W) (i/finest n)) / n

theorem candidate_divides (n : ℕ) (j : Fin (top n+1)) : 2^j.val ∣ finest n :=
  pow_dvd_pow 2 (Nat.le_of_lt_succ j.isLt)

theorem fastLevel_eq {X : Fin n → ℝ} (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) :
    fastLevel n (sums (finest n) X) = select n X := by
  apply congrArg (best (m := top n))
  funext j
  exact score_eq (by positivity) (candidate_divides n j) (finest_pos n) hx

theorem fastNodes_eq {X : Fin n → ℝ} (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) :
    hatSum (finest n) (fastNodes n (sums (finest n) X)) = pilot n X := by
  unfold fastNodes
  rw [fastLevel_eq hx]
  change hatSum (finest n) _ = hatSum (finest n)
    (fun i => linPilot (cand n (select n X)) X (i/finest n))
  apply congrArg (hatSum (finest n))
  funext i
  rw [cand,compressed_sum (finest_pos n) hx
    (row_quad (by positivity) (candidate_divides n (select n X)) (finest_pos n) _)]
  rfl

end LinearTime
