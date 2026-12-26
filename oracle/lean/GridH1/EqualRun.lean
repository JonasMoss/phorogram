module

public import GridH1.RunInterior
public import GridMiddle.GridHit

/-! Between interior contacts of an exactly constant fitted run the empirical
count stays on one side of the fitted count. See grid-subdivisions.md §§3–4. -/
open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle

variable {n G i j : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ} {L R t a C A : ℝ}

/-- Exact constancy lets us use the replacement test at an arbitrarily small
width chosen after measuring the residual. -/
theorem equal_run_exclusion (fit : GridFit f X G P) (hf : Dens f g)
    (hx : ∀ i, 0 ≤ X i) (hn : 0 < n) (hL : 0 ≤ L) (hR : R ≤ 1)
    (kl : IsKnot P L) (kr : IsKnot P R) (gr : OnGrid G R)
    (flat : ∀ x ∈ Ico L R, histogram X P x = C)
    (slope : ∀ l r, L ≤ l → l < r → r ≤ R → NearSlope g a l r)
    (gt : OnGrid G t) (hA : 0 < A) (hl : L ≤ t-A) (hr : t+A ≤ R)
    (small : |drift X P t| ≤ n*(|a| *A^2/32)) :
    0 ≤ a * drift X P t := by
  by_contra! wrong
  have ha : 0 < |a| := abs_pos.mpr (left_ne_zero_of_mul (ne_of_lt wrong))
  have hd : 0 < |drift X P t| := abs_pos.mpr (right_ne_zero_of_mul (ne_of_lt wrong))
  let w := √(32*|drift X P t| / (n*|a|))
  have hw : 0 < w := by unfold w; positivity
  have eq : n*(|a| *w^2/32) = |drift X P t| := by
    unfold w
    rw [sq_sqrt (by positivity)]
    field_simp
  have hle : w ≤ A := by
    apply le_of_sq_le_sq _ hA.le
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n*|a| by positivity)
    linarith only [eq,small]
  have hs : RunSlope g a L R t w := by
    intro l r h1 h2 h3 h4
    exact slope _ _ h1 (by linarith) h4
  apply run_interior fit hf hx hn hL hR kl kr gr gt hw (by linarith) (by linarith) hs
  · intro x h1 y h2
    rw [flat x h1, flat y h2, sub_self, abs_zero]
    positivity
  exact ⟨by linarith, eq.le, by linarith only [eq,hd]⟩

/-- On a rising piece the residual stays nonnegative after a deep contact.
On a falling piece it is nonpositive before a deep contact. The distance A
is in physical coordinates and the residual is in counts. -/
theorem equal_run_one_sided (fit : GridFit f X G P) (hf : Dens f g)
    (hx : ∀ i, 0 ≤ X i) (hn : 0 < n) (hg : 0 < G)
    (hL : 0 ≤ L) (hR : R ≤ 1) (kl : IsKnot P L) (kr : IsKnot P R) (gr : OnGrid G R)
    (flat : ∀ x ∈ Ico L R, histogram X P x = C)
    (slope : ∀ l r, L ≤ l → l < r → r ≤ R → NearSlope g a l r)
    (hA : 0 < A) (hij : i ≤ j) (hj : j ≤ G)
    (hl : L ≤ (i:ℝ)/G-A) (hr : (j:ℝ)/G+A ≤ R)
    (mesh : C*((n:ℝ)/G) ≤ n*(|a| *A^2/64)) :
    (0 < a → 0 ≤ drift X P ((i:ℝ)/G) → 0 ≤ drift X P ((j:ℝ)/G)) ∧
    (a < 0 → drift X P ((j:ℝ)/G) ≤ 0 → drift X P ((i:ℝ)/G) ≤ 0) := by
  let d : ℝ := n*(|a| *A^2/64)
  change C*((n:ℝ)/G) ≤ d at mesh
  have site (k : ℕ) (ik : i ≤ k) (kj : k ≤ j) (sm : |drift X P ((k:ℝ)/G)| ≤ 2*d) :
      0 ≤ a * drift X P ((k:ℝ)/G) :=
    equal_run_exclusion fit hf hx hn hL hR kl kr gr flat slope ⟨k,kj.trans hj,rfl⟩ hA
      (hl.trans (by gcongr)) (le_trans (by gcongr) hr) (by unfold d at sm; linarith)
  have cap : ∀ x ∈ Ico ((i:ℝ)/G) ((j:ℝ)/G), histogram X P x ≤ C := by
    intro x h
    exact (flat x ⟨by linarith [h.1],by linarith [h.2]⟩).le
  constructor
  · intro ha start
    have hd : 0 < d := by unfold d; positivity
    by_contra! bad
    have stop : d ≤ 0 - drift X P ((j:ℝ)/G) := by
      by_contra! small
      exact (mul_neg_of_pos_of_neg ha bad).not_ge
        (site j hij le_rfl (by rw [abs_of_neg bad]; linarith))
    obtain ⟨k,⟨ik,kj⟩,lo,hi⟩ := grid_hit_offset fit.1 hg hij hj cap mesh
      (by linarith : 0 - drift X P ((i:ℝ)/G) < d) stop
    have neg : drift X P ((k:ℝ)/G) < 0 := by linarith
    exact (mul_neg_of_pos_of_neg ha neg).not_ge
      (site k ik.le kj (by rw [abs_of_neg neg]; linarith))
  · intro ha stop
    have pa : 0 < |a| := abs_pos.mpr ha.ne
    have hd : 0 < d := by unfold d; positivity
    by_contra! bad
    have start : 3*d - drift X P ((i:ℝ)/G) < d := by
      by_contra! small
      exact (mul_neg_of_neg_of_pos ha bad).not_ge
        (site i le_rfl hij (by rw [abs_of_pos bad]; linarith))
    obtain ⟨k,⟨ik,kj⟩,lo,hi⟩ := grid_hit_offset fit.1 hg hij hj cap mesh start
      (by linarith : d ≤ 3*d - drift X P ((j:ℝ)/G))
    have pos : 0 < drift X P ((k:ℝ)/G) := by linarith
    exact (mul_neg_of_neg_of_pos ha pos).not_ge
      (site k ik.le kj (by rw [abs_of_pos pos]; linarith))

/-- A one-sided bridge under increasing Poisson means has likelihood at
most its likelihood under the constant mean m of the bridge. The Poisson
factorials cancel. D records the cumulative excess above the line. -/
theorem equal_run_log_likelihood {N : ℕ} {m : ℝ} (hm : 0 < m)
    (x μ D : ℕ → ℝ) (pos : ∀ i < N, 0 < μ i)
    (mono : ∀ i j, i ≤ j → j < N → μ i ≤ μ j)
    (init : D 0 = 0) (last : D N = 0) (above : ∀ i ≤ N, 0 ≤ D i)
    (step : ∀ i < N, D (i+1) = D i + x i - m) :
    ∑ i ∈ Finset.range N, (x i * log (μ i/m) + m - μ i) ≤ 0 := by
  have prefix_bound (k : ℕ) (hk : k ≤ N) :
      ∑ i ∈ Finset.range k, (x i * log (μ i/m) + m - μ i) ≤
        D k * log (μ (k-1)/m) := by
    induction k with
    | zero => simp [init]
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.succ_sub_one, step k hk]
      have hμ := pos k hk
      have tangent := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
        (div_pos hμ hm)) hm.le
      rw [mul_sub, mul_div_cancel₀ _ hm.ne', mul_one] at tangent
      have order := mul_le_mul_of_nonneg_left
        (log_le_log (div_pos (pos (k-1) (by omega)) hm)
          (div_le_div_of_nonneg_right (mono (k-1) k (by omega) hk) hm.le))
        (above k (by omega))
      linarith only [tangent, order, ih (by omega)]
  simpa only [last,zero_mul] using prefix_bound N le_rfl

end OracleCount.GridH1
