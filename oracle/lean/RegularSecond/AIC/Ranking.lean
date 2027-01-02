module

public import RegularSecond.AIC.Calibration
public import RegularSecond.Noise.Main

/-! # Exact LSCV and perfect least-squares correction on the integer menu
See oracle/notes/regular-ranking.md, section 15.2. -/
open MeasureTheory Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

variable {f f' : ℝ → ℝ} {n : ℕ}

def weights (j : ℕ) : ℝ := if j = 0 then -1 else 0

theorem rule : LagRule 0 weights 2 := by
  refine ⟨fun l hl => ?_, ?_, ?_⟩
  · simp [weights, hl.ne']
  · norm_num [weights, lagTotal]
  · norm_num [weights]

theorem leading (m : ℕ) (X : Fin n → ℝ) :
    lagCrit 0 weights 2 m X = -energy m X + 2*m/n := by
  simp [lagCrit, lagTotal, weights, energy, cells]

def share (f f' : ℝ → ℝ) := -1 / √(1 + 3*slopeRatio f f')

theorem coefficient (f f' : ℝ → ℝ) : lagShare f f' 0 weights = share f f' := by
  norm_num [share, lagShare, lagTotal, weights]

/-- With probability tending to one all menu minimizers attain the indicated share. -/
def MenuShare (f f' : ℝ → ℝ) (score : ∀ {n : ℕ}, ℕ → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ε > (0:ℝ), Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m ∈ menu n,
    (∀ k ∈ menu n, score m X ≤ score k X) ∧
    ε < |(unitRisk f n - lossAt f m X) / unitScale f f' n - share f f'|}) atTop (𝓝 0)

theorem of_rescaling (hf : UnitDensity f f')
    (score : ∀ {n : ℕ}, ℕ → (Fin n → ℝ) → ℝ)
    (p : ℕ → ℕ → ℝ) (w : ℕ → ℝ) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, |p n m| ≤ P / n)
    (hw : ∀ᶠ n : ℕ in atTop, 0 < w n ∧ ∀ m (X : Fin n → ℝ),
      lagCrit 0 weights 2 m X + p n m = w n * score m X) :
    MenuShare f f' (@score) := by
  intro ε hε
  refine (shifted_ranking noise_facts hf rule hP hp ε hε).congr' ?_
  filter_upwards [hw] with n h
  simp only [h.2, mul_le_mul_iff_right₀ h.1, coefficient]

theorem perfect_menu (hf : UnitDensity f f') : MenuShare f f' (fun {n} => @exactScore n f) := by
  apply of_rescaling hf (fun {n} => @exactScore n f) (fun n m => -(2 * population f m) / n)
    (fun _ => 1) (P := 2 * ∫ x, f x ^ 2) (by positivity)
  · filter_upwards [menu_pos] with n hn m hm
    have h : 0 ≤ population f m := by unfold population; positivity
    rw [abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * population f m), Nat.abs_cast]
    have hb : population f m ≤ ∫ x, f x ^ 2 := by
      rw [population, sum_pr_sq hf.toUnitH1 (hn m hm)]
      exact sub_le_self _ (bias_nonneg _ _ _)
    gcongr
  · exact .of_forall fun n => ⟨one_pos, fun m X => by rw [leading, exactScore, perfect]; ring⟩

theorem cv_menu (hf : UnitDensity f f') : MenuShare f f' (@lscv) := by
  apply of_rescaling hf (@lscv) (fun n m => -(2 * (m:ℝ) / (n+1)) / n)
    (fun n => ((n:ℝ)-1)/(n+1)) (P := 2) (by norm_num)
  · filter_upwards [menu_le] with n hn m hm
    have h : (m:ℝ) ≤ n := by exact_mod_cast hn m hm
    rw [abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * (m:ℝ) / (n+1)), Nat.abs_cast]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
      (by linarith)) (by positivity)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have h : (1:ℝ) < n := by exact_mod_cast hn
    have hn' : (n:ℝ) ≠ 0 := by linarith
    have hd : (n:ℝ)-1 ≠ 0 := by linarith
    refine ⟨div_pos (by linarith) (by positivity), fun m X => ?_⟩
    rw [leading, lscv, penalty]
    field_simp
    ring

end OracleCount.RegularSecond.AIC
