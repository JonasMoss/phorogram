import LinearTime.Prefix
import LinearTime.Score

/-! The fast estimator and its pointwise H¹ risk, including constant densities. -/
open MeasureTheory Filter Set OracleCount OracleCount.SharpRisk OracleCount.GeneralPilot
  OracleCount.GridGeneral
open scoped Topology
noncomputable section
namespace LinearTime

variable {n G : ℕ} {f : ℝ → ℝ}

def cells (n : ℕ) := (top n+1) * finest n

theorem cells_pos (n : ℕ) : 0 < cells n := Nat.mul_pos (Nat.succ_pos _) (finest_pos _)

theorem fine : Tendsto (fun n => (cells n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop atTop := by
  have h : Tendsto (fun n => (top n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp top_tendsto
  refine tendsto_atTop_mono' atTop ?_ (h.atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  rw [le_div_iff₀ (by positivity)]
  have he : (n:ℝ)^(1/3:ℝ) < 2*(finest n:ℝ) := lt_top n
  rw [cells,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg (α := ℝ) (top n)),
    Nat.cast_nonneg (α := ℝ) (finest n)]

/-- The grid histogram of input counts. A point equal to 1 is outside the
half-open grid, consistently with sampleMass. -/
def counts (G : ℕ) (X : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i, if ⌊G*X i⌋₊ = k then 1 else 0

theorem count_eq (hG : 0 < G) {X : Fin n → ℝ} (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) (k : ℕ) :
    counts G X k / n = sampleMass X (gp G k) (gp G (k+1)) := by
  have hg : 0 < (G:ℝ) := by positivity
  unfold counts sampleMass
  apply congrArg (· / (n:ℝ))
  apply Finset.sum_congr rfl
  intro i _
  have he : ⌊G*X i⌋₊ = k ↔ gp G k ≤ X i ∧ X i < gp G (k+1) := by
    rw [Nat.floor_eq_iff (mul_nonneg hg.le (hx i).1),gp,gp,div_le_iff₀ hg,
      lt_div_iff₀ hg,Nat.cast_add,Nat.cast_one,mul_comm (X i)]
  simp only [he]

def fit (n : ℕ) (W : Summary) (N : ℕ → ℝ) : Bins :=
  let G := cells n
  let q := hatSum (finest n) (fastNodes n W)
  let P := fun j => ∑ k ∈ Finset.range j, N k / n
  path G (lookup G P (accumulate area G q) (accumulate energy G q)) G

def estimate (n : ℕ) (X : Fin n → ℝ) : Bins :=
  fit n (sums (finest n) X) (counts (cells n) X)

def reference (n : ℕ) (X : Fin n → ℝ) :=
  path (cells n) (edge (cells n) (pilot n X) X) (cells n)

theorem estimate_eq {X : Fin n → ℝ} (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) :
    estimate n X = reference n X := by
  have hc : ∃ c, ∀ x ∈ Icc (0:ℝ) 1, pilot n X x = hatSum (cells n) c x :=
    hatSum_refine (finest_pos n) (Nat.succ_pos (top n))
      (fastNodes n (sums (finest n) X)) |>.imp fun c h => by rw [fastNodes_eq hx] at h; exact h
  unfold estimate fit reference
  simp only [fastNodes_eq hx,count_eq (cells_pos n) hx]
  exact path_congr (fun _ _ hi hj => lookup_eq (cells_pos n) (pilot_cont X) hc X hi hj) le_rfl

theorem estimate_fit {X : Fin n → ℝ} (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) :
    GridFit (pilot n X) X (cells n) (estimate n X) := by
  rw [estimate_eq hx]
  exact path_fit (cells_pos _) (pilot_cont X) X

theorem edge_meas (n G : ℕ) {q : (Fin n → ℝ) → ℝ → ℝ}
    (hq : Measurable (Function.uncurry q)) (i j : ℕ) :
    Measurable fun X : Fin n → ℝ => edge G (q X) X i j := by
  let l := gp G i
  let r := gp G j
  have hh : Measurable (fun X : Fin n → ℝ => sampleHeight X l r) :=
    (measurable_sampleMass n l r).div_const _
  have hm : Measurable (fun p : (Fin n → ℝ) × ℝ =>
      (q p.1 p.2 - sampleHeight p.1 l r)^2) :=
    (hq.sub (hh.comp measurable_fst)).pow_const 2
  unfold edge binLossOf intervalIntegral
  exact (hm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc l r))).measurable.sub
    (hm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc r l))).measurable

theorem reference_meas (hf : H1Density f) (n : ℕ) :
    Measurable fun X => histLoss f X (reference n X) := by
  have hc : ContinuousOn f (Icc 0 1) := by
    have := hf.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this
  exact path_meas (C := fun X => edge (cells n) (pilot n X) X) (edge_meas n _ (pilot_joint n))
    _ _ (fun b X => histLoss f X b) (measurable_histLoss_fixed hc)

/-- One formula, the same data at all stages, and the unrestricted
sharp constant for every fixed density. -/
theorem sharp (hf : H1Density f) :
    (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (estimate n X)) (sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (estimate n X) ∂sampleLaw f n) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  obtain ⟨hi,hl⟩ := grid_pilot_sharp hf (risk hf) cells_pos fine (B := reference)
    (fun n X => path_fit (cells_pos n) (pilot_cont X) X) (reference_meas hf)
  have he (n : ℕ) : (fun X => histLoss f X (reference n X)) =ᵐ[sampleLaw f n]
      (fun X => histLoss f X (estimate n X)) := by
    have ha := hf.dens.reg n
    rw [hf.law_ext] at ha
    filter_upwards [ha] with X hX
    rw [estimate_eq (fun i => Ioo_subset_Icc_self (hX.mem i))]
  exact ⟨hi.mono fun n hn => hn.congr (he n),
    hl.congr fun n => congrArg (_ * ·) (integral_congr_ae (he n))⟩

end LinearTime
