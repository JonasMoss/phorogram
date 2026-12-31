module
public import FactorFour.Ratio
import Mathlib.Tactic

/-! With high probability the empirical process is small and the scaled excess loss of the
fitted cuts is bounded. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour.CutLaw
open GeneralPilot HaarRisk Information Penalised
variable {k n : ℕ} {w : ℝ} {P : Problem k} {f : ℝ → ℝ}

theorem scale_pos (hn : 0 < n) : 0 < widthScale n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

theorem slack_int [NeZero n] (hf : Density f) :
    haveI := hf.prob
    Integrable (fun X => widthScale n^2 * slack n (discrepancy (densLaw f) X)) (sampleLaw f n) ∧
    (∫ X, widthScale n^2 * slack n (discrepancy (densLaw f) X) ∂sampleLaw f n) ≤
      2*((1+Real.log n)/widthScale n) := by
  have := hf.prob
  let m := widthScale n
  have hn : 0 < n := NeZero.pos n
  have hm : 0 < m := scale_pos hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hi := disc_int hf n
  have h1 : Integrable (fun X => slack n (discrepancy (densLaw f) X)) (sampleLaw f n) :=
    (hi.add (integrable_const _)).const_mul _
  refine ⟨h1.const_mul _,?_⟩
  rw [integral_const_mul]
  have hd : (∫ X, discrepancy (densLaw f) X ^ 2 ∂sampleLaw f n) ≤ 1/(n:ℝ) := discrepancy_second _
  have e : (∫ X, slack n (discrepancy (densLaw f) X) ∂sampleLaw f n) =
      (1+Real.log n)*((∫ X, discrepancy (densLaw f) X^2 ∂sampleLaw f n) + 1/(n:ℝ)^2) := by
    unfold slack
    rw [integral_const_mul,integral_add hi (integrable_const _),integral_const,probReal_univ,
      one_smul]
  have h3 : 1/(n:ℝ)^2 ≤ 1/n := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h4 := mul_le_mul_of_nonneg_left (add_le_add hd h3) (show 0 ≤ 1+Real.log n by positivity)
  rw [e]
  refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg m)).trans_eq ?_
  rw [← scale_cube n]; change m^2*(_*(1/m^3+1/m^3)) = _
  change _ = 2*(_/m)
  field_simp; ring

theorem slack_bound : Tendsto (fun n : ℕ => 2*((1+Real.log n)/widthScale n)) atTop (𝓝 0) := by
  simpa [add_div] using ((scale_top.const_div_atTop 1).add log_scale).const_mul 2

/-- Up to a small probability the empirical process is so small that the error terms vanish. -/
theorem small_process (hf : Density f) {K κ τ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ) (hτ : 0 < τ) :
    haveI := hf.prob
    ∀ᶠ n in atTop, ∃ Bad : Set (Fin n → ℝ), (sampleLaw f n).real Bad ≤ τ ∧ ∀ X ∉ Bad,
      (∀ i, X i ∈ Ico (0:ℝ) 1) ∧
      ∃ δ : ℝ, (∀ x ∈ Icc (0:ℝ) 1, |G f X x| ≤ δ) ∧ K * (widthScale n^2 * slack n δ) ≤ κ := by
  have := hf.prob
  have h := slack_bound.const_mul K
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const (show 0 < κ*τ by positivity),eventually_gt_atTop 0]
    with n h1 hn
  have := NeZero.mk hn.ne'
  obtain ⟨hi,hb⟩ := slack_int (n := n) hf
  let g := fun X : Fin n → ℝ => K * (widthScale n^2 * slack n (discrepancy (densLaw f) X))
  have hg (X) : 0 ≤ g X :=
    mul_nonneg hK (mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans (slack_ge hn _)))
  have hz : (sampleLaw f n).real {X | ¬ ∀ i, X i ∈ Ico (0:ℝ) 1} = 0 := by
    rw [measureReal_def,ae_iff.mp (sample_in hf n)]; rfl
  refine ⟨{X | κ ≤ g X} ∪ {X | ¬ ∀ i, X i ∈ Ico (0:ℝ) 1},?_,fun X hX => ?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [hz,add_zero]
    have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all (sampleLaw f n) hg) (hi.const_mul K) κ
    have h3 : (∫ X, g X ∂sampleLaw f n) ≤ κ*τ := by
      unfold g; rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hb hK).trans h1.le
    exact le_of_mul_le_mul_left (h2.trans h3) hκ
  · simp only [mem_union,mem_ofPred_eq,not_or,not_le,not_not] at hX
    exact ⟨hX.2,_,fun x hx => G_le hf X hx,hX.1.le⟩

/-- The risk is close to the excess loss. -/
theorem risk_near {risk gain : Curve k} (hS : Scores P w risk gain) {e : ℝ} (he : 0 < e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (δ : ℝ),
      (∀ i, X i ∈ Ico (0:ℝ) 1) → (∀ x ∈ Icc (0:ℝ) 1, |G P.f X x| ≤ δ) → ∀ t ∈ Cuts k w,
      |risk n X t - excess P t| ≤ e * excess P t + K * slack n δ := by
  obtain ⟨K,hK,h⟩ := hS (e/2) (half_pos he)
  refine ⟨2*K,by positivity,h.mono fun n hn X δ h1 h2 t ht => ?_⟩
  have a := abs_le.mp (hn X δ (1/2) (by norm_num) h1 h2 t ht)
  have b := abs_le.mp (hn X δ (-1/2) (by norm_num [abs_le]) h1 h2 t ht)
  rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]

/-- If the scaled mean risk is bounded then the scaled excess loss is bounded in probability. -/
theorem excess_bounded (hf : Density P.f) {c : ℝ} (hc : Coercive P w c)
    {risk gain : Curve k} (hS : Scores P w risk gain)
    {T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ} (hT : ∀ n X, T n X ∈ Cuts k w) {A : ℝ}
    (hr : ∀ᶠ n in atTop, Integrable (fun X => risk n X (T n X)) (sampleLaw P.f n) ∧
      widthScale n^2 * ∫ X, risk n X (T n X) ∂sampleLaw P.f n ≤ A) {τ : ℝ} (hτ : 0 < τ) :
    haveI := hf.prob
    ∃ A' > 0, ∀ᶠ n in atTop, ∃ Bad : Set (Fin n → ℝ), (sampleLaw P.f n).real Bad ≤ τ ∧
      ∀ X ∉ Bad, widthScale n^2 * excess P (T n X) ≤ A' := by
  have := hf.prob
  obtain ⟨K,hK,hev⟩ := risk_near hS (show (0:ℝ) < 1/2 by norm_num)
  let A₁ := |A|+1
  have hA₁ : 0 < A₁ := by positivity
  have h := slack_bound.const_mul K
  rw [mul_zero] at h
  refine ⟨2*(A₁/τ),by positivity,?_⟩
  filter_upwards [hr,hev,eventually_gt_atTop 0,h.eventually_lt_const one_pos] with n h1 h2 hn h3
  have := NeZero.mk hn.ne'
  obtain ⟨hi,hb⟩ := slack_int (n := n) hf
  let g := fun X : Fin n → ℝ => widthScale n^2 * risk n X (T n X) +
    K * (widthScale n^2 * slack n (discrepancy (densLaw P.f) X))
  have hin := sample_in hf n
  have hg : ∀ᵐ X ∂sampleLaw P.f n, widthScale n^2 * excess P (T n X) ≤ 2 * g X := by
    filter_upwards [hin] with X hX
    have a := (abs_le.mp (h2 X _ hX (fun x hx => G_le hf X hx) _ (hT n X))).1
    have b := mul_le_mul_of_nonneg_left a (sq_nonneg (widthScale n))
    unfold g
    linarith
  have hi2 : Integrable g (sampleLaw P.f n) := (h1.1.const_mul _).add (hi.const_mul K)
  have hg0 : ∀ᵐ X ∂sampleLaw P.f n, 0 ≤ g X := by
    filter_upwards [hg] with X hX
    have h4 : 0 ≤ excess P (T n X) := (mul_nonneg hc.1.le (sq_nonneg _)).trans (hc.2 _ (hT n X))
    linarith [mul_nonneg (sq_nonneg (widthScale n)) h4]
  have hint : (∫ X, g X ∂sampleLaw P.f n) ≤ A₁ := by
    unfold g
    rw [integral_add (h1.1.const_mul _) (hi.const_mul K),integral_const_mul,integral_const_mul]
    linarith [h1.2,mul_le_mul_of_nonneg_left hb hK,le_abs_self A]
  have h5 := (mul_meas_ge_le_integral_of_nonneg hg0 hi2 (A₁/τ)).trans hint
  have hz : (sampleLaw P.f n).real {X | ¬ widthScale n^2 * excess P (T n X) ≤ 2 * g X} = 0 := by
    rw [measureReal_def,ae_iff.mp hg]; rfl
  refine ⟨{X | A₁/τ ≤ g X} ∪ {X | ¬ widthScale n^2 * excess P (T n X) ≤ 2 * g X},?_,fun X hX => ?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [hz,add_zero]
    refine le_of_mul_le_mul_left (h5.trans_eq ?_) (show 0 < A₁/τ by positivity)
    field_simp
  · simp only [mem_union,mem_ofPred_eq,not_or,not_le] at hX
    linarith [hX.1,hX.2]

end OracleCount.FactorFour.CutLaw
